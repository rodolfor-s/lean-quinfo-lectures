/-
Copyright (c) 2026 Rodolfo Reis Soldati. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodolfo Reis Soldati
-/
import Mathlib.Tactic.FindSyntax
import Mathlib.Topology.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import QuantumInfo.Operators.Unitary

/-! Demonstration file. -/

section Axioms
/- Fundamental Lean axioms -/

#print axioms irrational_sqrt_two
#print axioms Real

-- Check that √2 is irrational
#check irrational_sqrt_two

-- Addressing questions of how functions terms and function
-- types associate
variable (f : ℝ → ℝ) {x : ℝ}
#check f x

variable {g : ℝ → ℝ}
#check f (g x)

variable {h : ℝ → ℝ → ℝ}
-- h ∼ ℝ × ℝ → ℝ

-- input
-- `#check h f`
-- output
/-    Application type mismatch: The argument
      `f`
      has type
      `ℝ → ℝ`
      but is expected to have type
      `ℝ`
      in the application
      `h f` -/
#check h (f x) x

variable {h' : (ℝ → ℝ) → ℝ}
#check h' f

end Axioms

section Universes

-- See Lean Language Reference, Chapter 4
-- For some of this terminology

-- Hierarchy of sorts and types
-- and where does Prop live

#check Type
#check (Type 1)

universe u
#check Type u

universe v
#check Sort v
#check Sort 0
#check Prop

-- Proof irrelevance
variable {P : Prop} {proof_of_P : P} {proof'_of_P : P}

example : proof_of_P = proof'_of_P := rfl

-- Compare
-- Propositional equality of terms above Prop
-- is not baked-in
variable {T : Type u} {term_of_T : T} {term'_of_T : T}

example : term_of_T = term'_of_T := sorry
-- `rfl` won't close it!
-- `sorry` is a really bad 'axiom' here

end Universes

section Sets_vs_types

variable {x : ℝ}
#check x -- as declared above, x is of type ℝ

-- Type judgment of a `term : type` judgement
-- is defined to output the `type`
#check (x : ℝ)

-- The type of ℝ-sets
#check (Set ℝ)
-- Terms of this type is the set of real numbers
-- Is it unique?

-- #check `x ∈ ℝ`
/-   #check `x ∈ ℝ` failed to synthesize instance of type
      class `Membership ℝ Type`

      Hint: Type class instance resolution failures can be
      inspected with the `set_option trace.Meta.synthInstance
      true` command. #check Membership x (Set ℝ) -/

#check Membership ℝ (Set ℝ)

#check (Set.univ : Set ℝ)

#check x ∈ (Set.univ : Set ℝ)
-- lives in Mathlib.Data.Set.Defs.lean

-- /TO-DO/ prove that two sets are equal when
-- their elements are all equal. Should use
-- `funext`, `propext`, and thus equality of Prop

theorem set_eq {α : Type u}
      (A B : Set α)
      (h : ∀ a, a ∈ A ↔ a ∈ B)
      : A = B := by
            cases A with | ofPred p =>
            cases B with | ofPred q =>
            congr 1
            funext a
            change (a ∈ Set.ofPred p) = (a ∈ Set.ofPred q)
            specialize h a
            apply propext
            apply h

#print axioms funext

end Sets_vs_types

section Elaborator

-- An `example`, verifying a relation
-- by `Ring` operations over equality
example (a b : ℝ)
      : (a + b)^2 = a^2 + 2*a*b + b^2
      := by
            ring -- "whole_proof"

#check Ring

-- #check #check
-- #check ring
#help tactic ring

end Elaborator

section Propositional_Eq

example : 2 + 2 = 4 := rfl

-- Proof irrelevance
-- Propositional equality
-- is not baked-in
-- for terms above Prop
-- [t-proof-irrel, Fig 1 Lean4Lean](https://arxiv.org/pdf/2403.14064v3#subsection.2.2)
variable {P : Prop} {proof_of_P : P} {proof'_of_P : P}

example : proof_of_P = proof'_of_P := rfl

-- Compare
variable {T : Type u} {term_of_T : T} {term'_of_T : T}

#check @Eq.{u} -- the same as `=`

example : term_of_T = term'_of_T := by sorry
-- `rfl` won't close it!

end Propositional_Eq

section Mathlib_surfing

-- From PatrickMossat/GlimpseOfLean
def continuous_at (f : ℝ → ℝ) (x₀ : ℝ) :=
∀ ε > 0, ∃ δ > 0, ∀ x, |x - x₀| ≤ δ → |f x - f x₀| ≤ ε

#check continuous_at

#check TopologicalSpace
#check ContinuousAt

-- Unpack definition of ContinuousAt

example {x₀} (f : ℝ → ℝ) (h : ContinuousAt f x₀) : continuous_at f x₀ := by
      -- Mathlib's def of `ContinuousAt` relies on Filters and
      -- their limits
      -- Something similar to the definition found here
      -- relies on Mathlib's Metric structures
      unfold continuous_at
      sorry

end Mathlib_surfing

section Structures_and_classes

structure ket (d : Type*) [Fintype d] where
  vec : EuclideanSpace ℂ d
  -- Norm requires a new `import`
  -- see line 10 in this file
  normalized' : ‖vec‖ = 1

/- I'm including below one example of a set of function calls to figure how something familiar, here a norm `‖_‖` for an `EuclideanSpace` object,  -/

#check_failure ‖ket.vec‖
-- `‖_‖` fails to synthetize `Norm` instances
-- so we look for norm type class instances on objects of type
-- `EuclideanSpace`
-- Let's check the `Norm` `class` for
-- what its instance looks like for `EuclideanSpace`:

variable {d : ℕ}
#synth Norm (EuclideanSpace ℂ (Fin d))
-- I'ts a `PiLp.instNorm` instance!
-- We can then check its definition:

#print PiLp.instNorm

end Structures_and_classes

section Function_types

open MState InnerProductSpace

#print MState.no_cloning
-- No cloning in (absolutely full) detail;
-- compare with its Definition.
-- #print unpacks the tactics and shows the proofs
-- that they build

#check MState.no_cloning
-- The statement as defined in the library
#check @MState.no_cloning
-- Unpacking no cloning as a function type

variable {d : Type*} [Fintype d] [DecidableEq d]
variable {ψ φ f : Ket d}

/-- Using `no_cloning` to conclude: if two states are different (`hlt1`) and
  non-orthogonal (`hgt0`), no unitary clones both. We show `False` by `X ≠ 0`
  and `X = 0`, where we use assumption `hgt0` that `X > 0`, and `no_cloning`
  plus `X < 1`. -/
example {U : 𝐔[d × d]}
  (hlt1 : ⟪MState.pure ψ, pure φ⟫_Prob < (1 : ℝ))
  (hgt0 : (0 : ℝ) < ⟪pure ψ, pure φ⟫_Prob) :
    -- ¬ P := P → False
    ¬ (
      U ◃ pure (ψ ⊗ᵠ f) = pure (ψ ⊗ᵠ ψ)
      ∧
      U ◃ pure (φ ⊗ᵠ f) = pure (φ ⊗ᵠ φ)
    ) :=
      fun ⟨hψ, hφ⟩ ↦ ne_of_gt hgt0 (no_cloning hψ hφ hlt1)

variable {hgt0 : (0 : ℝ) < ⟪pure ψ, pure φ⟫_Prob}
#check (ne_of_gt hgt0)

end Function_types
