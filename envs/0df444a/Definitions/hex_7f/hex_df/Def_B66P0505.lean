-- Prove2me | Definitions.hex_7f.hex_df.Def_B66P0505
-- name    : B66P0505
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:32:09.350155+00:00
-- url     : https://prove2.me/theorems/7fdf75a4-fb14-574e-9e19-75ff6ed1249e
-- title:
--   Character biases of probability masses outside an affine fiber
-- statement:
--   Bias means complex character expectation; on the additive group of a binary vector space these are exactly the signs of parity tests. Admissibility requires nonnegative masses, total mass one and mass zero on the omitted fiber.
-- source:
--   Formalized research result, inventory entry P05-05.

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.Field.ZMod

namespace OmittedAffineFiber
noncomputable section

def bias {X : Type} [AddCommGroup X] [Fintype X] (p : X → ℝ) (χ : AddChar X ℂ) : ℂ :=
  ∑ x, (p x : ℂ) * χ x

def admissible {X Q : Type} [AddCommGroup X] [AddCommGroup Q] [Fintype X] (f : X →+ Q) (a : Q) (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x)=1 ∧ ∀ x, f x=a → p x=0

def fiber {X Q : Type} [AddCommGroup X] [AddCommGroup Q] [Fintype X] (f : X →+ Q) (a : Q) : Finset X := by
  classical exact Finset.univ.filter (fun x => f x=a)

/-- Equal mass at every point outside the omitted affine fiber. -/
def uniform {X Q : Type} [AddCommGroup X] [AddCommGroup Q] [Fintype X] (f : X →+ Q) (a : Q) (x : X) : ℝ := by
  classical exact if x ∈ (fiber f a)ᶜ then (((fiber f a)ᶜ.card : ℝ))⁻¹ else 0

end
end OmittedAffineFiber


