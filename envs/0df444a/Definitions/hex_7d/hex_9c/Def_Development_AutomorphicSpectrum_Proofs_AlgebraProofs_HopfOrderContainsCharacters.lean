-- Prove2me | Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:06:18.345844+00:00
-- url     : https://prove2.me/theorems/7d9c9242-5179-4979-a34c-d6c54489e876
-- title:
--   Hopf Order Contains Characters
-- statement:
--   Definitions and structural lemmas for Hopf Order Contains Characters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderContainsCharacters.lean

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
namespace GlobalTheory.CompanionTheory.Ar.BT.CharExt
variable {R : Type} [CommRing R] {T : Type} [CommGroup T] [Fintype T]
variable (K : Type) [Field K] [Algebra R K]
def dualOrder (A : Subalgebra R (T → R)) : Submodule R (T → K) where
  carrier := {l | ∀ f ∈ A, ∃ r : R, algebraMap R K r = ∑ t, l t * algebraMap R K (f t)}
  add_mem' := by
    rintro a b ha hb f hf
    obtain ⟨r, hr⟩ := ha f hf
    obtain ⟨s, hs⟩ := hb f hf
    exact ⟨r + s, by simp [add_mul, Finset.sum_add_distrib, hr, hs]⟩
  zero_mem' := fun f _ => ⟨0, by simp⟩
  smul_mem' := by
    rintro c a ha f hf
    obtain ⟨r, hr⟩ := ha f hf
    exact ⟨c * r, by simp [map_mul, hr, Finset.mul_sum, Algebra.smul_def, mul_assoc]⟩
variable {K}
def conv (l m : T → K) : T → K := fun t => ∑ x, l x * m (x⁻¹ * t)
open Classical in

noncomputable def psi {A : Subalgebra R (T → R)} (d : R) (hd : ∀ f : T → R, d • f ∈ A) :
    Module.Dual R A →ₗ[R] (T → K) where
  toFun l t := algebraMap R K (l ⟨d • Pi.single t 1, hd _⟩) / algebraMap R K d
  map_add' := by intros; ext; simp [add_div]
  map_smul' := by intros; ext; simp [mul_div_assoc, Algebra.smul_def]
def pairWith (c : T → K) : (T → K) →ₗ[R] K where
  toFun l := ∑ t, l t * c t
  map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum, Algebra.smul_def, mul_assoc]
end GlobalTheory.CompanionTheory.Ar.BT.CharExt


