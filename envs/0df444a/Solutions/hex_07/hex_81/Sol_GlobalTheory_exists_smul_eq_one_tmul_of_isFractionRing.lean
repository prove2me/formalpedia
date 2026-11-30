-- Prove2me | solution 1 for GlobalTheory.exists_smul_eq_one_tmul_of_isFractionRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:06:11.276716+00:00
-- url     : https://prove2.me/submissions/478565ca-5283-46dc-b91b-45ec3b2cea63

import Mathlib
import Definitions.hex_f3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPointsSeparate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (R K : Type) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (C' : Type) [CommRing C'] [Algebra R C']
    (w : K ⊗[R] C') : ∃ s : R, s ≠ 0 ∧ ∃ c : C', s • w = (1 : K) ⊗ₜ[R] c := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | tmul k c =>
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) k
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbK : algebraMap R K b ≠ 0 := by
      simpa using hb0
    refine ⟨b, hb0, a • c, ?_⟩
    rw [TensorProduct.smul_tmul', ← TensorProduct.smul_tmul]
    congr 1
    rw [Algebra.smul_def, Algebra.smul_def]
    field_simp
  | add x y hx hy =>
    obtain ⟨s, hs, c, hc⟩ := hx
    obtain ⟨t, ht, d, hd⟩ := hy
    refine ⟨s * t, mul_ne_zero hs ht, t • c + s • d, ?_⟩
    rw [smul_add, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      ← hc, ← hd, smul_smul, smul_smul, mul_comm t s]
end GlobalTheory
