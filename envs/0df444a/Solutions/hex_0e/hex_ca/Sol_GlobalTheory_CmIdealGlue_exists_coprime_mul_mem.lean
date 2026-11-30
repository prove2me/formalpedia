-- Prove2me | solution 1 for GlobalTheory.CmIdealGlue.exists_coprime_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:14:23.591845+00:00
-- url     : https://prove2.me/submissions/b1349161-5489-4ebc-8a38-cc9979ced0d8

import Mathlib
import Definitions.hex_71.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociates
import Theorems.hex_60.hex_37.Thm_GlobalTheory_CmIdealGlue_toQuot_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CmIdealGlue
variable {Λ : Type} [CommRing Λ]
namespace GlobalTheory.CmIdealGlue
theorem _root_.solution (J : Ideal Λ) (m : ℕ) (hm : 0 < m) (hmJ : (m : Λ) ∈ J) (x : Λ)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (hx : (Algebra.TensorProduct.includeRight : Λ →ₐ[ℤ] ℤ_[ℓ] ⊗[ℤ] Λ) x ∈
      J.map (Algebra.TensorProduct.includeRight : Λ →ₐ[ℤ] ℤ_[ℓ] ⊗[ℤ] Λ).toRingHom) :
    ∃ n : ℕ, 0 < n ∧ ¬ ℓ ∣ n ∧ (n : Λ) * x ∈ J := by
  obtain ⟨k, n, hn, hmn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' ℓ hℓ.out.one_lt.ne'
  refine ⟨n, Nat.pos_of_ne_zero (by rintro rfl; simp at hmn; omega), hn, ?_⟩
  have h1 := Ideal.mem_map_of_mem (toQuot (Λ := Λ) ℓ k) hx
  rw [Ideal.map_map] at h1
  have hcomp : (toQuot (Λ := Λ) ℓ k).comp
      (Algebra.TensorProduct.includeRight : Λ →ₐ[ℤ] ℤ_[ℓ] ⊗[ℤ] Λ).toRingHom = Ideal.Quotient.mk _ := by
    ext a; simp [toQuot_tmul]
  rw [hcomp] at h1
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
    toQuot_tmul] at h1
  obtain ⟨j, hj, hjx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h1
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hjx.symm)
  have : (n : Λ) * x = n * j + t * m := by
    rw [hmn, Nat.cast_mul]
    have : x = j + t * ((ℓ ^ k : ℕ) : Λ) := by rw [ht]; ring
    rw [this]; ring
  rw [this]
  exact J.add_mem (J.mul_mem_left _ hj) (J.mul_mem_left _ hmJ)
end GlobalTheory.CmIdealGlue
