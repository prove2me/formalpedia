-- Prove2me | solution 1 for LateralTheory.DivDb.CycSpec_qzkPf.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:56:17.180099+00:00
-- url     : https://prove2.me/submissions/350b970c-8367-4542-bcd7-2b0749cf110a

import Definitions.hex_9e.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_CycleCountPf
import Definitions.hex_6e.hex_50.Def_Development_EtaleCohomology_DivisorCycles_CycSpecQzkPf
import Theorems.hex_52.hex_bf.Thm_LateralTheory_DivDb_CycSpec_qzkPf_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.CycSpec_qzkPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.CycSpec_qzkPf
theorem _root_.solution {p : Fin n → Mat C N} {y : Mat C N} {π : Equiv.Perm (Fin n)} (hp : Sys p)
    (h : ∀ j, y * p j = p (π j) * y) (r : Fin n) (v : Fin N → C) (β l : C) (hv : p r *ᵥ v = v) (hv0 : v ≠ 0)
    (hβ : y ^ Function.minimalPeriod π r *ᵥ v = β • v) (hl : l ^ Function.minimalPeriod π r = β) (hl0 : l ≠ 0) :
    ∃ w : Fin N → C, w ≠ 0 ∧ y *ᵥ w = l • w ∧ ∀ q, (∀ m : ℕ, q ≠ (π ^ m) r) → p q *ᵥ w = 0 := by
  set k := Function.minimalPeriod π r with hk
  have kpos : 0 < k := by
    apply Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos π)
    show (⇑π)^[orderOf π] r = r
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
  let S : ℕ → Fin N → C := fun m => (l ^ m)⁻¹ • (y ^ m *ᵥ v)
  refine ⟨∑ m ∈ Finset.range k, S m, ?_, ?_, ?_⟩
  · intro h0
    apply hv0
    have e : p r *ᵥ (∑ m ∈ Finset.range k, S m) = v := by
      rw [Matrix.mulVec_sum, Finset.sum_eq_single 0]
      · simp [S, hv]
      · intro m hm hm0
        simp only [S, Matrix.mulVec_smul, comp hp h r v hv]
        rw [if_neg, smul_zero]
        intro hr
        have hper : Function.IsPeriodicPt π m r := by
          show (⇑π)^[m] r = r
          rw [← Equiv.Perm.coe_pow]; exact hr.symm
        have := hper.minimalPeriod_le (Nat.pos_of_ne_zero hm0)
        have := Finset.mem_range.mp hm
        omega
      · intro h0; exact absurd (Finset.mem_range.mpr kpos) h0
    rw [← e, h0, Matrix.mulVec_zero]
  · have shift : ∑ m ∈ Finset.range k, S (m + 1) = ∑ m ∈ Finset.range k, S m := by
      have a1 := Finset.sum_range_succ' S k
      have a2 := Finset.sum_range_succ S k
      have s0 : S 0 = v := by simp [S]
      have sk : S k = v := by
        simp only [S, hβ, hl, smul_smul]
        rw [inv_mul_cancel₀ (by rw [← hl]; exact pow_ne_zero _ hl0), one_smul]
      rw [s0] at a1; rw [sk] at a2
      exact add_right_cancel (a1.symm.trans a2)
    rw [Matrix.mulVec_sum, ← shift, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [S, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ', smul_smul]
    congr 1
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm l, mul_assoc, mul_inv_cancel₀ hl0, mul_one]
  · intro q hq
    rw [Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp only [S, Matrix.mulVec_smul, comp hp h r v hv, if_neg (hq m), smul_zero]
end LateralTheory.DivDb.CycSpec_qzkPf
