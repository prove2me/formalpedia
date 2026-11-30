-- Prove2me | solution 1 for GroundTheory.PAdicHodge.eq_rpow_of_logConvex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:07:51.306383+00:00
-- url     : https://prove2.me/submissions/3c63b332-4b81-42ca-885e-745b0347a490

import Mathlib
import Definitions.hex_98.hex_fc.Def_GroundTheory_PAdicHodge_SlopeDescentBounded
import Definitions.hex_97.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaFixedBridge
import Definitions.hex_cc.hex_73.Def_GroundTheory_PAdicHodge_ExtRobbaFixedUnif
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Theorems.hex_14.hex_6f.Thm_GroundTheory_PAdicHodge_rpow_interp_eq
import Theorems.hex_82.hex_c4.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_pow_mul
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_a8.hex_35.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow_succ
import Theorems.hex_32.hex_08.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow_zero
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
namespace GroundTheory.PAdicHodge
theorem _root_.solution {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {Q : ℕ} (hQ : 2 ≤ Q)
    (f : ℝ → ℝ) (hpos : ∀ s, 0 < s → s ≤ σ → 0 < f s)
    (hpow : ∀ s, 0 < s → s ≤ σ → f (s ^ Q) = f s ^ Q)
    (hconv : ∀ a r b t : ℝ, 0 < a → a ≤ r → r ≤ b → b ≤ σ → 0 ≤ t → t ≤ 1 →
      r = a ^ (1 - t) * b ^ t → f r ≤ f a ^ (1 - t) * f b ^ t) :
    ∃ c : ℝ, ∀ s, 0 < s → s ≤ σ → f s = s ^ c := by
  have hlogσ : Real.log σ ≠ 0 := (Real.log_neg hσ0 hσ1).ne
  set c := Real.log (f σ) / Real.log σ with hc
  refine ⟨c, ?_⟩
  have hfσ : f σ = σ ^ c := by
    rw [Real.rpow_def_of_pos hσ0, hc, mul_div_cancel₀ _ hlogσ, Real.exp_log (hpos σ hσ0 le_rfl)]
  have hpowQ : ∀ x : ℝ, 0 ≤ x → (x ^ Q) ^ c = (x ^ c) ^ Q := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_mul hx, mul_comm]
  have hσQ : ∀ J : ℕ, 0 < σ ^ Q ^ J ∧ σ ^ Q ^ J ≤ σ ∧ f (σ ^ Q ^ J) = (σ ^ Q ^ J) ^ c := by
    intro J
    induction J with
    | zero => simp only [pow_zero, pow_one]; exact ⟨hσ0, le_rfl, hfσ⟩
    | succ J ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      have e : σ ^ Q ^ (J + 1) = (σ ^ Q ^ J) ^ Q := by rw [← pow_mul, ← pow_succ]
      refine ⟨pow_pos hσ0 _, pow_le_of_le_one hσ0.le hσ1.le (by positivity), ?_⟩
      rw [e, hpow _ h0 h1, h2, hpowQ _ h0.le]

  have hupper : ∀ s, 0 < s → s ≤ σ → f s ≤ s ^ c := by
    intro s hs0 hsσ
    rcases hsσ.lt_or_eq with hlt | heq
    · obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hs0 hσ1
      have hJ' : σ ^ Q ^ J < s := by
        refine lt_of_le_of_lt (pow_le_pow_of_le_one hσ0.le hσ1.le ?_) hJ
        exact (Nat.lt_pow_self (by omega)).le
      obtain ⟨t, ht0, ht1, hst⟩ := TeichLift.exists_interp_exponent (hσQ J).1 hJ' hlt
      have h := hconv _ s σ t (hσQ J).1 hJ'.le hlt.le le_rfl ht0.le ht1.le hst
      rw [(hσQ J).2.2, hfσ, ← rpow_interp_eq (hσQ J).1.le hσ0.le, ← hst] at h
      exact h
    · rw [heq, hfσ]

  have hlower1 : ∀ s, 0 < s → s ≤ σ ^ Q → s ^ c ≤ f s := by
    intro s hs0 hsQ
    have hσQσ : σ ^ Q < σ := pow_lt_self_of_lt_one₀ hσ0 hσ1 (by omega)
    rcases hsQ.lt_or_eq with hlt | heq
    · obtain ⟨t, ht0, ht1, hst⟩ := TeichLift.exists_interp_exponent hs0 hlt hσQσ
      have h := hconv s (σ ^ Q) σ t hs0 hlt.le hσQσ.le le_rfl ht0.le ht1.le hst
      have h1 := (hσQ 1).2.2
      rw [pow_one] at h1
      rw [h1, hfσ, hst, rpow_interp_eq hs0.le hσ0.le] at h
      by_contra hcon
      rw [not_le] at hcon
      have hlt2 : f s ^ (1 - t) < (s ^ c) ^ (1 - t) :=
        Real.rpow_lt_rpow (hpos s hs0 (hsQ.trans hσQσ.le)).le hcon (by linarith)
      have := mul_lt_mul_of_pos_right hlt2 (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hσ0 c) t)
      linarith
    · have h1 := (hσQ 1).2.2
      rw [pow_one] at h1
      rw [heq, h1]
  have hlower : ∀ s, 0 < s → s ≤ σ → s ^ c ≤ f s := by
    intro s hs0 hsσ
    rcases le_or_gt s (σ ^ Q) with h | h
    · exact hlower1 s hs0 h
    · have hsQ : s ^ Q ≤ σ ^ Q := pow_le_pow_left₀ hs0.le hsσ Q
      have h2 := hlower1 (s ^ Q) (pow_pos hs0 Q) hsQ
      rw [hpow s hs0 hsσ, hpowQ s hs0.le] at h2
      exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hs0.le c) (hpos s hs0 hsσ).le
        (by omega)).1 h2
  intro s hs0 hsσ
  exact le_antisymm (hupper s hs0 hsσ) (hlower s hs0 hsσ)
end GroundTheory.PAdicHodge
