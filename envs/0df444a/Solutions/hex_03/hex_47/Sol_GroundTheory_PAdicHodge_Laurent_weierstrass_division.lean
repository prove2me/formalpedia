-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.weierstrass_division
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:03:03.010023+00:00
-- url     : https://prove2.me/submissions/d612a8c9-b632-45bd-a90e-ec3e2e97fd4e

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_20.hex_cb.Thm_GroundTheory_PAdicHodge_Laurent_rev_add
import Theorems.hex_ec.hex_0c.Thm_GroundTheory_PAdicHodge_Laurent_rev_cmul
import Theorems.hex_19.hex_55.Thm_GroundTheory_PAdicHodge_Laurent_weight_rev
import Theorems.hex_ad.hex_5f.Thm_GroundTheory_PAdicHodge_Laurent_convergesAt_rev_iff
import Theorems.hex_dc.hex_0f.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_rev
import Theorems.hex_56.hex_d6.Thm_GroundTheory_PAdicHodge_Laurent_convergesAt_of_support
import Theorems.hex_f9.hex_6e.Thm_GroundTheory_PAdicHodge_Laurent_cmul_add_left_of_support
import Theorems.hex_2b.hex_6b.Thm_GroundTheory_PAdicHodge_Laurent_outQuot_weight_le
import Theorems.hex_c3.hex_49.Thm_GroundTheory_PAdicHodge_Laurent_outQuot_support
import Theorems.hex_12.hex_e1.Thm_GroundTheory_PAdicHodge_Laurent_outRem_support
import Theorems.hex_79.hex_f6.Thm_GroundTheory_PAdicHodge_Laurent_convergesAt_outQuot
import Theorems.hex_7e.hex_b5.Thm_GroundTheory_PAdicHodge_Laurent_outDiv_series
import Theorems.hex_10.hex_a9.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_eq_of_dominant
import Theorems.hex_fd.hex_b6.Thm_GroundTheory_PAdicHodge_Laurent_rev_support
import Theorems.hex_85.hex_d1.Thm_GroundTheory_PAdicHodge_Laurent_rev_dominant
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_3c.hex_66.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_of_support_ge
import Theorems.hex_e3.hex_68.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_of_support_le
import Theorems.hex_96.hex_1c.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_gaussNorm_sub_le
import Theorems.hex_f2.hex_f4.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_add_le
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_7c.hex_3d.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le_of_support_ge
import Theorems.hex_6b.hex_91.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le_of_support_le
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_f8.hex_b6.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_sub_le
import Theorems.hex_aa.hex_69.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_trunc_le
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one


attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev

set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {P : ℤ → K} {L H : ℤ} {τ : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) (hLH : L ≤ H)
    (hs : ∀ n, n < L ∨ H < n → P n = 0) (hPL : P L ≠ 0) (hPH : P H ≠ 0)
    (hin : ∀ i, ‖P i‖ * τ₁ ^ i ≤ ‖P L‖ * τ₁ ^ L) (hout : ∀ i, ‖P i‖ * τ₂ ^ i ≤ ‖P H‖ * τ₂ ^ H)
    {h : ℤ → K} (h₁ : ConvergesAt h τ₁) (h₂ : ConvergesAt h τ₂) :
    ∃ q r : ℤ → K, ConvergesAt q τ₁ ∧ ConvergesAt q τ₂ ∧ (∀ n, n < L ∨ H < n → r n = 0) ∧
      h = cmul q P + r ∧
      gaussNorm q τ₁ ≤ max (gaussNorm h τ₁ / gaussNorm P τ₁) (gaussNorm h τ₂ / gaussNorm P τ₂) ∧
      gaussNorm q τ₂ ≤ max (gaussNorm h τ₁ / gaussNorm P τ₁) (gaussNorm h τ₂ / gaussNorm P τ₂) ∧
      gaussNorm r τ₁ ≤ max (gaussNorm h τ₁ / gaussNorm P τ₁) (gaussNorm h τ₂ / gaussNorm P τ₂) *
        gaussNorm P τ₁ ∧
      gaussNorm r τ₂ ≤ max (gaussNorm h τ₁ / gaussNorm P τ₁) (gaussNorm h τ₂ / gaussNorm P τ₂) *
        gaussNorm P τ₂ := by
  have hτ₂ : 0 < τ₂ := hτ₁.trans_le hτ
  have hPL' : 0 < ‖P L‖ := norm_pos_iff.2 hPL
  have hPH' : 0 < ‖P H‖ := norm_pos_iff.2 hPH
  have hG₁ : gaussNorm P τ₁ = ‖P L‖ * τ₁ ^ L := gaussNorm_eq_of_dominant hs hin
  have hG₂ : gaussNorm P τ₂ = ‖P H‖ * τ₂ ^ H := gaussNorm_eq_of_dominant hs hout
  have hG₁p : 0 < gaussNorm P τ₁ := by rw [hG₁]; positivity
  have hG₂p : 0 < gaussNorm P τ₂ := by rw [hG₂]; positivity
  set M := max (gaussNorm h τ₁ / gaussNorm P τ₁) (gaussNorm h τ₂ / gaussNorm P τ₂)

  set hp := trunc h (Set.Ici H)
  set hm := trunc h (Set.Iio L)
  set h0 := trunc h (Set.Ico L H)
  have hsplit : h = hp + hm + h0 := by
    funext n
    simp only [hp, hm, h0, trunc, Pi.add_apply, Set.indicator_apply, Set.mem_Ici, Set.mem_Iio,
      Set.mem_Ico]
    split_ifs <;> first | (exfalso; omega) | simp

  have hp₂ : ConvergesAt hp τ₂ := h₂.trunc hτ₂ _
  set qp := outQuot P H hp
  set rp := outRem P H hp
  have ep : hp = cmul qp P + rp := outDiv_series hτ₂ hs hPH hout hp₂ fun n hn => by
    simp [hp, trunc, Set.indicator_apply, not_le.2 hn]
  have qp₂ : ConvergesAt qp τ₂ := convergesAt_outQuot hτ₂ hPH hout hp₂
  have qp_supp : ∀ n, n < 0 → qp n = 0 := fun n hn => outQuot_support n hn
  have qp₁ : ConvergesAt qp τ₁ := qp₂.of_support_ge qp_supp hτ₁ hτ
  have gqp₂ : gaussNorm qp τ₂ ≤ gaussNorm h τ₂ / gaussNorm P τ₂ := by
    rw [hG₂]
    refine gaussNorm_le fun j => ?_
    rw [le_div_iff₀ (by positivity)]
    exact (outQuot_weight_le hτ₂ hPH hout hp₂ j).trans (gaussNorm_trunc_le hτ₂ h₂ _)
  have gqp₁ : gaussNorm qp τ₁ ≤ gaussNorm qp τ₂ := by
    simpa using gaussNorm_le_of_support_ge qp_supp qp₂ hτ₁ hτ

  have hτ₁i : 0 < τ₁⁻¹ := inv_pos.2 hτ₁
  have hrevP := rev_support hs
  have hrevPL : rev P (-L) ≠ 0 := by simpa using hPL
  have hrevdom := rev_dominant hτ₁ hin
  have hm₁ : ConvergesAt hm τ₁ := h₁.trunc hτ₁ _
  have hrm : ConvergesAt (rev hm) τ₁⁻¹ := (convergesAt_rev_iff hτ₁).2 hm₁
  set x := outQuot (rev P) (-L) (rev hm)
  set y := outRem (rev P) (-L) (rev hm)
  have ex : rev hm = cmul x (rev P) + y := outDiv_series hτ₁i hrevP hrevPL hrevdom hrm
    fun n hn => by simp [hm, trunc, Set.indicator_apply, show ¬ (-n < L) by omega]
  set qm := rev x
  set rm := rev y
  have em : hm = cmul qm P + rm := by
    have := congrArg rev ex
    rw [rev_rev, rev_add, rev_cmul, rev_rev] at this
    exact this
  have x₁ : ConvergesAt x τ₁⁻¹ := convergesAt_outQuot hτ₁i hrevPL hrevdom hrm
  have qm₁ : ConvergesAt qm τ₁ := by
    have := (convergesAt_rev_iff hτ₁i).2 x₁
    rwa [inv_inv] at this
  have qm_supp : ∀ n, 0 < n → qm n = 0 := fun n hn => outQuot_support (-n) (by omega)
  have qm₂ : ConvergesAt qm τ₂ := qm₁.of_support_le qm_supp hτ₁ hτ
  have gqm₁ : gaussNorm qm τ₁ ≤ gaussNorm h τ₁ / gaussNorm P τ₁ := by
    have e : gaussNorm qm τ₁ = gaussNorm x τ₁⁻¹ := by
      have := gaussNorm_rev (a := x) hτ₁i
      rwa [inv_inv] at this
    rw [e, hG₁]
    refine gaussNorm_le fun j => ?_
    rw [le_div_iff₀ (by positivity)]
    have w := outQuot_weight_le hτ₁i hrevPL hrevdom hrm j
    rw [gaussNorm_rev hτ₁] at w
    have e2 : ‖rev P (-L)‖ * τ₁⁻¹ ^ (-L) = ‖P L‖ * τ₁ ^ L := by
      rw [weight_rev hτ₁, neg_neg]
    rw [e2] at w
    exact w.trans (gaussNorm_trunc_le hτ₁ h₁ _)
  have gqm₂ : gaussNorm qm τ₂ ≤ gaussNorm qm τ₁ := by
    simpa using gaussNorm_le_of_support_le qm_supp qm₁ hτ₁ hτ

  set q := qp + qm
  set r := rp + rm + h0
  have hq₁ : ConvergesAt q τ₁ := qp₁.add hτ₁ qm₁
  have hq₂ : ConvergesAt q τ₂ := qp₂.add hτ₂ qm₂
  have eq : h = cmul q P + r := by
    simp only [q, r]
    rw [cmul_add_left_of_support hs]
    conv_lhs => rw [hsplit, ep, em]
    abel
  have hM1 : gaussNorm h τ₁ / gaussNorm P τ₁ ≤ M := le_max_left _ _
  have hM2 : gaussNorm h τ₂ / gaussNorm P τ₂ ≤ M := le_max_right _ _
  have gq₁ : gaussNorm q τ₁ ≤ M :=
    (gaussNorm_add_le hτ₁ qp₁ qm₁).trans (max_le ((gqp₁.trans gqp₂).trans hM2) (gqm₁.trans hM1))
  have gq₂ : gaussNorm q τ₂ ≤ M :=
    (gaussNorm_add_le hτ₂ qp₂ qm₂).trans (max_le (gqp₂.trans hM2) ((gqm₂.trans gqm₁).trans hM1))
  have hr : r = h - cmul q P := by rw [eq]; abel
  have hP₁ : ConvergesAt P τ₁ := convergesAt_of_support hs τ₁
  have hP₂ : ConvergesAt P τ₂ := convergesAt_of_support hs τ₂
  have gr : ∀ τ, 0 < τ → ConvergesAt h τ → ConvergesAt q τ → ConvergesAt P τ → 0 < gaussNorm P τ →
      gaussNorm h τ / gaussNorm P τ ≤ M → gaussNorm q τ ≤ M → gaussNorm r τ ≤ M * gaussNorm P τ := by
    intro τ hτ0 hhτ hqτ hPτ hGp hb1 hb2
    rw [hr]
    refine (gaussNorm_sub_le hτ0 hhτ (hqτ.cmul hτ0 hPτ)).trans (max_le ?_ ?_)
    · rwa [div_le_iff₀ hGp] at hb1
    · exact (gaussNorm_cmul_le hτ0 hqτ hPτ).trans
        (mul_le_mul_of_nonneg_right hb2 (gaussNorm_nonneg hτ0))
  refine ⟨q, r, hq₁, hq₂, fun n hn => ?_, eq, gq₁, gq₂,
    gr τ₁ hτ₁ h₁ hq₁ hP₁ hG₁p hM1 gq₁, gr τ₂ hτ₂ h₂ hq₂ hP₂ hG₂p hM2 gq₂⟩
  simp only [r, Pi.add_apply]
  have h1 : rp n = 0 := outRem_support hs hPH hLH n (by omega)
  have h2 : rm n = 0 := outRem_support hrevP hrevPL (by omega) (-n) (by omega)
  rw [h1, h2]
  simp [h0, trunc, Set.indicator_apply]
  omega
end GroundTheory.PAdicHodge.Laurent
