-- Prove2me | solution 1 for GlobalTheory.PoinSumBound.ballB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:38:55.142867+00:00
-- url     : https://prove2.me/submissions/464f625b-b7af-4d4e-8c49-02930aede0ad

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_2a.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPf
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoinConvBdd
import Theorems.hex_ac.hex_c8.Thm_GlobalTheory_PoinSumBound_sumBall
import Theorems.hex_97.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_Bset_mono
import Theorems.hex_ff.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_differentiable_lact
import Theorems.hex_88.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_key_int
import Theorems.hex_8a.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_lactDom
import Theorems.hex_1c.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_sq_pow_half
import Theorems.hex_9d.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_subMean_holds
import Theorems.hex_74.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_supR_mono
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.PoinSumBound
open Topology Filter ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open scoped Matrix ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.PoinSumBound
theorem _root_.solution (X : Data E r) (x0 : Frame X.Ψ r) (la : Wt X.Ψ r) (W : Frame X.Ψ r → ℝ≥0∞) (bb : ℝ)
    (F : V (nd X) → ℂ) (P : Frame X.Ψ r → ℂ) (H : HypS X x0 la W bb F P)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : ∃ C : ℝ, ∀ x ∈ X.dom, IsOrth X x →
      ∑' γ : X.Γ, ‖P (lact γ.1 x)‖ₑ ≤ ENNReal.ofReal C * supR X la W ρ x := by
  obtain ⟨ρ0, hρ0, hρ01, CB, hCB, hS'⟩ := sumBall X x0 la W bb F P H
  set ρ' := min ρ ρ0 with hρ'
  obtain ⟨CA, hCA, hA'⟩ := (subMean_holds (E := E)) r X la ρ' (lt_min hρ hρ0) ((min_le_left _ _).trans hρ1)
  obtain ⟨-, -, hW, ⟨c, hc, hcW⟩, -, -, -, hP, -⟩ := H
  refine ⟨(CA ^ (1 / 2 : ℝ) * CB).toReal, fun x hx hxo => ?_⟩
  rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hCA.ne) hCB.ne)]
  have hsum := hS' x hx hxo
  set I : X.Γ → ℝ≥0∞ := fun γ => ∫⁻ w in Bset X x ρ0,
    ‖P (lact γ.1 (cpt X x w))‖ₑ ^ 2 * W (lact γ.1 (cpt X x w)) with hIdef
  set I' : X.Γ → ℝ≥0∞ := fun γ => ∫⁻ w in Bset X x ρ',
    ‖P (lact γ.1 (cpt X x w))‖ₑ ^ 2 * W (lact γ.1 (cpt X x w)) with hI'def
  have hII : ∀ γ, I' γ ≤ I γ := fun γ => lintegral_mono_set (Bset_mono X x (min_le_right _ _))
  have hIfin : ∀ γ, I γ ≠ ⊤ := by
    intro γ h
    have h1 : I γ ^ (1 / 2 : ℝ) ≤ CB := (ENNReal.le_tsum γ).trans hsum
    rw [h, ENNReal.top_rpow_of_pos (by norm_num)] at h1
    exact hCB.ne (top_le_iff.1 h1)
  have hterm : ∀ γ : X.Γ, ‖P (lact γ.1 x)‖ₑ ≤ CA ^ (1 / 2 : ℝ) * supR X la W ρ x * I γ ^ (1 / 2 : ℝ) := by
    intro γ
    have hPγ : DifferentiableOn ℂ (fun y => P (lact γ.1 y)) X.dom :=
      hP.1.comp (differentiable_lact γ.1).differentiableOn fun y hy => lactDom X γ.2 hy
    have h1 := hA' _ hPγ x hx hxo
    have h2 := key_int X la W hW hc hcW P hP.1 γ.2 (ne_top_of_le_ne_top (hIfin γ) (hII γ))
    have h3 : ‖P (lact γ.1 x)‖ₑ ^ 2 ≤ CA * (supR X la W ρ x ^ 2 * I γ) := by
      refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) zero_le)
      gcongr
      · exact supR_mono X la W (min_le_left _ _) x
      · exact hII γ
    calc ‖P (lact γ.1 x)‖ₑ = (‖P (lact γ.1 x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) := (sq_pow_half _).symm
      _ ≤ (CA * (supR X la W ρ x ^ 2 * I γ)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h3 (by norm_num)
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          sq_pow_half, mul_assoc]
  calc ∑' γ : X.Γ, ‖P (lact γ.1 x)‖ₑ
      ≤ ∑' γ, CA ^ (1 / 2 : ℝ) * supR X la W ρ x * I γ ^ (1 / 2 : ℝ) := ENNReal.tsum_le_tsum hterm
    _ = CA ^ (1 / 2 : ℝ) * supR X la W ρ x * ∑' γ, I γ ^ (1 / 2 : ℝ) := ENNReal.tsum_mul_left
    _ ≤ CA ^ (1 / 2 : ℝ) * supR X la W ρ x * CB := mul_le_mul_of_nonneg_left hsum zero_le
    _ = CA ^ (1 / 2 : ℝ) * CB * supR X la W ρ x := by ring
end GlobalTheory.PoinSumBound
