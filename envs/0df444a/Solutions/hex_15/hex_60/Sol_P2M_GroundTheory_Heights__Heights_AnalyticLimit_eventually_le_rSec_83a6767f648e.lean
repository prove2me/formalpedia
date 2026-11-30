-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_eventually_le_rSec_83a6767f648e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:42:40.526369+00:00
-- url     : https://prove2.me/submissions/271358d8-e49b-4b0c-947e-e70430abe026

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_7c.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PChartLeviThGe
import Definitions.hex_e4.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEWeight
import Definitions.hex_dd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETailLog
import Definitions.hex_f3.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PKaehlerBound
import Definitions.hex_11.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLogNormHolo
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_b0.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaEWeight
import Theorems.hex_e4.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuous_normSec_92c5dc16ed1d
import Theorems.hex_2a.hex_5d.Thm_ReciprocityTheory_AnForm_A_le_tmax
import Theorems.hex_55.hex_16.Thm_ReciprocityTheory_AnForm_A_regMaxLevi_thm
import Theorems.hex_a4.hex_02.Thm_ReciprocityTheory_AnForm_A_regMax_thm
import Theorems.hex_cc.hex_c5.Thm_ReciprocityTheory_AnForm_A_tmax_le
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm (levi levi_congr levi_add_smul levi_re_analytic levi_zero)
open ReciprocityTheory.AnForm.A (regMax regMax_thm regMaxLevi_thm tmax le_tmax tmax_le)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsPsh logNormSec)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {A : FinHolAtlas D X} {L : LocPot X} {s : X → X → ℂ}
    (hL : IsPotential A L) (hs : IsSection A L s) {c₀ : ℝ} (hc₀ : 0 < c₀) {q : X}
    (hq : q ∉ secOpen s) (B : ℝ) : ∀ᶠ z in 𝓝 q, z ∈ secOpen s → B ≤ c₀ * rSec L s z := by
  set δ := Real.exp ((Real.exp 1 - B / c₀) / 2)
  have hq0 : ‖s q q‖ * Real.exp (-L.φ q q) = 0 := by
    have h : s q q = 0 := by
      by_contra h
      exact hq h
    simp [h]
  have hT := (continuous_normSec hL hs).continuousAt (x := q)
  have hev : ∀ᶠ z in 𝓝 q, ‖s z z‖ * Real.exp (-L.φ z z) < δ :=
    hT.eventually (gt_mem_nhds (by
      show ‖s q q‖ * Real.exp (-L.φ q q) < δ
      rw [hq0]
      exact Real.exp_pos _))
  filter_upwards [hev] with z hz hzY
  have hpos : 0 < ‖s z z‖ * Real.exp (-L.φ z z) :=
    mul_pos (norm_pos_iff.2 hzY) (Real.exp_pos _)
  have hlog : logNormSec L s z < (Real.exp 1 - B / c₀) / 2 := by
    have := Real.log_lt_log hpos hz
    rwa [Real.log_exp] at this
  have hr : B / c₀ < rSec L s z := by
    unfold rSec
    linarith
  rw [div_lt_iff₀ hc₀] at hr
  linarith
end GroundTheory.Heights₂.Heights.AnalyticLimit
