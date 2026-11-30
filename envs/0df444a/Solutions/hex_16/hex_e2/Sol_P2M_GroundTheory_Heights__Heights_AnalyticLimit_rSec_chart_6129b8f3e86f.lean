-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_rSec_chart_6129b8f3e86f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:31.870551+00:00
-- url     : https://prove2.me/submissions/533767ee-c2c6-41e1-a4d4-f83ea5a28eb6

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
import Theorems.hex_df.hex_af.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_rSec_local_d29f93009cf4
import Theorems.hex_2a.hex_5d.Thm_ReciprocityTheory_AnForm_A_le_tmax
import Theorems.hex_55.hex_16.Thm_ReciprocityTheory_AnForm_A_regMaxLevi_thm
import Theorems.hex_a4.hex_02.Thm_ReciprocityTheory_AnForm_A_regMax_thm
import Theorems.hex_cc.hex_c5.Thm_ReciprocityTheory_AnForm_A_tmax_le
import Theorems.hex_d0.hex_6b.Thm_ReciprocityTheory_AnForm_A_two_le_inf
import Theorems.hex_36.hex_4e.Thm_ReciprocityTheory_AnForm_M_PLC_two_le_inf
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
theorem _root_.solution {A : FinHolAtlas D X} {L : LocPot X} {s : X → X → ℂ} (hL : IsPotential A L)
    (hs : IsSection A L s) (k : Fin A.n) {y : Fin D → ℂ} (hy : y ∈ (A.chart k).target)
    (hq : (A.chart k).symm y ∈ secOpen s) :
    ContDiffAt ℝ ∞ (rSec L s ∘ (A.chart k).symm) y ∧ ∀ v : Fin D → ℂ,
      levi (rSec L s ∘ (A.chart k).symm) y v =
        2 * levi (L.φ ((A.chart k).symm y) ∘ (A.chart k).symm) y v := by
  set q := (A.chart k).symm y
  obtain ⟨V, hV, hqV, hVU, G, hG, hEq⟩ := rSec_local hL hs hq
  have hO : IsOpen ((A.chart k).target ∩ (A.chart k).symm ⁻¹' V) :=
    (A.chart k).isOpen_inter_preimage_symm hV
  have hyO : y ∈ (A.chart k).target ∩ (A.chart k).symm ⁻¹' V := ⟨hy, hqV⟩
  have hGa : AnalyticAt ℂ (G ∘ (A.chart k).symm) y := hG k y hyO
  have hRe : ContDiffAt ℝ ∞ (fun y' => (G ((A.chart k).symm y')).re) y := by
    have := (Complex.reCLM.contDiff (𝕜 := ℝ) (n := ∞)).contDiffAt.comp y
      ((hGa.contDiffAt (n := ∞)).restrict_scalars ℝ)
    simpa [Function.comp_def] using this
  have hφ : ContDiffAt ℝ ∞ (L.φ q ∘ (A.chart k).symm) y :=
    (hL.1 q k).contDiffAt (((A.chart k).isOpen_inter_preimage_symm (L.isOpen_U q)).mem_nhds
      ⟨hy, L.mem_U q⟩)
  have hev : rSec L s ∘ (A.chart k).symm =ᶠ[𝓝 y] fun y' =>
      (Real.exp 1 + (-2) * (G ((A.chart k).symm y')).re) + 2 * (L.φ q ∘ (A.chart k).symm) y' := by
    filter_upwards [hO.mem_nhds hyO] with y' hy'
    simp only [Function.comp]
    rw [hEq _ hy'.2]
    ring
  have hc : ContDiffAt ℝ ∞ (fun y' => Real.exp 1 + (-2) * (G ((A.chart k).symm y')).re) y :=
    contDiffAt_const.add (contDiffAt_const.mul hRe)
  refine ⟨(hc.add (contDiffAt_const.mul hφ)).congr_of_eventuallyEq hev, fun v => ?_⟩
  have h1 := levi_add_smul (f := fun y' => Real.exp 1 + (-2) * (G ((A.chart k).symm y')).re)
    (g := L.φ q ∘ (A.chart k).symm) 2 (hc.of_le ReciprocityTheory.AnForm.A.two_le_inf)
    (hφ.of_le ReciprocityTheory.AnForm.A.two_le_inf) v
  have h2 := levi_add_smul (f := fun _ : Fin D → ℂ => Real.exp 1)
    (g := fun y' => (G ((A.chart k).symm y')).re) (-2) contDiffAt_const
    (hRe.of_le ReciprocityTheory.AnForm.A.two_le_inf) v
  have h0 : levi (fun y' => (G ((A.chart k).symm y')).re) y v = 0 := levi_re_analytic hGa v
  rw [levi_congr hev v, h1, h2, levi_const, h0]
  ring
end GroundTheory.Heights₂.Heights.AnalyticLimit
