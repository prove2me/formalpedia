-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FA.Flat.levi_log_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:09:11.375937+00:00
-- url     : https://prove2.me/submissions/44c53403-9f26-46ee-93bd-cbb67602d74f

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_7f.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PartialFlagBlocks
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecomposition
import Definitions.hex_c6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SamePotBlock
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_94.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EvalNeZeroOfNotMem
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FA GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FA GlobalTheory.CompanionTheory.Ar.PB.FA.Flat
namespace GlobalTheory.CompanionTheory.Ar.PB.FA.Flat
theorem _root_.solution {e : ℕ} {G : (Fin e → ℂ) → ℂ} {u : Fin e → ℂ} (hG : AnalyticAt ℂ G u) (h0 : G u ≠ 0)
    (w : Fin e → ℂ) : levi (fun y => Real.log ‖G y‖) u w = 0 := by
  have h1 : AnalyticAt ℂ (fun y => Complex.log (G y / G u)) u :=
    (hG.div_const (c := G u)).clog (by simp [div_self h0])
  have h2 : (fun y => Real.log ‖G y‖) =ᶠ[𝓝 u]
      fun y => (Complex.log (G y / G u)).re + Real.log ‖G u‖ * (fun _ => (1 : ℝ)) y := by
    filter_upwards [hG.continuousAt.eventually_ne h0] with y hy
    rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 hy) (norm_ne_zero_iff.2 h0)]
    ring
  have h3 : ContDiffAt ℝ 2 (fun y => (Complex.log (G y / G u)).re) u :=
    Complex.reCLM.contDiff.contDiffAt.comp u (h1.restrictScalars (𝕜 := ℝ)).contDiffAt
  rw [levi_congr h2, levi_add_smul _ h3 contDiffAt_const, levi_re_analytic h1]
  simp [levi]
end GlobalTheory.CompanionTheory.Ar.PB.FA.Flat
