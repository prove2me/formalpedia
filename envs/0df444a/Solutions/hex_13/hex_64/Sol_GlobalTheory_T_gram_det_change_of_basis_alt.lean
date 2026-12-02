-- Prove2me | solution 1 for GlobalTheory.T.gram_det_change_of_basis_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T17:36:53.781621+00:00
-- url     : https://prove2.me/submissions/f48e50be-5837-4fa5-b4df-6a7949caee06

import Mathlib
import Definitions.hex_5c.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetChange
import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_e0.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PPartRealSmul
import Definitions.hex_18.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetChangeStatement
import Theorems.hex_46.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Chart_PointLog_log_det_change


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (R : RiemLat E g Λ) (m : ℕ) (bb d : Fin m → Fin g → ℂ) (Y M : Matrix (Fin m) (Fin m) ℂ) (κ : ℝ), 0 < κ → (∀ b, d b = ∑ c, Y c b • bb c) → R.gram d * M = (κ : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) → M.PosDef → Y.det ≠ 0 ∧ -Real.log M.det.re = 2 * Real.log ‖Y.det‖ + Real.log (R.gram bb).det.re - m * Real.log κ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Chart.PointLog.log_det_change | exact GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Chart.PointLog.log_det_change | (intros; apply GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Chart.PointLog.log_det_change <;> assumption)
end _root_.GlobalTheory.T
