-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_dens.xi_cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:12:41.826167+00:00
-- url     : https://prove2.me/submissions/0f3e7fe6-8947-4090-a55b-9c9192094784

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_64.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDens
import Theorems.hex_5b.hex_85.Thm_PositivityTheory_Xgp_sq_dens_PH_comp
import Theorems.hex_35.hex_a4.Thm_PositivityTheory_Xgp_sq_dens_lin_contDiff
import Theorems.hex_73.hex_29.Thm_PositivityTheory_Xgp_sq_dens_contDiffAt_xiPot
import Theorems.hex_58.hex_86.Thm_PositivityTheory_Xgp_sq_dens_G_cd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.sq_dens
open scoped ComplexOrder ContDiff
variable {d : ℕ} {σ : Type} [Fintype σ] {SY : AnSys (d + 1) σ} {a₀ : σ} {ε : σ → ℤ} (Q : AnSq SY a₀ ε)
namespace PositivityTheory.Xgp.sq_dens
theorem _root_.solution {D : ℕ} (n : ℕ) (τ : Fin d → Fin D) (j : Fin D) {z : Fin D → ℂ} (hz : lin τ z ∈ Q.U n) :
    ContDiffAt ℝ 2 (fun z' => xiPot (Q.G n (lin τ z')) (z' j)) z :=
  contDiffAt_xiPot (fun p q => (G_cd Q n p q hz).comp z (lin_contDiff τ).contDiffAt)
    (contDiff_apply ℝ ℂ j).contDiffAt (Q.G_pos n _ hz)
end PositivityTheory.Xgp.sq_dens
