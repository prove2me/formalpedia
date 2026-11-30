-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_dens.Y0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:44:19.282707+00:00
-- url     : https://prove2.me/submissions/aeaae053-374e-4c99-a504-f307e4bb305d

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_64.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDens
import Theorems.hex_b4.hex_0e.Thm_P2M_PositivityTheory_Xgp_sq_dens_PH_congr__115907b9dce7
import Theorems.hex_5b.hex_85.Thm_PositivityTheory_Xgp_sq_dens_PH_comp
import Theorems.hex_55.hex_13.Thm_PositivityTheory_Xgp_sq_dens_lin_analyticAt
import Theorems.hex_7d.hex_5e.Thm_P2M_PositivityTheory_Xgp_sq_dens_lin__0_97d9cf1d0921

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
theorem _root_.solution (n : ℕ) {z : Fin (d + 2) → ℂ} (hz : Fin.tail (Fin.tail z) ∈ Q.U n) :
    PH z (fun z' => ∑ a, (ε a : ℝ) * (SY.potH a).φ (Q.ΦY n (lin (τ0 d) z)) (Q.ΦY n (lin (τ0 d) z')))
      (fun z' => xiPot (Q.G n (Fin.tail (Fin.tail z'))) (z' 0)) := by
  have hz0 : Fin.tail (lin (τ0 d) z) ∈ Q.U n := by rw [lin_τ0, Fin.tail_cons]; exact hz
  obtain ⟨H, hH, hev⟩ := Q.xi_pot n (lin (τ0 d) z) hz0
  refine (PH.comp (lin_analyticAt (τ0 d) z) (f := fun ζ => ∑ a, (ε a : ℝ) * (SY.potH a).φ (Q.ΦY n (lin (τ0 d) z)) (Q.ΦY n ζ))
    (g := fun ζ => xiPot (Q.G n (Fin.tail ζ)) (ζ 0)) ⟨H, hH, hev⟩).congr' (fun w => rfl) (fun w => ?_)
  rw [lin_τ0, Fin.tail_cons, Fin.cons_zero]
end PositivityTheory.Xgp.sq_dens
