-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_dens.maDens_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:02:17.13913+00:00
-- url     : https://prove2.me/submissions/d4e832c8-4a11-44b3-acc0-f059243b9bbf

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_64.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDens
import Theorems.hex_1e.hex_e2.Thm_P2M_ReciprocityTheory_AnForm_A_hessC_add_re_analytic__51ad31de6cad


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
namespace PositivityTheory.Xgp.sq_dens
theorem _root_.solution {D : ℕ} (φ ψ : Fin D → (Fin D → ℂ) → ℝ) (z : Fin D → ℂ) (h : ∀ r, PH z (φ r) (ψ r))
    (hψ : ∀ r, ContDiffAt ℝ 2 (ψ r) z) : maDens φ z = maDens ψ z := by
  have e : ∀ r, hessC (φ r) z = hessC (ψ r) z := by
    intro r
    obtain ⟨H, hH, hev⟩ := h r
    have hev' : φ r =ᶠ[𝓝 z] fun w => ψ r w + (H w).re := hev
    have h2 : fderiv ℝ (fderiv ℝ (φ r)) z = fderiv ℝ (fderiv ℝ (fun w => ψ r w + (H w).re)) z :=
      hev'.fderiv.fderiv_eq
    have h1 : hessC (φ r) z = hessC (fun w => ψ r w + (H w).re) z := by
      unfold hessC
      rw [h2]
    rw [h1]
    exact ReciprocityTheory.AnForm.A.hessC_add_re_analytic' _ _ _ (hψ r) hH
  have : (fun r => hessC (φ r) z) = fun r => hessC (ψ r) z := funext e
  simp only [maDens, this]
end PositivityTheory.Xgp.sq_dens
