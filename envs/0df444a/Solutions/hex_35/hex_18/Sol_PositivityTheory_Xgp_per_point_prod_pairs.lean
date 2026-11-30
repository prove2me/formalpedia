-- Prove2me | solution 1 for PositivityTheory.Xgp.per_point.prod_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:01:11.316795+00:00
-- url     : https://prove2.me/submissions/19dc6b3b-4241-427d-80ac-af9ddb7683fc

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_8b.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LeviDiagonalOfIsPeriodChart
import Definitions.hex_e9.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityDiagonalLeviStatement
import Definitions.hex_74.hex_4d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerPoint
import Theorems.hex_fd.hex_d7.Thm_PositivityTheory_Xgp_per_diag_PerDiag_PlurRe_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.per_point
namespace PositivityTheory.Xgp.per_point
theorem _root_.solution {N : ℕ} (f : Fin N → Fin N → ℝ) :
    ∏ q : Pairs N, f q.1.1 q.1.2 = ∏ i : Fin N, ∏ l ∈ Finset.Ioi i, f i l := by
  rw [← Finset.prod_subtype (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2) (by simp)
    (fun p => f p.1 p.2), Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter]
  congr 1
  ext l
  simp
end PositivityTheory.Xgp.per_point
