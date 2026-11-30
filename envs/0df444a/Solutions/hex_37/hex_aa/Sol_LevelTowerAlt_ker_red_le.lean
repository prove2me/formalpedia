-- Prove2me | solution 1 for LevelTowerAlt.ker_red_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:04:26.305272+00:00
-- url     : https://prove2.me/submissions/002ab618-4cb4-496e-aced-267c6cacf5ac

import Mathlib
import Definitions.hex_4b.hex_a1.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AevalZeroOfMem
import Definitions.hex_d4.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PFunctionFieldFinite
import Definitions.hex_be.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PMChartTrdeg
import Definitions.hex_d7.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PMChartHomog
import Definitions.hex_11.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PMChartDehomog
import Definitions.hex_6f.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNefAddBlock
import Definitions.hex_e1.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ProjContract
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Definitions.hex_14.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectionFormulaDegree
import Definitions.hex_f4.hex_a0.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsCurvePoint
import Theorems.hex_d5.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_ker_red_0b1d28022722


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo PositivityTheory.HtPt GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.CoordinateConeArithVar
open LevelTowerAlt
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] (p : ℕ) [Fact p.Prime]
namespace LevelTowerAlt
theorem _root_.solution {W : Ideal (MRing J)} (hpW : (C (p : ℤ) : MRing J) ∈ W) :
    RingHom.ker (Bridge.GeoNum.red (ι := J) p) ≤ W := by
  classical
  rw [Bridge.GeoNum.ker_red, Ideal.span_le, Set.singleton_subset_iff]
  exact hpW
end LevelTowerAlt
