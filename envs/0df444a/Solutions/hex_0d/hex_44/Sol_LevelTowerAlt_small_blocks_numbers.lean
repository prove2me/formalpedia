-- Prove2me | solution 1 for LevelTowerAlt.small_blocks_numbers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:30:05.467335+00:00
-- url     : https://prove2.me/submissions/c2e342bd-d3c9-47f9-a1fd-85c33ef9852f

import Definitions.hex_36.hex_33.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FlatSat
import Definitions.hex_fb.hex_80.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemOfEig
import Definitions.hex_bb.hex_f6.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsAction
import Definitions.hex_30.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CmHostRankBounds
import Definitions.hex_38.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartIntegralPointStatement
import Definitions.hex_63.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFamilyExistsOnEigenspaceStatement
import Definitions.hex_97.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LabelledDegreeCommensurableBoundStatement
import Definitions.hex_0f.hex_68.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumLogPrimeDivPredLeLogStatement
import Definitions.hex_30.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LabelledDegreeEqLogIndexStatement
import Definitions.hex_7c.hex_89.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamilyStatement
import Definitions.hex_b9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompactDatumIntersectionStatement
import Definitions.hex_2a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspCorrespondenceBoundStatement
import Definitions.hex_ef.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartLieSignatureStatement
import Definitions.hex_7f.hex_72.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_HeightComparisonGlobalModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open LevelTowerAlt
namespace LevelTowerAlt
theorem _root_.solution {f j r Ca C1 La X rd l4 T : ℝ} (hf : 0 ≤ f) (hj : 0 ≤ j) (hr0 : 0 ≤ r) (hrj : r ≤ j)
    (hLa : 0 ≤ La) (hrd : 0 ≤ rd) (hl4 : l4 ≤ La) (hX : X ≤ (2 * C1 + 2) * La) (hT : T ≤ Ca * (f * j) * La) :
    f * (j * X) - f * (r * rd) + T + f * r / 2 * l4 ≤ (2 * C1 + 2 + Ca + 1) * f * j * La := by
  have hfj : 0 ≤ f * j := mul_nonneg hf hj
  have h1 : f * (j * X) ≤ f * j * ((2 * C1 + 2) * La) := by
    rw [← _root_.mul_assoc]
    exact mul_le_mul_of_nonneg_left hX hfj
  have h2 : 0 ≤ f * (r * rd) := mul_nonneg hf (mul_nonneg hr0 hrd)
  have h3 : f * r / 2 * l4 ≤ f * j * La := by
    have h4 : f * r / 2 * l4 ≤ f * r / 2 * La := mul_le_mul_of_nonneg_left hl4 (by positivity)
    have h5 : f * r / 2 * La ≤ f * r * La := by
      have : 0 ≤ f * r * La := by positivity
      nlinarith
    have h6 : f * r * La ≤ f * j * La :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrj hf) hLa
    linarith
  nlinarith
end LevelTowerAlt
