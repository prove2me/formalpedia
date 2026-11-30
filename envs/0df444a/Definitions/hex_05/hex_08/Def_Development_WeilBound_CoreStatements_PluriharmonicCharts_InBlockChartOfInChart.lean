-- Prove2me | Definitions.hex_05.hex_08.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_InBlockChartOfInChart
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_InBlockChartOfInChart
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:57:44.753681+00:00
-- url     : https://prove2.me/theorems/0508577a-4b77-527b-8712-7faaa2786fba
-- title:
--   In Block Chart Of In Chart
-- statement:
--   Definitions and structural lemmas for In Block Chart Of In Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/InBlockChartOfInChart.lean

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights.LowerBoundFree
namespace PositivityTheory.Xgp.c_bm_exists_local
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
def HoldsOff (Q₀ : Ideal (MRing J)) (G : Ideal (MRing J) → Prop) : Prop :=
  ∃ (d : K → ℕ) (h : MRing J), IsMultiHomog h d ∧ h ∉ Q₀ ∧ ∀ Q : Ideal (MRing J), h ∉ Q → G Q
variable {Q₀ : Ideal (MRing J)}
end PositivityTheory.Xgp.c_bm_exists_local


