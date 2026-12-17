-- Prove2me | solution 1 for AnalyticReference.An.one_le_dimFl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:03:54.573298+00:00
-- url     : https://prove2.me/submissions/00aa9d39-5acb-4d92-9e97-16805b33ecac

import Definitions.hex_0a.hex_9c.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0LogNorm
import Definitions.hex_e7.hex_ed.Def_Development_WeilBound_CoreStatements_CentralCharts_CommonMembers
import Definitions.hex_53.hex_de.Def_Development_WeilBound_CoreStatements_CentralCharts_IsPosPotBlock
import Definitions.hex_b4.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsArithVarOfSncModelStatement
import Definitions.hex_e9.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LowerBoundHeightOnBoundaryStatement
import Definitions.hex_eb.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryPointsClosedStatement
import Definitions.hex_c3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFinsetOfMemNhds
import Definitions.hex_38.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_OneLeDimFl
import Theorems.hex_c4.hex_39.Thm_GlobalTheory_PeriodCoord_card_cmType
import Theorems.hex_15.hex_c5.Thm_GlobalTheory_PeriodExists_card_cmType


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB Filter Topology Metric
namespace AnalyticReference.An
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ Top.dimFl (CMType H) N := by
  have h1 : Fintype.card (CMType H) = Module.finrank ℚ E / 2 := by
    rw [Fintype.card_eq_nat_card]; exact GlobalTheory.PeriodCoord.card_cmType H
  have h2 : 2 ≤ Module.finrank ℚ E := by
    have := IsTotallyComplex.finrank E
    have h0 : 0 < Module.finrank ℚ E := Module.finrank_pos
    omega
  have h3 : 2 * 1 ≤ N * (N - 1) := Nat.mul_le_mul hN (by omega)
  unfold Top.dimFl
  exact Nat.mul_pos (by omega) (by omega)
end AnalyticReference.An
