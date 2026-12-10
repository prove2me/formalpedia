-- Prove2me | Definitions.hex_4c.hex_b4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsDerivAt0Congr
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_IsDerivAt0Congr
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T10:06:10.361488+00:00
-- url     : https://prove2.me/theorems/4cb49141-fc5e-5a6a-84d4-e7f252b9fe44
-- title:
--   Is Deriv At0 Congr
-- statement:
--   Definitions and structural lemmas for Is Deriv At0 Congr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsDerivAt0Congr.lean

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_99.hex_f7.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ChartPeriods
import Definitions.hex_a2.hex_18.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsIsDerivAt0Loc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open scoped Matrix ComplexOrder
noncomputable section
namespace PositivityTheory.Xgp.c_bm_exists_period
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
end PositivityTheory.Xgp.c_bm_exists_period


