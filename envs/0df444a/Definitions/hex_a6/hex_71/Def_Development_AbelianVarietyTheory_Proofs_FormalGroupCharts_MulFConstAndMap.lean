-- Prove2me | Definitions.hex_a6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MulFConstAndMap
-- name    : Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MulFConstAndMap
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T15:08:44.749463+00:00
-- url     : https://prove2.me/theorems/a6718548-fceb-44bb-9ce3-5e01aa535acf
-- title:
--   Mul FConst And Map
-- statement:
--   Definitions and structural lemmas for Mul FConst And Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/MulFConstAndMap.lean

import Mathlib
import Definitions.hex_ef.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartFH
import Definitions.hex_c5.hex_86.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_TwoChartSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
namespace GlobalTheory.FormalMul
end GlobalTheory.FormalMul


