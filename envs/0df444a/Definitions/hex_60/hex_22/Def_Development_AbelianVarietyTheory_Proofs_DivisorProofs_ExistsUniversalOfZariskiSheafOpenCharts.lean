-- Prove2me | Definitions.hex_60.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalOfZariskiSheafOpenCharts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalOfZariskiSheafOpenCharts
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:03:05.265417+00:00
-- url     : https://prove2.me/theorems/6022c073-4335-517d-8efd-8fbf200357cf
-- title:
--   Exists Universal Of Zariski Sheaf Open Charts
-- statement:
--   Definitions and structural lemmas for Exists Universal Of Zariski Sheaf Open Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniversalOfZariskiSheafOpenCharts.lean

import Mathlib
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_3b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InverseBundleGeneratorPointOfChartUnitsSections
import Definitions.hex_70.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSheafOfOpenImmersionLocalGlueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.PicGlue Opposite
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
end GlobalTheory


