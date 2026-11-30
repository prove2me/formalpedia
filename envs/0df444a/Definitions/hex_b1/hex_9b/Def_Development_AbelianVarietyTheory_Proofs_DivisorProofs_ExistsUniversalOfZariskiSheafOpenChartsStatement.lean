-- Prove2me | Definitions.hex_b1.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalOfZariskiSheafOpenChartsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalOfZariskiSheafOpenChartsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T10:16:01.937035+00:00
-- url     : https://prove2.me/theorems/b19bd984-57f4-5b5e-817d-b7c979880310
-- title:
--   Exists Universal Of Zariski Sheaf Open Charts Statement
-- statement:
--   Definitions and structural lemmas for Exists Universal Of Zariski Sheaf Open Charts Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniversalOfZariskiSheafOpenChartsStatement.lean

import Mathlib
import Definitions.hex_60.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalOfZariskiSheafOpenCharts
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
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


