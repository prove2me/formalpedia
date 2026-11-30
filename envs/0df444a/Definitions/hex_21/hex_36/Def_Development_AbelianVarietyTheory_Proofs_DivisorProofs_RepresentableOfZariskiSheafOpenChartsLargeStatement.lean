-- Prove2me | Definitions.hex_21.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentableOfZariskiSheafOpenChartsLargeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentableOfZariskiSheafOpenChartsLargeStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:35:47.105017+00:00
-- url     : https://prove2.me/theorems/21367cad-6389-58e8-98cd-de0ab241fdee
-- title:
--   Representable Of Zariski Sheaf Open Charts Large Statement
-- statement:
--   Definitions and structural lemmas for Representable Of Zariski Sheaf Open Charts Large Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentableOfZariskiSheafOpenChartsLargeStatement.lean

import Mathlib
import Definitions.hex_c9.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentableOfZariskiSheafOpenChartsLarge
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


