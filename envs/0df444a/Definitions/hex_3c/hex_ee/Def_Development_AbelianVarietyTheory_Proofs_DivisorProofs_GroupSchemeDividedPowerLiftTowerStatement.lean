-- Prove2me | Definitions.hex_3c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupSchemeDividedPowerLiftTowerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupSchemeDividedPowerLiftTowerStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T02:06:38.782148+00:00
-- url     : https://prove2.me/theorems/3cee640f-c8a6-549a-98fe-3297d8957f2d
-- title:
--   Group Scheme Divided Power Lift Tower Statement
-- statement:
--   Definitions and structural lemmas for Group Scheme Divided Power Lift Tower Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupSchemeDividedPowerLiftTowerStatement.lean

import Mathlib
import Definitions.hex_6d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupSchemeDividedPowerLiftTower
import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory


