-- Prove2me | Definitions.hex_9e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFgSubalgebraSpecFactorThroughOpenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFgSubalgebraSpecFactorThroughOpenStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:13:25.065052+00:00
-- url     : https://prove2.me/theorems/9e21ae04-b891-59d6-b253-8ba3f82e4125
-- title:
--   Exists Fg Subalgebra Spec Factor Through Open Statement
-- statement:
--   Definitions and structural lemmas for Exists Fg Subalgebra Spec Factor Through Open Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFgSubalgebraSpecFactorThroughOpenStatement.lean

import Mathlib
import Definitions.hex_b9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFgSubalgebraSpecFactorThroughOpen
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnivBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ThetaReal


