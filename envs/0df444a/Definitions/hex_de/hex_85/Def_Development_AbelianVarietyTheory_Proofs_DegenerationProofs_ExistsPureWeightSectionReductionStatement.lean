-- Prove2me | Definitions.hex_de.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPureWeightSectionReductionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPureWeightSectionReductionStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T15:53:40.249939+00:00
-- url     : https://prove2.me/theorems/de85c3b4-4a44-5cb2-8ad1-3cfdc0a6c52f
-- title:
--   Exists Pure Weight Section Reduction Statement
-- statement:
--   Definitions and structural lemmas for Exists Pure Weight Section Reduction Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPureWeightSectionReductionStatement.lean

import Mathlib
import Definitions.hex_37.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPureWeightSectionReduction
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasWtZero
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite


