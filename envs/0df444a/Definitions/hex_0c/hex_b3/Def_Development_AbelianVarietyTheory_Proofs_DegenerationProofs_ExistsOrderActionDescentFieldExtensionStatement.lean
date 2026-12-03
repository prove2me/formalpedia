-- Prove2me | Definitions.hex_0c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOrderActionDescentFieldExtensionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOrderActionDescentFieldExtensionStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T08:16:40.231667+00:00
-- url     : https://prove2.me/theorems/0cb3ec92-cde1-5758-9064-791073845644
-- title:
--   Exists Order Action Descent Field Extension Statement
-- statement:
--   Definitions and structural lemmas for Exists Order Action Descent Field Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsOrderActionDescentFieldExtensionStatement.lean

import Mathlib
import Definitions.hex_72.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOrderActionDescentFieldExtension
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsQkPullEquiv
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory


