-- Prove2me | Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionActionInValuesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionActionInValuesStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:00:32.521441+00:00
-- url     : https://prove2.me/theorems/919c96f0-ea9c-54c5-a0ff-697b93b6dd32
-- title:
--   Torus Extension Action In Values Statement
-- statement:
--   Definitions and structural lemmas for Torus Extension Action In Values Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorusExtensionActionInValuesStatement.lean

import Mathlib
import Definitions.hex_e6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionActionInValues
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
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
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel


