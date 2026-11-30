-- Prove2me | Definitions.hex_90.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisedModelValuedExtensionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisedModelValuedExtensionStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:54:49.095229+00:00
-- url     : https://prove2.me/theorems/908a0d5a-0d23-5144-abfa-3ef6602ef8d1
-- title:
--   Exists Uniformised Model Valued Extension Statement
-- statement:
--   Definitions and structural lemmas for Exists Uniformised Model Valued Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsUniformisedModelValuedExtensionStatement.lean

import Mathlib
import Definitions.hex_01.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisedModelValuedExtension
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


