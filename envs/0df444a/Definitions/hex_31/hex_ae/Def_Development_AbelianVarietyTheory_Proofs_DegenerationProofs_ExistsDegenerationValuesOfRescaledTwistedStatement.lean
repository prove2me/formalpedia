-- Prove2me | Definitions.hex_31.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesOfRescaledTwistedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesOfRescaledTwistedStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:33:14.80235+00:00
-- url     : https://prove2.me/theorems/31ae6590-e72f-5d39-bee5-ad6d0f09b813
-- title:
--   Exists Degeneration Values Of Rescaled Twisted Statement
-- statement:
--   Definitions and structural lemmas for Exists Degeneration Values Of Rescaled Twisted Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsDegenerationValuesOfRescaledTwistedStatement.lean

import Mathlib
import Definitions.hex_34.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesOfRescaledTwisted
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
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
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData


