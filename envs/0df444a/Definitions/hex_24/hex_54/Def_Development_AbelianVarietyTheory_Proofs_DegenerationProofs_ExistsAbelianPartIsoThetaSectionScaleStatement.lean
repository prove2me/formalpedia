-- Prove2me | Definitions.hex_24.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAbelianPartIsoThetaSectionScaleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAbelianPartIsoThetaSectionScaleStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T07:55:30.904271+00:00
-- url     : https://prove2.me/theorems/24540ce8-38c0-5406-b9b1-9271d2b5ccf2
-- title:
--   Exists Abelian Part Iso Theta Section Scale Statement
-- statement:
--   Definitions and structural lemmas for Exists Abelian Part Iso Theta Section Scale Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsAbelianPartIsoThetaSectionScaleStatement.lean

import Mathlib
import Definitions.hex_9d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAbelianPartIsoThetaSectionScale
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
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
open GlobalTheory.Ex.AbPartIso


