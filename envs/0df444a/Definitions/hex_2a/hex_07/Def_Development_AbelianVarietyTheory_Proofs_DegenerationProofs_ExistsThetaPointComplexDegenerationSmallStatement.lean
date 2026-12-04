-- Prove2me | Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaPointComplexDegenerationSmallStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaPointComplexDegenerationSmallStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:04:35.169535+00:00
-- url     : https://prove2.me/theorems/2a0753a5-ab4d-5793-83a7-ec409e6cf1aa
-- title:
--   Exists Theta Point Complex Degeneration Small Statement
-- statement:
--   Definitions and structural lemmas for Exists Theta Point Complex Degeneration Small Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsThetaPointComplexDegenerationSmallStatement.lean

import Mathlib
import Definitions.hex_3a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaPointComplexDegenerationSmall
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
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


