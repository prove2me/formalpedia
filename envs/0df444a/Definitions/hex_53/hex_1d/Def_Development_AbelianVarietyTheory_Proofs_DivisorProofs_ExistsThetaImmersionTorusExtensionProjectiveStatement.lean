-- Prove2me | Definitions.hex_53.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaImmersionTorusExtensionProjectiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaImmersionTorusExtensionProjectiveStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:11:00.100722+00:00
-- url     : https://prove2.me/theorems/531d0f65-db9b-5222-8718-fe50568bf103
-- title:
--   Exists Theta Immersion Torus Extension Projective Statement
-- statement:
--   Definitions and structural lemmas for Exists Theta Immersion Torus Extension Projective Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaImmersionTorusExtensionProjectiveStatement.lean

import Mathlib
import Definitions.hex_73.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaImmersionTorusExtensionProjective
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


