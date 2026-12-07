-- Prove2me | Definitions.hex_61.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1VanishingAffineBaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1VanishingAffineBaseStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T19:25:00.753618+00:00
-- url     : https://prove2.me/theorems/61023c84-69c7-5dd0-95c7-891d792d740a
-- title:
--   H1 Vanishing Affine Base Statement
-- statement:
--   Definitions and structural lemmas for H1 Vanishing Affine Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/H1VanishingAffineBaseStatement.lean

import Mathlib
import Definitions.hex_b0.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1VanishingAffineBase
import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_16.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CharChPartZero_10787869fc9fde81
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory


