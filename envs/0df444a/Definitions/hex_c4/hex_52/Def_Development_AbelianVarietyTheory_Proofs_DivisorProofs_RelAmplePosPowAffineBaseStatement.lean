-- Prove2me | Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmplePosPowAffineBaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmplePosPowAffineBaseStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T19:24:31.80861+00:00
-- url     : https://prove2.me/theorems/c4520a7d-a483-5cd3-85d3-9687c099af2c
-- title:
--   Rel Ample Pos Pow Affine Base Statement
-- statement:
--   Definitions and structural lemmas for Rel Ample Pos Pow Affine Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelAmplePosPowAffineBaseStatement.lean

import Mathlib
import Definitions.hex_00.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmplePosPowAffineBase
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


