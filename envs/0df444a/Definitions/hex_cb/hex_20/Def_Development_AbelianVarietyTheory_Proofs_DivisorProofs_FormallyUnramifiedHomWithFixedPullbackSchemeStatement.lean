-- Prove2me | Definitions.hex_cb.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyUnramifiedHomWithFixedPullbackSchemeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyUnramifiedHomWithFixedPullbackSchemeStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:38:49.207802+00:00
-- url     : https://prove2.me/theorems/cb204678-f9e3-4abb-9bb5-a2871d024388
-- title:
--   Formally Unramified Hom With Fixed Pullback Scheme Statement
-- statement:
--   Definitions and structural lemmas for Formally Unramified Hom With Fixed Pullback Scheme Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormallyUnramifiedHomWithFixedPullbackSchemeStatement.lean

import Mathlib
import Definitions.hex_71.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyUnramifiedHomWithFixedPullbackScheme
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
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
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj


