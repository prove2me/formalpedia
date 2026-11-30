-- Prove2me | Definitions.hex_d9.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFixedPullbackRepOfAffineTestsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFixedPullbackRepOfAffineTestsStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:50:31.902991+00:00
-- url     : https://prove2.me/theorems/d9698fd2-0ca7-511a-9e49-7480a48e4f61
-- title:
--   Hom Fixed Pullback Rep Of Affine Tests Statement
-- statement:
--   Definitions and structural lemmas for Hom Fixed Pullback Rep Of Affine Tests Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomFixedPullbackRepOfAffineTestsStatement.lean

import Mathlib
import Definitions.hex_66.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFixedPullbackRepOfAffineTests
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
open ReciprocityTheory.ChartRestriction.G.Out


