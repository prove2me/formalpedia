-- Prove2me | Definitions.hex_30.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorRigidifiedLocallyTrivialStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorRigidifiedLocallyTrivialStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:23:11.07943+00:00
-- url     : https://prove2.me/theorems/302e14a8-32e4-5aa0-9e11-678391f70691
-- title:
--   Exists Generator Rigidified Locally Trivial Statement
-- statement:
--   Definitions and structural lemmas for Exists Generator Rigidified Locally Trivial Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorRigidifiedLocallyTrivialStatement.lean

import Mathlib
import Definitions.hex_e2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorRigidifiedLocallyTrivial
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


