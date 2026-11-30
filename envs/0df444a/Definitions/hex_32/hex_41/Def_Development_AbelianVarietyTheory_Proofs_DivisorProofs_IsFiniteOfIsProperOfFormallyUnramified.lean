-- Prove2me | Definitions.hex_32.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteOfIsProperOfFormallyUnramified
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteOfIsProperOfFormallyUnramified
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:12:44.802871+00:00
-- url     : https://prove2.me/theorems/3241f279-8c3f-43e7-aadb-03fcb00ee3ab
-- title:
--   Is Finite Of Is Proper Of Formally Unramified
-- statement:
--   Definitions and structural lemmas for Is Finite Of Is Proper Of Formally Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFiniteOfIsProperOfFormallyUnramified.lean

import Mathlib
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
namespace GlobalTheory.PropFin
end GlobalTheory.PropFin


