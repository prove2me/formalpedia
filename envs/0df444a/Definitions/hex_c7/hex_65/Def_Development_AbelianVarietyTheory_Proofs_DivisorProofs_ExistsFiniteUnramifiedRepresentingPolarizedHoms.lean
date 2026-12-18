-- Prove2me | Definitions.hex_c7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteUnramifiedRepresentingPolarizedHoms
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteUnramifiedRepresentingPolarizedHoms
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T06:23:42.321101+00:00
-- url     : https://prove2.me/theorems/c765b3c6-5044-5db4-ac3c-3de458f9dc42
-- title:
--   Exists Finite Unramified Representing Polarized Homs
-- statement:
--   Definitions and structural lemmas for Exists Finite Unramified Representing Polarized Homs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteUnramifiedRepresentingPolarizedHoms.lean

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_40.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTypeRepresentingPolarizedHomsLocNoetStatement
import Definitions.hex_d1.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperOfFiniteType
import Definitions.hex_cb.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyUnramifiedHomWithFixedPullbackSchemeStatement
import Definitions.hex_32.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteOfIsProperOfFormallyUnramified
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
namespace GlobalTheory.EndLoc.HomFixFinite
end GlobalTheory.EndLoc.HomFixFinite


