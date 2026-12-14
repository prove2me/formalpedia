-- Prove2me | Definitions.hex_ae.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedTrivialLocusRigidifiedBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedTrivialLocusRigidifiedBundle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:02:01.668488+00:00
-- url     : https://prove2.me/theorems/aeb281ed-5ca6-58a5-945d-7d08b5623765
-- title:
--   Is Closed Trivial Locus Rigidified Bundle
-- statement:
--   Definitions and structural lemmas for Is Closed Trivial Locus Rigidified Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedTrivialLocusRigidifiedBundle.lean

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_e6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenPullComp
import Definitions.hex_ba.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeGlueLocalConditionStatement
import Definitions.hex_1a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleTrivialOnPullbackSquaresOfLocalStatement
import Definitions.hex_6d.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubschemeRigidifiedBundleTrivialLocuStatement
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
open GlobalTheory.EndLoc GlobalTheory.TrivLocus
open scoped CategoryTheory.Obj
namespace GlobalTheory.TrivLocus
end GlobalTheory.TrivLocus


