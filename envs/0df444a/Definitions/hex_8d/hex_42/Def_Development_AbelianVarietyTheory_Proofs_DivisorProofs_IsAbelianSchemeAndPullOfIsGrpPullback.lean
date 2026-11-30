-- Prove2me | Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndPullOfIsGrpPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndPullOfIsGrpPullback
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:13:55.515938+00:00
-- url     : https://prove2.me/theorems/8d424777-f5f3-41b2-b815-5b3ed45159b5
-- title:
--   Is Abelian Scheme And Pull Of Is Grp Pullback
-- statement:
--   Definitions and structural lemmas for Is Abelian Scheme And Pull Of Is Grp Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAbelianSchemeAndPullOfIsGrpPullback.lean

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjBySmoothIsProperGeometricallyIntegral
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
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
open ReciprocityTheory.ChartRestriction.G.Out
namespace GlobalTheory.GrpPullbackPol
end GlobalTheory.GrpPullbackPol


