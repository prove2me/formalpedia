-- Prove2me | Definitions.hex_6b.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedOfIsOpenOfStable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedOfIsOpenOfStable
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:26:20.875647+00:00
-- url     : https://prove2.me/theorems/6bf6cbb9-e463-4348-8361-16c359816115
-- title:
--   Is Closed Of Is Open Of Stable
-- statement:
--   Definitions and structural lemmas for Is Closed Of Is Open Of Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedOfIsOpenOfStable.lean

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqNearFibreOfQuotContracts
import Definitions.hex_2d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomDiffUnitSpecialises
import Definitions.hex_57.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqUnitOfPullbackEq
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
namespace GlobalTheory.EndLoc
end GlobalTheory.EndLoc


