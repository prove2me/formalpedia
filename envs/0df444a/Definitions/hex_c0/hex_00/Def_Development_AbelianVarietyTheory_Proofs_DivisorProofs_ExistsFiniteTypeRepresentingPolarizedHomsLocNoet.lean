-- Prove2me | Definitions.hex_c0.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTypeRepresentingPolarizedHomsLocNoet
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTypeRepresentingPolarizedHomsLocNoet
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:49:20.699231+00:00
-- url     : https://prove2.me/theorems/c000ec3e-1ffc-5403-b3a0-29514925db2e
-- title:
--   Exists Finite Type Representing Polarized Homs Loc Noet
-- statement:
--   Definitions and structural lemmas for Exists Finite Type Representing Polarized Homs Loc Noet, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteTypeRepresentingPolarizedHomsLocNoet.lean

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_32.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTypeSchemeRepresentingPolarizedHomsStatement
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianSchemeRestrictOpenImmersionStatement
import Definitions.hex_d4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedBundlePullbackIsoOfLocalIsoAbelianHomStatement
import Definitions.hex_23.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFixedPullbackRepresentableGlueStatement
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
namespace GlobalTheory.HomFixGlue
end GlobalTheory.HomFixGlue


