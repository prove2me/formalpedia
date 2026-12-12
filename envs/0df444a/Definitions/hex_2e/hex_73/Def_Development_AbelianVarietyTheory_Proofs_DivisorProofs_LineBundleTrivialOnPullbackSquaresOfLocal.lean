-- Prove2me | Definitions.hex_2e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleTrivialOnPullbackSquaresOfLocal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleTrivialOnPullbackSquaresOfLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:22:10.731244+00:00
-- url     : https://prove2.me/theorems/2e738441-ae47-593e-a02f-cb2b64249e2f
-- title:
--   Line Bundle Trivial On Pullback Squares Of Local
-- statement:
--   Definitions and structural lemmas for Line Bundle Trivial On Pullback Squares Of Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleTrivialOnPullbackSquaresOfLocal.lean

import Mathlib
import Definitions.hex_e6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenPullComp
import Definitions.hex_30.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorRigidifiedLocallyTrivialStatement
import Definitions.hex_bc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGrpObjIsGrpPullbackOfIsPullback
import Definitions.hex_ae.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullGeneratorFactorPairingGenericMumfordBundle
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_7f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVHom
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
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


