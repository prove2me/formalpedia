-- Prove2me | Definitions.hex_1c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyFreeOfFiniteProjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyFreeOfFiniteProjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:58:53.316885+00:00
-- url     : https://prove2.me/theorems/1c386fda-571c-5685-96e6-bbddcc9acbe0
-- title:
--   Locally Free Of Finite Projective
-- statement:
--   Definitions and structural lemmas for Locally Free Of Finite Projective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyFreeOfFiniteProjective.lean

import Mathlib
import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQProjOverCompImmersion
import Definitions.hex_c5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemiAbelianImage
import Definitions.hex_91.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyUnramifiedAdjointRingActionScheme
import Definitions.hex_ed.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNoetherianRingCompletedStalkSiegelFibrePower
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_d8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleSpreadSubring
import Definitions.hex_77.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetOfGeom
import Definitions.hex_05.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingConditionLocusIsClopen
import Definitions.hex_66.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdditiveSwapOfTrivAxes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.WeilOpenLocus
open GlobalTheory.CechPic GlobalTheory.DiagPairing GlobalTheory.LevCover
attribute [local instance] Over.cartesianMonoidalCategory
end GlobalTheory.WeilOpenLocus


