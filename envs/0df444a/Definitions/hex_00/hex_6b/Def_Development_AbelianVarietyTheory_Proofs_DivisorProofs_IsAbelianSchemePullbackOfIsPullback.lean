-- Prove2me | Definitions.hex_00.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemePullbackOfIsPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemePullbackOfIsPullback
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-17T22:49:57.098602+00:00
-- url     : https://prove2.me/theorems/006bb5ed-47b1-5a64-b752-b4d1c3a20c83
-- title:
--   Is Abelian Scheme Pullback Of Is Pullback
-- statement:
--   Definitions and structural lemmas for Is Abelian Scheme Pullback Of Is Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAbelianSchemePullbackOfIsPullback.lean

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_dd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleDivIffIsAmpleLB
import Definitions.hex_84.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaynaudLineBundleRelAmpleOfGenericSemiAbelianStatement
import Definitions.hex_83.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackGeneric
import Definitions.hex_2a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantOfGen
import Definitions.hex_b6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleSymmetricOfSymmetricGenericFibreStatement
import Definitions.hex_00.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLineBundlePullbackGrpPullbackStatement
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_2f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankMumfordBundleCechHomologyOrigin
import Definitions.hex_07.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisationFiniteExtSameMumfordBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
namespace GlobalTheory.Desc
end GlobalTheory.Desc


