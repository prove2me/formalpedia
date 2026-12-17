-- Prove2me | Definitions.hex_89.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedKernelFiniteFlatSurjectiveOverBase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedKernelFiniteFlatSurjectiveOverBase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:29:17.11716+00:00
-- url     : https://prove2.me/theorems/89ca1aee-a16c-55b2-9e8b-a2f7819dfc51
-- title:
--   Twisted Kernel Finite Flat Surjective Over Base
-- statement:
--   Definitions and structural lemmas for Twisted Kernel Finite Flat Surjective Over Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedKernelFiniteFlatSurjectiveOverBase.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_a1.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRepOfPublished
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_99.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubschemeAdditiveFamiliesAgree
import Definitions.hex_32.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TheoremOfCubeAbelianSchemeOverArbitraryBase
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamPoincareDualityOfCubeDual
import Definitions.hex_f1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteTwistedKernelCubeLambdaStatement
import Definitions.hex_fe.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFiniteTwistedKernelOverAffineParameterStatement
import Definitions.hex_14.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveTwistedKernelAdditiveLineBundleFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TwistKernel
end GlobalTheory.TwistKernel


