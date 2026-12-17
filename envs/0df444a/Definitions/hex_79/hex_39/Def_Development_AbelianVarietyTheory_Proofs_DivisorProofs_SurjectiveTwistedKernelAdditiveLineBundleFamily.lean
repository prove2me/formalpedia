-- Prove2me | Definitions.hex_79.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveTwistedKernelAdditiveLineBundleFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveTwistedKernelAdditiveLineBundleFamily
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:40:32.01054+00:00
-- url     : https://prove2.me/theorems/79398153-ba08-567d-b155-2c90571b450f
-- title:
--   Surjective Twisted Kernel Additive Line Bundle Family
-- statement:
--   Definitions and structural lemmas for Surjective Twisted Kernel Additive Line Bundle Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveTwistedKernelAdditiveLineBundleFamily.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_a1.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRepOfPublished
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_8f.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveLineBundleEqMumfordLambdaOfAmpleAlgCloseStatement
import Definitions.hex_16.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepresentativeGrpPullbackIff
import Definitions.hex_56.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSquareUnique
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjBySmoothIsProperGeometricallyIntegral
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TwistKerSurj
end GlobalTheory.TwistKerSurj


