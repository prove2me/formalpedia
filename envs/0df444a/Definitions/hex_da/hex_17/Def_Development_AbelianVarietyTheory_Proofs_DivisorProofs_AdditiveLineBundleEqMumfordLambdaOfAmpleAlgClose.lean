-- Prove2me | Definitions.hex_da.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveLineBundleEqMumfordLambdaOfAmpleAlgClose
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveLineBundleEqMumfordLambdaOfAmpleAlgClose
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T08:36:58.154392+00:00
-- url     : https://prove2.me/theorems/da1751b9-84a2-5989-acc1-81671790645e
-- title:
--   Additive Line Bundle Eq Mumford Lambda Of Ample Alg Close
-- statement:
--   Definitions and structural lemmas for Additive Line Bundle Eq Mumford Lambda Of Ample Alg Close, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveLineBundleEqMumfordLambdaOfAmpleAlgClose.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_f6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPointPrimitiveBundleEqTranslatePpav
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FlatKernelPolarisationCosetsOverDVR
import Definitions.hex_27.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGenThetaOfIsProjBy
import Definitions.hex_bf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_VeryAmpleByOfRelAmple
import Definitions.hex_7a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KernelFiniteFlatHolds
import Definitions.hex_78.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleProductAcyclicOverAffineFiniteClosedStatement
import Definitions.hex_e7.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOfLineBundleRationalPointsFiniteClosedStatement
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
noncomputable section
namespace GlobalTheory.AddLineField
end GlobalTheory.AddLineField


