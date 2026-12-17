-- Prove2me | Definitions.hex_40.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDualRepresentativeOfRelAmpleNoetherian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDualRepresentativeOfRelAmpleNoetherian
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:19:20.205605+00:00
-- url     : https://prove2.me/theorems/405dbf9c-6481-5c2e-ad96-7a7918a12814
-- title:
--   Has Dual Representative Of Rel Ample Noetherian
-- statement:
--   Definitions and structural lemmas for Has Dual Representative Of Rel Ample Noetherian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDualRepresentativeOfRelAmpleNoetherian.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_97.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientKernelPolarisationDescendedBundleStatement
import Definitions.hex_f0.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPointEqOfQuotientFamilyIsoStatement
import Definitions.hex_28.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatCoverAdditiveFamilyEqLambdaStatement
import Definitions.hex_f0.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameLineBundleFamilyDescendsFlatSurjectiveQuasiCStatement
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
namespace GlobalTheory.DualPol
end GlobalTheory.DualPol


