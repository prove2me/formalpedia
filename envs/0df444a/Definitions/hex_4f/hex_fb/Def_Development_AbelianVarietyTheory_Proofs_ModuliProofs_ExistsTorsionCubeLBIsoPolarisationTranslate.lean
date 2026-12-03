-- Prove2me | Definitions.hex_4f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionCubeLBIsoPolarisationTranslate
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionCubeLBIsoPolarisationTranslate
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T07:56:11.846282+00:00
-- url     : https://prove2.me/theorems/4ffb9ea7-0058-53c8-9b61-82e6016f50bd
-- title:
--   Exists Torsion Cube LBIso Polarisation Translate
-- statement:
--   Definitions and structural lemmas for Exists Torsion Cube LBIso Polarisation Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsTorsionCubeLBIsoPolarisationTranslate.lean

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Definitions.hex_8e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LamIsoOfPairings
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
namespace GlobalTheory.TorsionTranslation
open Out CommutatorPairing PrimCocycle CechPic
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A]
end GlobalTheory.TorsionTranslation
namespace GlobalTheory
open TorsionTranslation PairingDetermines IsoDescent PrimCocycle
end GlobalTheory


