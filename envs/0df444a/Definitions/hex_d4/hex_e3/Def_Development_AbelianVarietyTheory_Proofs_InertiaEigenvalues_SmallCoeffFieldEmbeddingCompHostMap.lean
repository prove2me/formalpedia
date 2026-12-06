-- Prove2me | Definitions.hex_d4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmallCoeffFieldEmbeddingCompHostMap
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmallCoeffFieldEmbeddingCompHostMap
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T19:58:18.530976+00:00
-- url     : https://prove2.me/theorems/d4e3ba82-f886-5ba4-9b42-7ca117cbee46
-- title:
--   Small Coeff Field Embedding Comp Host Map
-- statement:
--   Definitions and structural lemmas for Small Coeff Field Embedding Comp Host Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmallCoeffFieldEmbeddingCompHostMap.lean

import Mathlib
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodSetupCountEqZeroOffBadPlaces
import Definitions.hex_3c.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RationalRayLevels
import Definitions.hex_cc.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RangeLeRangeOfIsUnramifiedAt
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_f7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsApplyEqOfNormal
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_a0.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RayClassFieldInfModulusEqSupStatement
import Definitions.hex_c3.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedAtOfIsUnramifiedInGaloisExtensionStatement
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveRootInRayClassFieldNatModulusStatement
import Definitions.hex_d8.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGaloisRatComplexImageRayClassFieldStatement
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HostImagQuadraticIsGaloisUnitsPmOneStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_ea.hex_a7.Thm_Formalism_L2_Host_HostTied_embE
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_bf.hex_1d.Thm_GlobalTheory_Mem_Base_hostField_le_fixedField
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.SeriesTie GlobalTheory.FieldSize
open Formalism.L2.Host (embLL0)
namespace GlobalTheory.RayInFrac
abbrev phiK (D : D7) : ↥D.host.K →+* ℂ := D.host.φ₀.comp (algebraMap D.host.K D.host.E)
def eLL0 (D : D7) : D.host.E →+* ↥D.LL0 := D.embE.codRestrict D.LL0 fun x => D.hostField_le_fixedField x
end GlobalTheory.RayInFrac


