-- Prove2me | Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
-- name    : GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:45:15.026354+00:00
-- url     : https://prove2.me/theorems/3b9e4d17-f523-50ae-b682-410ea9eda492
-- title:
--   Ray Class Field
-- statement:
--   Definitions and structural lemmas for Ray Class Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/RayClassField.lean

import Mathlib
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_17.hex_77.Def_GroundTheory_GlobalFields_ClassFieldConsequences_IdealRayClass
import Definitions.hex_a4.hex_3d.Def_GroundTheory_GlobalFields_ClassFieldConsequences_OpenSubgroup
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_9b.hex_88.Def_GroundTheory_GlobalFields_GlobalArtinMap_ArtinMap
import Theorems.hex_96.hex_31.Thm_GroundTheory_Global_Modulus_finiteIndex_map_congruenceSubgroup
import Theorems.hex_bd.hex_3a.Thm_GroundTheory_Global_Modulus_isOpen_map_congruenceSubgroup
import Theorems.hex_b2.hex_ba.Thm_GroundTheory_Global_normGroupOrderIso_apply
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_e9.hex_9b.Thm_GroundTheory_LocalField_normGroupOrderIso_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal WithZero
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped Pointwise
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K]
namespace Modulus
variable (𝔪 : Modulus K)
def normSubgroup : OpenFiniteIndexSubgroup K :=
  ⟨𝔪.congruenceSubgroup.map (IdeleClassGroup.mk K), 𝔪.isOpen_map_congruenceSubgroup,
    𝔪.finiteIndex_map_congruenceSubgroup⟩
theorem primeIdealUnit_mem_coprimeIdeals {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ 𝔪.ideal) :
    primeIdealUnit v ∈ 𝔪.coprimeIdeals := fun w hw ↦ by
  rw [count_primeIdealUnit, if_neg]
  rintro rfl
  exact hv hw
def primeClass {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ 𝔪.ideal) : 𝔪.IdealRayClassGroup :=
  QuotientGroup.mk ⟨primeIdealUnit v, 𝔪.primeIdealUnit_mem_coprimeIdeals hv⟩
variable (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
def rayClassFieldSubfield : FiniteAbelianSubfield K Ω :=
  (normGroupOrderIso K Ω).symm (OrderDual.toDual 𝔪.normSubgroup)
def rayClassField : IntermediateField K Ω :=
  (𝔪.rayClassFieldSubfield Ω).1
instance finiteDimensional_rayClassField : FiniteDimensional K (𝔪.rayClassField Ω) :=
  (𝔪.rayClassFieldSubfield Ω).2.1
instance isAbelianGalois_rayClassField : IsAbelianGalois K (𝔪.rayClassField Ω) :=
  (𝔪.rayClassFieldSubfield Ω).2.2
theorem range_ideleClassNorm_rayClassField :
    (ideleClassNorm K (𝔪.rayClassField Ω)).range = 𝔪.congruenceSubgroup.map (IdeleClassGroup.mk K) := by
  have h : normGroup (𝔪.rayClassFieldSubfield Ω) = 𝔪.normSubgroup := by
    rw [← normGroupOrderIso_apply, rayClassFieldSubfield, OrderIso.apply_symm_apply]
    rfl
  exact congrArg Subtype.val h
def rayClassGroupGalEquiv : 𝔪.RayClassGroup ≃* (𝔪.rayClassField Ω ≃ₐ[K] 𝔪.rayClassField Ω) :=
  𝔪.quotientMapCongruenceEquiv.symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (𝔪.range_ideleClassNorm_rayClassField Ω).symm).trans
      (reciprocityMapEquiv K (𝔪.rayClassField Ω)))
def rayClassArtinEquiv : 𝔪.IdealRayClassGroup ≃* (𝔪.rayClassField Ω ≃ₐ[K] 𝔪.rayClassField Ω) :=
  𝔪.rayClassGroupEquiv.symm.trans (𝔪.rayClassGroupGalEquiv Ω)
end Modulus
end
end GroundTheory.Global


