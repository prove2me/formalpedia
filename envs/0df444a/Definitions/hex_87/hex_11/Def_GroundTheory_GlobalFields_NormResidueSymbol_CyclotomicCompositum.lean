-- Prove2me | Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
-- name    : GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T08:27:37.601199+00:00
-- url     : https://prove2.me/theorems/8711c3b0-ff84-52b0-a674-cac5c39c7c63
-- title:
--   Cyclotomic Compositum
-- statement:
--   Definitions and structural lemmas for Cyclotomic Compositum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicCompositum.lean

import Mathlib
import Definitions.hex_2c.hex_a2.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicBase
import Definitions.hex_f0.hex_0b.Def_GroundTheory_GlobalFields_IdeleClassGroup_InvariantsGalois
import Theorems.hex_a7.hex_ef.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_isGalois
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans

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
open NumberField IntermediateField IdeleGroup
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace CyclotomicSymbol
open FiniteSubfield
def compositum (K F : FiniteSubfield) : FiniteSubfield :=
  ⟨K.1 ⊔ F.1, inferInstance⟩
variable (K F : FiniteSubfield)
instance fact_le_compositum_left : Fact (K ≤ compositum K F) :=
  ⟨show K.1 ≤ K.1 ⊔ F.1 from le_sup_left⟩
instance fact_le_compositum_right : Fact (F ≤ compositum K F) :=
  ⟨show F.1 ≤ K.1 ⊔ F.1 from le_sup_right⟩
theorem fixingSubgroup_compositum :
    (compositum K F).1.fixingSubgroup = K.1.fixingSubgroup ⊓ F.1.fixingSubgroup :=
  fixingSubgroup_sup
variable [IsGalois ℚ F.1]
theorem fixingSubgroup_normal : F.1.fixingSubgroup.Normal := by
  have : IsGalois ℚ ℚ̄ := IsAlgClosure.isGalois ℚ ℚ̄
  have h : @IsGalois ℚ _ F.1 _ (IntermediateField.algebra' F.1) := by
    convert (inferInstance : IsGalois ℚ F.1)
    exact Subsingleton.elim _ _
  rw [InfiniteGalois.normal_iff_isGalois]
  exact h
instance normal_subgroupOf_compositum :
    ((compositum K F).1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal := by
  rw [fixingSubgroup_compositum, Subgroup.inf_subgroupOf_left]
  have := fixingSubgroup_normal F
  exact Subgroup.Normal.subgroupOf this _
instance isGalois_compositum : IsGalois K.1 (compositum K F).1 :=
  isGalois_of_normal
theorem mem_fixingSubgroup_iff_restrictNormal_eq_one (g : ℚ̄ ≃ₐ[ℚ] ℚ̄) :
    g ∈ F.1.fixingSubgroup ↔ g.restrictNormal F.1 = 1 := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hg
    ext y
    exact (AlgEquiv.restrictNormal_commutes g F.1 y).trans (hg y y.2)
  · intro hg y hy
    have h1 := AlgEquiv.restrictNormal_commutes g F.1 ⟨y, hy⟩
    rw [hg] at h1
    exact h1.symm
variable [IsMulCommutative (F.1 ≃ₐ[ℚ] F.1)] in

theorem commutator_mem_fixingSubgroup (a b : ℚ̄ ≃ₐ[ℚ] ℚ̄) :
    (a * b)⁻¹ * (b * a) ∈ F.1.fixingSubgroup := by
  rw [mem_fixingSubgroup_iff_restrictNormal_eq_one]
  change AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := ℚ̄) F.1 ((a * b)⁻¹ * (b * a)) = 1
  rw [map_mul, map_inv, map_mul, map_mul,
    mul_comm' (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := ℚ̄) F.1 b), inv_mul_cancel]
variable [IsMulCommutative (F.1 ≃ₐ[ℚ] F.1)]
instance isMulCommutative_compositum :
    IsMulCommutative ((compositum K F).1 ≃ₐ[K.1] (compositum K F).1) := by
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  obtain ⟨g, rfl⟩ := restrictHom_surjective (F := K) (E := compositum K F) a
  obtain ⟨h, rfl⟩ := restrictHom_surjective (F := K) (E := compositum K F) b
  rw [← map_mul, ← map_mul, MonoidHom.eq_iff, ker_restrictHom, Subgroup.mem_subgroupOf,
    fixingSubgroup_compositum]
  exact ⟨Subtype.property _, commutator_mem_fixingSubgroup F _ _⟩
end CyclotomicSymbol
end
end GroundTheory.Global


