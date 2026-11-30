-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.denseRange_reciprocityLimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:19:18.538638+00:00
-- url     : https://prove2.me/submissions/b6f49bad-9f3c-4c2f-857b-de0ff9eac4fd

import Mathlib
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Definitions.hex_8f.hex_ff.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityAbelianizationRestrictReciprocityLimi
import Theorems.hex_f1.hex_43.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_abelianizationRestrict_reciprocityLimit
import Theorems.hex_74.hex_8d.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_injective
import Theorems.hex_45.hex_d3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_normal
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk



set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.Abstract
open GroundTheory.LocalField.Abstract.ClassFieldData
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {A : Type*} [CommGroup A] [MulDistribMulAction G A]
  (D : ClassFieldData G A) (hax : ClassFieldAxiom G A) [IsDiscreteModule G A]
variable (K : OpenSubgroup G)
variable {K}
namespace GroundTheory.LocalField.Abstract.ClassFieldData
theorem _root_.solution : DenseRange (D.reciprocityLimit hax K) := by
  rw [DenseRange, dense_iff_inter_open]
  rintro U hU ⟨σ, hσ⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective σ
  set C := (commutator (K : Subgroup G)).topologicalClosure
  set V : Set (K : Subgroup G) := (fun y => ((g * y : (K : Subgroup G)) :
    TopologicalAbelianization (K : Subgroup G))) ⁻¹' U with hV
  have hVo : IsOpen V :=
    hU.preimage (QuotientGroup.continuous_mk.comp (continuous_const.mul continuous_id))
  have hV1 : (1 : (K : Subgroup G)) ∈ V := by
    simp only [hV, Set.mem_preimage, mul_one]
    exact hσ
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hVo hV1

  let M : OpenSubgroup G :=
    { toSubgroup := ((N : Subgroup (K : Subgroup G)) ⊔ C).map (K : Subgroup G).subtype
      isOpen' := by
        have ho : IsOpen (((N : Subgroup (K : Subgroup G)) ⊔ C : Subgroup (K : Subgroup G)) :
            Set (K : Subgroup G)) :=
          Subgroup.isOpen_mono (H₁ := (N : Subgroup (K : Subgroup G)))
            (H₂ := (N : Subgroup (K : Subgroup G)) ⊔ C) le_sup_left N.isOpen'
        have h := K.isOpen.isOpenMap_subtype_val _ ho
        rw [← Subgroup.coe_subtype, ← Subgroup.coe_map] at h
        exact h }
  have hMmem : ∀ x : (K : Subgroup G), (x : G) ∈ (M : Subgroup G) ↔ x ∈ (N : Subgroup (K : Subgroup G)) ⊔ C :=
    fun x => Subgroup.mem_map_iff_mem Subtype.val_injective
  have hM : IsAbelianExtension K M :=
    ⟨fun _ ⟨y, _, hy⟩ => hy ▸ y.2, fun y hy =>
      (hMmem y).2 (Subgroup.mem_sup_right (Subgroup.le_topologicalClosure _ hy))⟩
  have := hM.normal
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective
    (D.reciprocity hM.le hax (g : (K : Subgroup G) ⧸ (M : Subgroup G).subgroupOf K))
  refine ⟨D.reciprocityLimit hax K a, ?_, a, rfl⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (D.reciprocityLimit hax K a)
  have e := D.reciprocity_abelianizationRestrict_reciprocityLimit hax hM a
  rw [← hh, abelianizationRestrict_mk, ha, (D.reciprocity_injective hax hM).eq_iff, eq_comm,
    QuotientGroup.eq] at e

  have e' : g⁻¹ * h ∈ (N : Subgroup (K : Subgroup G)) ⊔ C := (hMmem _).1 e
  obtain ⟨n, hn, c, hc, hnc⟩ := Subgroup.mem_sup_of_normal_left.1 e'
  have hnV : n ∈ V := hN hn
  rw [← hh]
  have hgh : h = g * n * c := by
    rw [mul_assoc, hnc, mul_inv_cancel_left]
  have hmk : ((h : (K : Subgroup G)) : TopologicalAbelianization (K : Subgroup G)) =
      ((g * n : (K : Subgroup G)) : TopologicalAbelianization (K : Subgroup G)) := by
    have hc' : (g * n * c)⁻¹ * (g * n) = c⁻¹ := by group
    rw [QuotientGroup.eq, hgh, hc']
    exact C.inv_mem hc
  rw [hmk]
  exact hnV
end GroundTheory.LocalField.Abstract.ClassFieldData
