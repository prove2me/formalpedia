-- Prove2me | Definitions.hex_8f.hex_ff.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityAbelianizationRestrictReciprocityLimi
-- name    : GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityAbelianizationRestrictReciprocityLimi
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:00:51.524727+00:00
-- url     : https://prove2.me/theorems/8fff0d60-1de1-5f7d-8195-87145d4e2487
-- title:
--   Reciprocity Abelianization Restrict Reciprocity Limi
-- statement:
--   Definitions and structural lemmas for Reciprocity Abelianization Restrict Reciprocity Limi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/ReciprocityAbelianizationRestrictReciprocityLimi.lean

import Mathlib
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Theorems.hex_69.hex_68.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_exists_reciprocity_mk_eq
import Theorems.hex_61.hex_66.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_bijective_of_isMulCommutative
import Theorems.hex_74.hex_8d.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_injective
import Theorems.hex_dc.hex_47.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_mk_of_le
import Theorems.hex_7a.hex_b3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_commutator_le
import Theorems.hex_35.hex_89.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_inf
import Theorems.hex_c7.hex_ec.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_isMulCommutative
import Theorems.hex_45.hex_d3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_normal
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_97.hex_b5.Thm_GroundTheory_LocalField_Abstract_isAbelianExtension_self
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
namespace GroundTheory.LocalField.Abstract
section Abelianization
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
instance compactSpace_openSubgroup [CompactSpace G] (K : OpenSubgroup G) :
    CompactSpace (K : Subgroup G) :=
  isCompact_iff_compactSpace.mp K.isClosed.isCompact
variable {K L : OpenSubgroup G}
omit [IsTopologicalGroup G] in

theorem isOpen_subgroupOf (K L : OpenSubgroup G) :
    IsOpen (((L : Subgroup G).subgroupOf K : Subgroup (K : Subgroup G)) : Set (K : Subgroup G)) :=
  L.isOpen.preimage continuous_subtype_val
theorem IsAbelianExtension.topologicalClosure_commutator_le (hL : IsAbelianExtension K L) :
    (commutator (K : Subgroup G)).topologicalClosure ≤ (L : Subgroup G).subgroupOf K :=
  Subgroup.topologicalClosure_minimal _ hL.commutator_le
    (Subgroup.isClosed_of_isOpen _ (isOpen_subgroupOf K L))
noncomputable def abelianizationRestrict (hL : IsAbelianExtension K L)
    [((L : Subgroup G).subgroupOf K).Normal] :
    TopologicalAbelianization (K : Subgroup G) →* (K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K :=
  QuotientGroup.map _ _ (MonoidHom.id _) hL.topologicalClosure_commutator_le
@[simp]
theorem abelianizationRestrict_mk (hL : IsAbelianExtension K L)
    [((L : Subgroup G).subgroupOf K).Normal] (g : (K : Subgroup G)) :
    abelianizationRestrict hL (g : TopologicalAbelianization (K : Subgroup G)) =
      (g : (K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) :=
  rfl
variable [CompactSpace G] [TotallyDisconnectedSpace G]
theorem mem_topologicalClosure_commutator_iff (x : (K : Subgroup G)) :
    x ∈ (commutator (K : Subgroup G)).topologicalClosure ↔
      ∀ L : OpenSubgroup G, IsAbelianExtension K L → (x : G) ∈ (L : Subgroup G) := by
  refine ⟨fun hx L hL => hL.topologicalClosure_commutator_le hx, fun h => ?_⟩
  have key := ProfiniteGrp.closedSubgroup_eq_sInf_open (G := (K : Subgroup G))
    ⟨(commutator (K : Subgroup G)).topologicalClosure, Subgroup.isClosed_topologicalClosure _⟩
  have hx : x ∈ sInf {N : Subgroup (K : Subgroup G) | IsOpen (N : Set (K : Subgroup G)) ∧
      (commutator (K : Subgroup G)).topologicalClosure ≤ N} := by
    rw [Subgroup.mem_sInf]
    rintro N ⟨hNo, hCN⟩
    let M : OpenSubgroup G :=
      { toSubgroup := N.map (K : Subgroup G).subtype
        isOpen' := by
          have h := K.isOpen.isOpenMap_subtype_val _ hNo
          rw [← Subgroup.coe_subtype, ← Subgroup.coe_map] at h
          exact h }
    have hM : IsAbelianExtension K M :=
      ⟨fun _ ⟨y, _, hy⟩ => hy ▸ y.2, fun y hy =>
        ⟨y, hCN (Subgroup.le_topologicalClosure _ hy), rfl⟩⟩
    exact (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (h M hM)
  rw [← key] at hx
  exact hx
end Abelianization
namespace ClassFieldData
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {A : Type*} [CommGroup A] [MulDistribMulAction G A]
  (D : ClassFieldData G A) (hax : ClassFieldAxiom G A) [IsDiscreteModule G A]
section Equiv
variable {K L : OpenSubgroup G}
noncomputable def reciprocityAbelianEquiv (hL : IsAbelianExtension K L)
    [((L : Subgroup G).subgroupOf K).Normal] :
    (K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K ≃* tateZero A (K : Subgroup G) (L : Subgroup G) :=
  haveI := hL.isMulCommutative
  MulEquiv.ofBijective _ (reciprocity_bijective_of_isMulCommutative (D := D) hL.le hax)
end Equiv
section Limit
variable (K : OpenSubgroup G)
theorem exists_forall_reciprocity_mk_eq (a : fixedModule A (K : Subgroup G)) :
    ∃ g : (K : Subgroup G), ∀ (L : OpenSubgroup G) (hL : IsAbelianExtension K L)
      [((L : Subgroup G).subgroupOf K).Normal],
      D.reciprocity hL.le hax (g : (K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) =
        (a : tateZero A (K : Subgroup G) (L : Subgroup G)) := by
  let ι := {L : OpenSubgroup G // IsAbelianExtension K L}
  have : Nonempty ι := ⟨⟨K, isAbelianExtension_self K⟩⟩
  let t : ι → Set (K : Subgroup G) := fun L =>
    haveI := L.2.normal
    {g | D.reciprocity L.2.le hax (g : (K : Subgroup G) ⧸ (L.1 : Subgroup G).subgroupOf K) =
      (a : tateZero A (K : Subgroup G) (L.1 : Subgroup G))}
  have htn : ∀ L, (t L).Nonempty := fun L => by
    have := L.2.normal
    obtain ⟨x, hx⟩ := D.exists_reciprocity_mk_eq hax L.2.le a
    exact ⟨x, hx⟩
  have htcl : ∀ L, IsClosed (t L) := fun L => by
    have := L.2.normal
    obtain ⟨x, hx⟩ := htn L
    have ht : t L = (fun g => x⁻¹ * g) ⁻¹'
        (((L.1 : Subgroup G).subgroupOf K : Subgroup (K : Subgroup G)) : Set (K : Subgroup G)) := by
      ext g
      change D.reciprocity L.2.le hax _ = _ ↔ _
      rw [← show D.reciprocity L.2.le hax _ = _ from hx, (D.reciprocity_injective hax L.2).eq_iff,
        eq_comm, QuotientGroup.eq]
      rfl
    rw [ht]
    exact (Subgroup.isClosed_of_isOpen _ (isOpen_subgroupOf K L.1)).preimage
      (continuous_const.mul continuous_id)
  have htd : Directed (· ⊇ ·) t := by
    intro L L'
    refine ⟨⟨L.1 ⊓ L'.1, L.2.inf L'.2⟩, fun g hg => ?_, fun g hg => ?_⟩
    · have := L.2.normal
      have := (L.2.inf L'.2).normal
      exact D.reciprocity_mk_of_le hax (L.2.inf L'.2).le L.2.le inf_le_left g a hg
    · have := L'.2.normal
      have := (L.2.inf L'.2).normal
      exact D.reciprocity_mk_of_le hax (L.2.inf L'.2).le L'.2.le inf_le_right g a hg
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd htn
    (fun L => (htcl L).isCompact) htcl
  refine ⟨g, fun L hL _ => ?_⟩
  exact Set.mem_iInter.1 hg ⟨L, hL⟩
theorem mk_eq_mk_of_forall_reciprocity_mk_eq {a : fixedModule A (K : Subgroup G)}
    {g g' : (K : Subgroup G)}
    (hg : ∀ (L : OpenSubgroup G) (hL : IsAbelianExtension K L) [((L : Subgroup G).subgroupOf K).Normal],
      D.reciprocity hL.le hax (g : (K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) =
        (a : tateZero A (K : Subgroup G) (L : Subgroup G)))
    (hg' : ∀ (L : OpenSubgroup G) (hL : IsAbelianExtension K L) [((L : Subgroup G).subgroupOf K).Normal],
      D.reciprocity hL.le hax (g' : (K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) =
        (a : tateZero A (K : Subgroup G) (L : Subgroup G))) :
    (g : TopologicalAbelianization (K : Subgroup G)) = g' := by
  rw [QuotientGroup.eq, mem_topologicalClosure_commutator_iff]
  intro L hL
  have := hL.normal
  have h := (hg L hL).trans (hg' L hL).symm
  rw [(D.reciprocity_injective hax hL).eq_iff, QuotientGroup.eq] at h
  exact h
noncomputable def reciprocityLimit :
    fixedModule A (K : Subgroup G) →* TopologicalAbelianization (K : Subgroup G) where
  toFun a := ((D.exists_forall_reciprocity_mk_eq hax K a).choose :
    TopologicalAbelianization (K : Subgroup G))
  map_one' := by
    rw [← QuotientGroup.mk_one]
    refine D.mk_eq_mk_of_forall_reciprocity_mk_eq hax K
      (D.exists_forall_reciprocity_mk_eq hax K 1).choose_spec ?_
    intro L hL _
    rw [QuotientGroup.mk_one, map_one, QuotientGroup.mk_one]
  map_mul' a b := by
    rw [← QuotientGroup.mk_mul]
    refine D.mk_eq_mk_of_forall_reciprocity_mk_eq hax K
      (D.exists_forall_reciprocity_mk_eq hax K (a * b)).choose_spec ?_
    intro L hL _
    rw [QuotientGroup.mk_mul, map_mul, (D.exists_forall_reciprocity_mk_eq hax K a).choose_spec L hL,
      (D.exists_forall_reciprocity_mk_eq hax K b).choose_spec L hL, QuotientGroup.mk_mul]
variable {K}
end Limit
end ClassFieldData
end GroundTheory.LocalField.Abstract


