-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.nonempty_cyclic_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T15:22:20.1338+00:00
-- url     : https://prove2.me/submissions/d1771fcf-29da-4e12-8d1d-59b77a83c3f3

import Mathlib
import Definitions.hex_67.hex_6c.Def_ReciprocityTheory_GroupCohomology_IsLowExists
import Definitions.hex_b6.hex_c2.Def_ReciprocityTheory_GroupCohomology_LowNat
import Definitions.hex_85.hex_fe.Def_ReciprocityTheory_NeutralLocalFields_Duality
import Definitions.hex_a9.hex_b3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_FinCoh
import Theorems.hex_42.hex_c7.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_sub_toLinearMap
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open ReciprocityTheory.Coh CategoryTheory
noncomputable section
universe u
variable {R : Type u} [CommRing R]
variable {C : Type u} [CommGroup C] [Fintype C] [TopologicalSpace C] [IsTopologicalGroup C]
  [DiscreteTopology C]
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (M : TRep R C) (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (i : ℕ) (h0 : i ≠ 0)
    (hi : Even i) :
    Nonempty (M.H i ≃ₗ[R] (M.rho.invariants ⧸
      (LinearMap.range M.rho.norm).comap M.rho.invariants.subtype)) := by
  have : NeZero i := ⟨h0⟩
  have hW : LinearMap.ker (M.rho g - LinearMap.id) = M.rho.invariants := by
    ext x
    rw [Representation.mem_invariants_iff_of_forall_mem_zpowers M.rho g hg, LinearMap.mem_ker]
    simp [sub_eq_zero]
  rw [← sub_toLinearMap] at hW
  have e := scEquiv _ _ (Rep.FiniteCyclicGroup.normHomCompSub (Rep.of M.rho) g).zero _ hW
  exact ⟨finEquiv M i ≪≫ₗ
    (Rep.FiniteCyclicGroup.groupCohomologyIsoEven (Rep.of M.rho) g hg i hi).toLinearEquiv ≪≫ₗ e⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
