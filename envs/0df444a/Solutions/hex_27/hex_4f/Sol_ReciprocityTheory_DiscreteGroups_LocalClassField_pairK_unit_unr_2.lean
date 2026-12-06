-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.pairK_unit_unr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:50:00.785168+00:00
-- url     : https://prove2.me/submissions/b697722d-ccde-42eb-8043-db554140aef1

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_a6.hex_6f.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecUnr
import Theorems.hex_13.hex_45.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_urOfK_val
import Theorems.hex_61.hex_95.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_ur_cocycle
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
import Theorems.hex_3b.hex_50.Thm_ReciprocityTheory_Coh_InflationTransgression_cj_coe
import Theorems.hex_3e.hex_e8.Thm_ReciprocityTheory_Coh_ProjectiveLinePlaces_cls_eq_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
import Theorems.hex_44.hex_15.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_le_Kur
import Theorems.hex_9a.hex_2c.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vLayerMap_spec
import Theorems.hex_58.hex_df.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_valuation_unramified_closure_h2_bijective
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
attribute [local simp] ReciprocityTheory.Coh.InflationTransgression.cj_coe
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (a : Kˣ) (ha : a ∈ UK p K) (χ : charGrp (GK p K))
    (hχ : TrivOn p K (MaximalUnramifiedExtension p K) χ) : pairK p K a χ = 0 := by
  obtain ⟨t, m, z, hz, -, -, -, hzm, h⟩ := exists_ur_cocycle a χ hχ
  have hv : vLayerMap p K (MaximalUnramifiedExtension p K) (urOfK p K a) = 0 := by
    apply Int.cast_injective (α := ℝ)
    rw [vLayerMap_spec p le_Kur, urOfK_val, vbar_apply]
    have ha' : ‖((a : K) : PadicAlgCl p)‖ = 1 := ha
    show (eK p (MaximalUnramifiedExtension p K) : ℝ) * - Real.logb p ‖((a : K) : PadicAlgCl p)‖ = _
    rw [ha']
    simp
  have hf0 : (vLayer p K (MaximalUnramifiedExtension p K)).hom.f 2 z = 0 := by
    apply Subtype.ext
    funext g
    show vLayerMap p K (MaximalUnramifiedExtension p K) (z.1 fun i => g i) = 0
    rw [hzm, map_zsmul, hv, smul_zero]
  have hc : (urT p K).coch.cls 2 z hz = 0 := by
    apply (valuation_unramified_closure_h2_bijective hK).1
    rw [map_zero]
    show (trivRep (GalLK p K (MaximalUnramifiedExtension p K)) ℤ).coch.cls 2 ((vLayer p K (MaximalUnramifiedExtension p K)).hom.f 2 z) _ = 0
    refine (LongExactSequenceMaps.cls_eq_zero _ 2 _ _).2 ?_
    rw [hf0]
    exact Submodule.zero_mem _
  unfold pairK
  rw [h, hc, map_zero, map_zero]
end ReciprocityTheory.DiscreteGroups.LocalClassField
