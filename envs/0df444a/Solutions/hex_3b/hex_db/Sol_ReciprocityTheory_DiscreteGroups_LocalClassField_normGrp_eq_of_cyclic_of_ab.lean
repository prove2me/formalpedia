-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.normGrp_eq_of_cyclic_of_ab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:56:17.948436+00:00
-- url     : https://prove2.me/submissions/473b1944-19e0-4cf1-aebd-b0f2fa400a4e

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
import Definitions.hex_d6.hex_42.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormLimit
import Theorems.hex_e0.hex_30.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_ofK_eq_nl
import Theorems.hex_3a.hex_04.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normHom_kbarRep_nl
import Theorems.hex_cf.hex_ec.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_twist_nl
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
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
import Theorems.hex_b5.hex_b8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsAbLK_of_le
import Theorems.hex_f9.hex_5f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsRecip_conj
import Theorems.hex_e7.hex_7c.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsRecip_mem_subG_iff
import Theorems.hex_d3.hex_a0.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsRecip_of_le
import Theorems.hex_c5.hex_1f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_TrivOn_of_le
import Theorems.hex_5f.hex_c8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_comap_resGK_subG
import Theorems.hex_a9.hex_5d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_isRecip
import Theorems.hex_68.hex_47.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_isRecip_of_gal
import Theorems.hex_aa.hex_65.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finDim_of_le
import Theorems.hex_c9.hex_c8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isAbLK_of_cyclic
import Theorems.hex_3a.hex_a7.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_normGrp_iff
import Theorems.hex_5f.hex_f9.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_subG_iff
import Theorems.hex_27.hex_c4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normGrp_anti
import Theorems.hex_0c.hex_a6.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normHom_mem
import Theorems.hex_55.hex_72.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normHom_trans
import Theorems.hex_2f.hex_af.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_range_resGK
import Theorems.hex_de.hex_e5.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_subG_anti
import Theorems.hex_fa.hex_41.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_subG_le_iff
import Theorems.hex_38.hex_68.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_subG_normal_iff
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
open scoped commutatorElement
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) {M E : IntermediateField ℚ_[p] (PadicAlgCl p)} (hKM : K ≤ M) [(subG p K M).Normal] (σ : GK p K)
    (hσ : ∀ g : GalLK p K M, g ∈ Subgroup.zpowers (QuotientGroup.mk σ : GalLK p K M)) (hL : IsAbLK p M L)
    [(subG p K L).Normal] (hE : IsAbLK p K E) (hEL : E ≤ L)
    (hE' : subG p K E = subG p K L ⊔ commutator (GK p K)) : normGrp p K L = normGrp p K E := by
  have hLf := hL.fin
  have hML := hL.le
  have hKL := hKM.trans hML
  have hM : FiniteDimensional ℚ_[p] M := finDim_of_le p hLf hML
  refine le_antisymm (normGrp_anti hLf hE.le hEL) fun a ha => ?_
  have hMab : IsAbLK p K M := isAbLK_of_cyclic hM hKM _ hσ
  have hME : M ≤ E := by
    have := (subG_le_iff (L := M) (L' := E) hKM).1 (by rw [hE']; exact sup_le (subG_anti hML) hMab.comm)
    rwa [sup_eq_right.2 hE.le] at this
  have hEab : IsAbLK p M E := hL.of_le hME hEL
  obtain ⟨y, hy, hya⟩ := (mem_normGrp_iff p K E a).1 ha
  obtain ⟨b, hb⟩ := exists_ofK_eq_nl _ (normHom_mem hE.fin hME y hy)
  have hbN : b ∈ normGrp p M E := (mem_normGrp_iff p M E b).2 ⟨y, hy, hb.symm⟩
  have hba : normHom p K M (ofK p M (Additive.ofMul b)) = ofK p K (Additive.ofMul a) := by
    rw [hb, normHom_trans hE.fin hKM hME y hy, hya]
  obtain ⟨g, hg⟩ := exists_isRecip hL b
  have hgE : g ∈ subG p M E := ((hg.of_le hEL).mem_subG_iff hM hEab).2 hbN
  have hgE' : resGK hKM g ∈ subG p K L ⊔ commutator (GK p K) := by
    rw [← hE']; exact hgE
  obtain ⟨h', hh'⟩ := exists_twist_nl hKM σ hσ hL.comm _ hgE'
  obtain ⟨c, hc⟩ := exists_isRecip_of_gal hM hL h'
  have stM := (subG_normal_iff hKM).1 inferInstance
  have stL := (subG_normal_iff hKL).1 inferInstance
  have hσc : kbarRep p K σ (ofK p M (Additive.ofMul c)) ∈ multOf p M := stM σ _ (ofK_mem p M _)
  obtain ⟨c', hc'⟩ := exists_ofK_eq_nl _ hσc
  obtain ⟨g', hg'⟩ : ∃ g' : GK p M, resGK hKM g' = σ * resGK hKM h' * σ⁻¹ := by
    have : σ * resGK hKM h' * σ⁻¹ ∈ (resGK hKM).range := by
      rw [range_resGK]
      exact Subgroup.Normal.conj_mem inferInstance _ (by rw [← range_resGK hKM]; exact ⟨_, rfl⟩) σ
    exact this
  have hc'' : IsRecip p M L c' g' := IsRecip.conj hK hM hKM σ (stM σ) (stL σ) (stL σ⁻¹) (b := c) (b' := c')
    (congrArg (fun z : KbarMult p => ((Additive.toMul z : (PadicAlgCl p)ˣ) : PadicAlgCl p)) hc') hg' hc
  have hd : IsRecip p M L (b⁻¹ * (c' * c⁻¹)) (g⁻¹ * (g' * h'⁻¹)) := hg.inv.mul (hc''.mul hc.inv)
  have hdm : g⁻¹ * (g' * h'⁻¹) ∈ subG p M L := by
    rw [← comap_resGK_subG hKM L, Subgroup.mem_comap]
    simp only [map_mul, map_inv, hg']
    exact hh'
  obtain ⟨l, hl, hld⟩ := (mem_normGrp_iff p M L _).1 ((hd.mem_subG_iff hM hL).1 hdm)
  refine (mem_normGrp_iff p K L a).2 ⟨-l, neg_mem hl, ?_⟩
  rw [map_neg, ← normHom_trans hLf hKM hML l hl, hld, ofMul_mul, ofMul_mul, ofMul_inv, ofMul_inv, map_add, map_add,
    map_neg, map_neg, map_add, map_add, map_neg, map_neg, hc', normHom_kbarRep_nl hM σ _ (ofK_mem p M _), hba]
  abel
end ReciprocityTheory.DiscreteGroups.LocalClassField
