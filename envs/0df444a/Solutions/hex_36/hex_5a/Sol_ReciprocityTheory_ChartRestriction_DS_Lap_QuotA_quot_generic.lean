-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.QuotA.quot_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:48:59.826476+00:00
-- url     : https://prove2.me/submissions/46d98195-2f8b-44b0-88a7-63044cfd5b87

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_c4.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsKfin
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_38.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_MultOne
import Definitions.hex_e2.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ImageLeClosGen
import Theorems.hex_ad.hex_e7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_QuotA_image_le_closGen
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_34.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_data_kfin_le
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_b7.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_kStable_of_isKStableSub
import Theorems.hex_20.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_isURepOn
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.QuotA
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.QuotA
theorem _root_.solution {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (A : Fin n → Fin n → Module.End ℂ Y)
    (G X Z : Submodule ℂ Y) (lam' : Fin n → ℝ) (hgap : StdGap ε lam') (φ : Y →ₗ[ℂ] smD ε (rreg ε))
    (hXG : X ≤ G)
    (hφ : ∀ a b, ∀ y ∈ G, φ (A a b y) = smE ε (rreg ε) a b (φ y))
    (hK3 : ∀ ψ : Y →ₗ[ℂ] smD ε (rreg ε), (∀ a b, ∀ y ∈ G, ψ (A a b y) = smE ε (rreg ε) a b (ψ y)) →
      ∀ x ∈ X, ψ x ≠ 0 → ∃ W : Submodule ℂ (smD ε (rreg ε)), W ≤ X.map ψ ∧
        IsKIrrHW ε (smE ε (rreg ε)) (lowK ε lam') W ∧
        ∀ v ∈ W, casimir (smE ε (rreg ε)) v = (casVal lam' : ℂ) • v)
    (hline : ∃ ys ∈ X, ∀ ψ : Y →ₗ[ℂ] smD ε (rreg ε),
      (∀ a b, ∀ y ∈ G, ψ (A a b y) = smE ε (rreg ε) a b (ψ y)) →
      ∀ w ∈ X.map ψ, IsKHWVec ε (smE ε (rreg ε)) (lowK ε lam') w → ∃ c : ℂ, w = c • ψ ys)
    (hkfin : ∀ x ∈ X, ∃ S : Submodule ℂ Y, S ≤ X ∧ FiniteDimensional ℂ S ∧ IsKStableSub ε A S ∧ x ∈ S)
    (hZX : Z ≤ X) (hZA : ∀ a b, ∀ y ∈ Z, A a b y ∈ Z) (hZφ : ∀ y ∈ X, ∀ y' ∈ Z, φ y = φ y' → y ∈ Z)
    {x : Y} (hx : x ∈ X) (hxZ : x ∉ Z) :
    ∃ (Y' : Submodule ℂ Y) (W : Submodule ℂ (smD ε (rreg ε))), Y' ≤ X ∧
      (∀ v, v ∈ W ↔ ∃ y ∈ Y', v = φ y) ∧ (∀ y ∈ Y', y ∈ Z → y = 0) ∧
      IsKIrrHW ε (smE ε (rreg ε)) (lowK ε lam') W ∧
      (∀ v ∈ W, casimir (smE ε (rreg ε)) v = (casVal lam' : ℂ) • v) ∧
      ∀ k' ∈ Kset ε, ∀ v ∈ W, ∃ v'' ∈ W, (v'' : L2 ε) = rreg ε k' (v : L2 ε) := by
  classical
  have hR := rreg_isURepOn ε
  have hDR := isDerivedOn_smE hR

  have hφx : φ x ≠ 0 := by
    intro h0
    exact hxZ (hZφ x hx 0 Z.zero_mem (by rw [h0, map_zero]))
  obtain ⟨W, hWX, hW, hcas⟩ := hK3 φ hφ x hx hφx
  obtain ⟨ys, hysX, hline⟩ := hline
  have hys : φ ys ∈ W := by
    obtain ⟨w, hw, hw0, hwK⟩ := hW.2.2.2
    obtain ⟨c, hc⟩ := hline φ hφ w (hWX hw) hwK
    have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hw0 hc
    have : φ ys = c⁻¹ • w := by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [this]; exact W.smul_mem _ hw
  have hWK := kStable_of_isKStableSub hR hDR W hW.1 hW.2.1
  have hclos := image_le_closGen A G X lam' φ hφ hK3 ys hline W hW hcas hys

  have hgen : φ x ∈ genSub (smE ε (rreg ε)) W := by
    obtain ⟨S, hSX, hSf, hSk, hxS⟩ := hkfin x hx
    set S' : Submodule ℂ (smD ε (rreg ε)) := S.map φ
    have hS'k : IsKStableSub ε (smE ε (rreg ε)) S' := by
      rintro a b hab _ ⟨s, hs, rfl⟩
      rw [← hφ a b s (hXG (hSX hs))]
      exact Submodule.mem_map_of_mem (hSk a b hab s hs)
    have hS'K := kStable_of_isKStableSub hR hDR S' inferInstance hS'k
    set SH : Submodule ℂ (L2 ε) := S'.map (smD ε (rreg ε)).subtype
    have hle := data_kfin_le hgap hR hDR hW hcas hWK SH
      (by rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact hclos s (hSX hs)) inferInstance
      (by
        rintro k hk _ ⟨v, hv, rfl⟩
        obtain ⟨w, hw, hweq⟩ := hS'K k hk v hv
        rw [Submodule.subtype_apply, ← hweq]
        exact Submodule.mem_map_of_mem hw)
    obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.1 (hle (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hxS)))
    rwa [← Subtype.ext hweq]

  set N0 : Submodule ℂ (smD ε (rreg ε)) := Z.map φ
  have hN0 : ∀ a b, ∀ v ∈ N0, smE ε (rreg ε) a b v ∈ N0 := by
    rintro a b _ ⟨z, hz, rfl⟩
    rw [← hφ a b z (hXG (hZX hz))]
    exact Submodule.mem_map_of_mem (hZA a b z hz)
  have hWN0 : W ⊓ N0 = ⊥ := by
    have hk : IsKStableSub ε (smE ε (rreg ε)) (W ⊓ N0) := fun a b hab v hv =>
      ⟨hW.2.1 a b hab v hv.1, hN0 a b v hv.2⟩
    rcases hW.2.2.1 _ inf_le_left hk with h | h
    · exact h
    · exfalso
      have hWle : W ≤ N0 := by rw [← h]; exact inf_le_right
      have hgle : genSub (smE ε (rreg ε)) W ≤ N0 := sInf_le ⟨hWle, hN0⟩
      obtain ⟨z, hz, hzeq⟩ := Submodule.mem_map.1 (hgle hgen)
      exact hxZ (hZφ x hx z hz hzeq.symm)

  set Y0 : Submodule ℂ Y := X ⊓ W.comap φ
  set K0 : Submodule ℂ Y0 := (LinearMap.ker φ).comap Y0.subtype
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl K0
  refine ⟨Q.map Y0.subtype, W, ?_, ?_, ?_, hW, hcas, hWK⟩
  · rintro _ ⟨q, -, rfl⟩; exact (Submodule.mem_inf.1 q.2).1
  · intro v
    constructor
    · intro hv
      obtain ⟨y₀, hy₀, rfl⟩ := Submodule.mem_map.1 (hWX hv)
      have hmem : (⟨y₀, Submodule.mem_inf.2 ⟨hy₀, hv⟩⟩ : Y0) ∈ K0 ⊔ Q := by rw [hQ.sup_eq_top]; trivial
      obtain ⟨k, hk, q, hq, hqk⟩ := Submodule.mem_sup.1 hmem
      refine ⟨q, Submodule.mem_map_of_mem hq, ?_⟩
      have hk0 : φ (k : Y) = 0 := hk
      have := congrArg (fun t : Y0 => φ (t : Y)) hqk
      simp only [Submodule.coe_add, map_add, hk0, zero_add] at this
      exact this.symm
    · rintro ⟨_, ⟨q, -, rfl⟩, rfl⟩
      exact (Submodule.mem_inf.1 q.2).2
  · rintro _ ⟨q, hq, rfl⟩ hz
    have h1 : φ (q : Y) ∈ W ⊓ N0 := ⟨(Submodule.mem_inf.1 q.2).2, Submodule.mem_map_of_mem hz⟩
    rw [hWN0, Submodule.mem_bot] at h1
    have hqK : q ∈ K0 := h1
    have : q ∈ K0 ⊓ Q := ⟨hqK, hq⟩
    rw [hQ.inf_eq_bot, Submodule.mem_bot] at this
    simp [this]
end ReciprocityTheory.ChartRestriction.DS.Lap.QuotA
