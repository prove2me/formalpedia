-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ind_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:45:46.719233+00:00
-- url     : https://prove2.me/submissions/3db39ca8-1208-4785-aae5-0c161a2c7b13

import Mathlib
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary
import Theorems.hex_82.hex_dd.Thm_Formalism_L2_SG_Pf_rp_pre
import Theorems.hex_a6.hex_e9.Thm_Formalism_L2_SG_Pf_rp_N_pre
import Theorems.hex_48.hex_3f.Thm_Formalism_L2_SG_Pf_rp_map
import Theorems.hex_73.hex_2a.Thm_Formalism_L2_SG_Pf_rp_inst
import Theorems.hex_7c.hex_d9.Thm_Formalism_L2_SG_Pf_rp_inst_inv
import Theorems.hex_56.hex_b4.Thm_Formalism_L2_SG_Pf_adele_tendsto
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open MeasureTheory Set Filter Topology NumberField
open scoped ENNReal InnerProductSpace symmDiff
open Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates
variable (I : AutInst) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure] (fund : Set I.GA)
  (hfd : I.IsFundDom (I.muA μf) fund) (R : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund))
  (hR : I.IsRightReg μf fund R)
include hfd hR
namespace Formalism.L2.SG.Pf
theorem _root_.solution {s : Set I.GA} (hs : MeasurableSet s) (hμs : (I.muA μf).restrict fund s ≠ ∞) :
    Tendsto (fun g : I.Ginf => R (g, 1) (indicatorConstLp 2 hs hμs (1 : ℂ))) (𝓝 1)
      (𝓝 (indicatorConstLp 2 hs hμs (1 : ℂ))) := by
  have hdet : ∀ v, IsUnit (I.P v).det := fun v => (Matrix.isUnit_iff_isUnit_det _).mp (I.P_unit v)
  have key : ∀ (P A B : Matrix (Fin I.n) (Fin I.n) ℂ), IsUnit P.det →
      P⁻¹ * A * P * (P⁻¹ * B * P) = P⁻¹ * (A * B) * P := by
    intro P A B hP
    calc P⁻¹ * A * P * (P⁻¹ * B * P) = P⁻¹ * A * (P * P⁻¹) * B * P := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (A * B) * P := by
        rw [Matrix.mul_nonsing_inv _ hP, Matrix.mul_one, Matrix.mul_assoc (P⁻¹) A B]
  have h1 : (1 : I.GA) ∈ I.GFset := by
    simp only [AutInst.GFset, Set.mem_setOf_eq]
    refine ⟨1, (Formalism.UG.UJ (starRingEnd I.E) I.J).one_mem, fun v => ?_, ?_⟩
    · simp [uMat, Matrix.nonsing_inv_mul _ (hdet v)]
    · simp [AutInst.fmat]
  have hmul : ∀ {a b : I.GA}, a ∈ I.GFset → b ∈ I.GFset → a * b ∈ I.GFset := by
    intro a b ha hb
    simp only [AutInst.GFset, Set.mem_setOf_eq] at ha hb ⊢
    obtain ⟨γ₁, hγ₁, hu₁, hf₁⟩ := ha
    obtain ⟨γ₂, hγ₂, hu₂, hf₂⟩ := hb
    refine ⟨γ₁ * γ₂, (Formalism.UG.UJ (starRingEnd I.E) I.J).mul_mem hγ₁ hγ₂, fun v => ?_, ?_⟩
    · have e : uMat ((a * b).1 v) = uMat (a.1 v) * uMat (b.1 v) := by simp [uMat]
      rw [e, hu₁ v, hu₂ v, key _ _ _ (hdet v), Units.val_mul, Matrix.map_mul]
    · have e : I.fmat (a * b).2 = I.fmat a.2 * I.fmat b.2 := by simp [AutInst.fmat]
      rw [e, hf₁, hf₂, Units.val_mul, Matrix.map_mul]
  have hinv : ∀ {a : I.GA}, a ∈ I.GFset → a⁻¹ ∈ I.GFset := by
    intro a ha
    simp only [AutInst.GFset, Set.mem_setOf_eq] at ha ⊢
    obtain ⟨γ, hγ, hu, hf⟩ := ha
    refine ⟨γ⁻¹, (Formalism.UG.UJ (starRingEnd I.E) I.J).inv_mem hγ, fun v => ?_, ?_⟩
    · have hM : uMat (a.1 v) * uMat (a⁻¹.1 v) = 1 := by simp [uMat]
      rw [← Matrix.inv_eq_right_inv hM]
      apply Matrix.inv_eq_right_inv
      rw [hu v, key _ _ _ (hdet v), ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.nonsing_inv_mul _ (hdet v)]
    · have hM : I.fmat a.2 * I.fmat a⁻¹.2 = 1 := by simp [AutInst.fmat]
      rw [← Matrix.inv_eq_right_inv hM]
      apply Matrix.inv_eq_right_inv
      rw [hf, ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.map_one _ (map_zero _) (map_one _)]
  let Γ : Subgroup I.GA :=
    { carrier := I.GFset
      mul_mem' := hmul
      one_mem' := h1
      inv_mem' := hinv }
  haveI hEc : Countable I.E := (Module.finBasis ℚ I.E).equivFun.injective.countable
  haveI hGLc : Countable (GL (Fin I.n) I.E) := by
    refine Function.Injective.countable
      (f := fun u : GL (Fin I.n) I.E => fun i j => (u : Matrix (Fin I.n) (Fin I.n) I.E) i j) ?_
    intro u w huw
    exact Units.ext (Matrix.ext fun i j => congrFun (congrFun huw i) j)
  haveI hΓc : Countable Γ := by
    refine Function.Injective.countable (f := fun x : Γ => Classical.choose x.2) ?_
    intro x y hxy
    have hxy' : Classical.choose x.2 = Classical.choose y.2 := hxy
    have sx := Classical.choose_spec x.2
    have sy := Classical.choose_spec y.2
    rw [hxy'] at sx
    apply Subtype.ext
    apply Prod.ext
    · funext v
      apply Subtype.ext
      apply Units.ext
      exact (sx.2.1 v).trans (sy.2.1 v).symm
    · apply Subtype.ext
      apply Units.ext
      exact sx.2.2.trans sy.2.2.symm
  haveI hli : (I.muA μf).IsMulLeftInvariant := by
    unfold AutInst.muA
    first
    | infer_instance
    | (unfold Formalism.REAL.muG; infer_instance)
  have hFD : rr_FD (I.muA μf) Γ fund := ⟨hfd.1, hfd.2.1, hfd.2.2⟩
  have hReg : rr_IsReg (I.muA μf) Γ fund R := by
    intro g' F'
    first
    | exact hR g' F'
    | (filter_upwards [hR g' F'] with x hx; rw [hx]; rfl)
  classical
  have hrep : ∀ y : I.GA, ∃ c ∈ Γ, rr_rep (Γ : Set I.GA) fund y = c * y ∧ c * y ∈ fund := by
    intro y
    have hex : ∃ γ ∈ (Γ : Set I.GA), γ * y ∈ fund := hFD.cov y
    refine ⟨hex.choose, hex.choose_spec.1, ?_, hex.choose_spec.2⟩
    unfold rr_rep
    first
    | exact dif_pos hex
    | rw [dif_pos hex]
    | simp only [dif_pos hex]
  have hN0 : I.muA μf (rr_N Γ fund) = 0 := by
    have h0 := rp_N_pre hFD (rp_inst I μf 1)
    have e1 : (fun x : I.GA => x * (((1 : I.Ginf), (1 : I.Gf)) : I.GA)) = id :=
      funext fun x => mul_one x
    first
    | (rw [e1, Set.preimage_id] at h0; exact h0)
    | simpa using h0
  have hs' : MeasurableSet (s ∩ fund) := hs.inter hfd.1
  have hs'f : I.muA μf (s ∩ fund) ≠ ∞ := by
    rw [← Measure.restrict_apply hs]
    exact hμs
  set A : Set I.GA := ⋃ γ : Γ, (fun z => (γ : I.GA) * z) ⁻¹' (s ∩ fund) with hA
  set X : I.L2 μf fund := indicatorConstLp 2 hs hμs (1 : ℂ) with hX
  set E : I.Ginf → Set I.GA := fun g => ((fun z => z * ((g, 1) : I.GA)) ⁻¹' A) ∆ A with hE
  set T : I.Ginf → Set I.GA :=
    fun g => (s ∩ fund) ∆ ((fun z => z * ((g, 1) : I.GA)) ⁻¹' (s ∩ fund)) with hT
  have hTm : ∀ g : I.Ginf, MeasurableSet (T g) := fun g => by
    rw [hT]
    exact hs'.symmDiff (hs'.preimage (measurable_mul_const _))
  have hpt : ∀ g : I.Ginf, ∀ᵐ x ∂(I.muA μf).restrict fund,
      ‖((R (g, 1) X - X : I.L2 μf fund) : I.GA → ℂ) x‖ ≤ ‖(E g).indicator (fun _ => (1 : ℂ)) x‖ := by
    intro g
    obtain ⟨hmeas, hmap⟩ := rp_map hFD (rp_inst I μf g) (rp_inst_inv I μf g)
    have hXs : ⇑X =ᵐ[(I.muA μf).restrict fund] s.indicator fun _ => (1 : ℂ) := by
      rw [hX]
      exact indicatorConstLp_coeFn
    have F3 : ∀ᵐ x ∂(I.muA μf).restrict fund,
        X (rr_rep (Γ : Set I.GA) fund (x * ((g, 1) : I.GA))) =
          s.indicator (fun _ => (1 : ℂ)) (rr_rep (Γ : Set I.GA) fund (x * ((g, 1) : I.GA))) :=
      ae_of_ae_map (p := fun y => X y = s.indicator (fun _ => (1 : ℂ)) y) hmeas
        (by rw [hmap]; exact hXs)
    have F7 : ∀ᵐ x ∂(I.muA μf).restrict fund, x * ((g, 1) : I.GA) ∉ rr_N Γ fund := by
      refine ae_restrict_of_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (rp_N_pre hFD (rp_inst I μf g))] with x hx
      first
      | simpa only [Set.mem_compl_iff, Set.mem_preimage] using hx
      | exact hx
    have F6 : ∀ᵐ x ∂(I.muA μf).restrict fund, x ∉ rr_N Γ fund := by
      refine ae_restrict_of_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr hN0] with x hx
      first
      | simpa only [Set.mem_compl_iff] using hx
      | exact hx
    filter_upwards [Lp.coeFn_sub (R (g, 1) X) X, hReg (g, 1) X, F3, hXs, ae_restrict_mem hfd.1, F6, F7]
      with x e1 e2 e3 e4 hxD hx6 hx7
    rw [e1]
    first
    | rw [Pi.sub_apply]
    | skip
    rw [e2, e3, e4]
    obtain ⟨c, hc, hcy, hcD⟩ := hrep (x * ((g, 1) : I.GA))
    rw [hcy]
    have hP1 : c * (x * ((g, 1) : I.GA)) ∈ s ↔ x * ((g, 1) : I.GA) ∈ A := by
      rw [hA, Set.mem_iUnion]
      constructor
      · intro h
        exact ⟨⟨c, hc⟩, h, hcD⟩
      · rintro ⟨γ, hγs, hγD⟩
        have hγ : (γ : I.GA) = c := by
          by_contra hne
          exact hx7 (show ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, γ₁ ≠ γ₂ ∧ γ₁ * (x * ((g, 1) : I.GA)) ∈ fund ∧
            γ₂ * (x * ((g, 1) : I.GA)) ∈ fund from ⟨(γ : I.GA), γ.2, c, hc, hne, hγD, hcD⟩)
        rw [← hγ]
        exact hγs
    have hP0 : x ∈ s ↔ x ∈ A := by
      rw [hA, Set.mem_iUnion]
      constructor
      · intro h
        refine ⟨1, ?_, ?_⟩
        · show (1 : I.GA) * x ∈ s
          rw [one_mul]
          exact h
        · show (1 : I.GA) * x ∈ fund
          rw [one_mul]
          exact hxD
      · rintro ⟨γ, hγs, hγD⟩
        have hγ : (γ : I.GA) = 1 := by
          by_contra hne
          exact hx6 (show ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, γ₁ ≠ γ₂ ∧ γ₁ * x ∈ fund ∧ γ₂ * x ∈ fund from
            ⟨(γ : I.GA), γ.2, 1, Γ.one_mem, hne, hγD, by rw [one_mul]; exact hxD⟩)
        have hγs' : (γ : I.GA) * x ∈ s := hγs
        rw [hγ, one_mul] at hγs'
        exact hγs'
    have hEx : x ∈ E g ↔ (x * ((g, 1) : I.GA) ∈ A ∧ x ∉ A ∨ x ∈ A ∧ x * ((g, 1) : I.GA) ∉ A) := by
      rw [hE]
      simp only [Set.mem_symmDiff, Set.mem_preimage]
    by_cases h1 : c * (x * ((g, 1) : I.GA)) ∈ s <;> by_cases h0 : x ∈ s
    · simp [Set.indicator_apply, h1, h0]
    · have hxE : x ∈ E g := hEx.mpr (Or.inl ⟨hP1.mp h1, fun h => h0 (hP0.mpr h)⟩)
      simp [Set.indicator_apply, h1, h0, hxE]
    · have hxE : x ∈ E g := hEx.mpr (Or.inr ⟨hP0.mp h0, fun h => h1 (hP1.mpr h)⟩)
      simp [Set.indicator_apply, h1, h0, hxE]
    · simp [Set.indicator_apply, h1, h0]
  have hET : ∀ g : I.Ginf, (I.muA μf).restrict fund (E g) ≤ I.muA μf (T g) := by
    intro g
    rw [Measure.restrict_apply' hfd.1]
    have hsub : E g ∩ fund ⊆ ⋃ γ : Γ, fund ∩ (fun z => (γ : I.GA) * z) ⁻¹' T g := by
      rintro x ⟨hxE, hxD⟩
      simp only [hE, hA, hT, Set.mem_symmDiff, Set.mem_preimage, Set.mem_iUnion,
        Set.mem_inter_iff] at hxE ⊢
      rcases hxE with ⟨⟨γ, hγs, hγD⟩, hno⟩ | ⟨⟨γ, hγs, hγD⟩, hno⟩
      · refine ⟨γ, hxD, Or.inr ⟨⟨?_, ?_⟩, fun h => hno ⟨γ, h.1, h.2⟩⟩⟩
        · simpa [mul_assoc] using hγs
        · simpa [mul_assoc] using hγD
      · refine ⟨γ, hxD, Or.inl ⟨⟨hγs, hγD⟩, fun h => hno ⟨γ, ?_, ?_⟩⟩⟩
        · simpa [mul_assoc] using h.1
        · simpa [mul_assoc] using h.2
    have heq : ∀ γ : Γ, I.muA μf (fund ∩ (fun z => (γ : I.GA) * z) ⁻¹' T g)
        = I.muA μf ((fun z => (γ : I.GA)⁻¹ * z) ⁻¹' fund ∩ T g) := by
      intro γ
      have hset : fund ∩ (fun z => (γ : I.GA) * z) ⁻¹' T g
          = (fun z => (γ : I.GA) * z) ⁻¹' ((fun z => (γ : I.GA)⁻¹ * z) ⁻¹' fund ∩ T g) := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_preimage, inv_mul_cancel_left]
      rw [hset, measure_preimage_mul]
    have hd : Pairwise (fun γ γ' : Γ => AEDisjoint (I.muA μf)
        ((fun z => (γ : I.GA)⁻¹ * z) ⁻¹' fund ∩ T g) ((fun z => (γ' : I.GA)⁻¹ * z) ⁻¹' fund ∩ T g)) := by
      intro γ γ' hne
      refine measure_mono_null ?_ hN0
      rintro z ⟨⟨h1, -⟩, ⟨h2, -⟩⟩
      show ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, γ₁ ≠ γ₂ ∧ γ₁ * z ∈ fund ∧ γ₂ * z ∈ fund
      exact ⟨(γ : I.GA)⁻¹, Γ.inv_mem γ.2, (γ' : I.GA)⁻¹, Γ.inv_mem γ'.2,
        fun heq => hne (Subtype.ext (inv_injective heq)), h1, h2⟩
    have hm : ∀ γ : Γ, NullMeasurableSet ((fun z => (γ : I.GA)⁻¹ * z) ⁻¹' fund ∩ T g) (I.muA μf) :=
      fun γ => ((hfd.1.preimage (measurable_const_mul _)).inter (hTm g)).nullMeasurableSet
    calc I.muA μf (E g ∩ fund)
        ≤ I.muA μf (⋃ γ : Γ, fund ∩ (fun z => (γ : I.GA) * z) ⁻¹' T g) := measure_mono hsub
      _ ≤ ∑' γ : Γ, I.muA μf (fund ∩ (fun z => (γ : I.GA) * z) ⁻¹' T g) := measure_iUnion_le _
      _ = ∑' γ : Γ, I.muA μf ((fun z => (γ : I.GA)⁻¹ * z) ⁻¹' fund ∩ T g) := tsum_congr heq
      _ = I.muA μf (⋃ γ : Γ, (fun z => (γ : I.GA)⁻¹ * z) ⁻¹' fund ∩ T g) := (measure_iUnion₀ hd hm).symm
      _ ≤ I.muA μf (T g) := measure_mono (Set.iUnion_subset fun γ x hx => hx.2)
  have hTle : ∀ g : I.Ginf, I.muA μf (T g) ≤
      I.muA μf ((s ∩ fund) \ (fun x => x * ((g, 1) : I.GA)) ⁻¹' (s ∩ fund)) +
      I.muA μf ((s ∩ fund) \ (fun x => x * ((g⁻¹, 1) : I.GA)) ⁻¹' (s ∩ fund)) := by
    intro g
    rw [hT]
    simp only [Set.symmDiff_def]
    refine (measure_union_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))
    have hset : (fun x => x * ((g, 1) : I.GA)) ⁻¹' (s ∩ fund) \ (s ∩ fund)
        = (fun x => x * ((g, 1) : I.GA)) ⁻¹'
            ((s ∩ fund) \ (fun x => x * ((g⁻¹, 1) : I.GA)) ⁻¹' (s ∩ fund)) := by
      ext x
      have e : x * ((g, 1) : I.GA) * ((g⁻¹, 1) : I.GA) = x := by
        have hgg : ((g, 1) : I.GA) * ((g⁻¹, 1) : I.GA) = 1 := Prod.ext (by simp) (by simp)
        rw [mul_assoc, hgg, mul_one]
      simp only [Set.mem_diff, Set.mem_preimage, e]
    rw [hset, rp_pre (rp_inst I μf g)]
  have hδ := adele_tendsto I μf hs' hs'f
  have hδ' : Tendsto (fun g : I.Ginf =>
      I.muA μf ((s ∩ fund) \ (fun x => x * ((g⁻¹, 1) : I.GA)) ⁻¹' (s ∩ fund))) (𝓝 1) (𝓝 0) := by
    have hinv : Tendsto (fun g : I.Ginf => g⁻¹) (𝓝 1) (𝓝 1) := by
      simpa using (continuous_inv.tendsto (1 : I.Ginf))
    exact hδ.comp hinv
  have hf := hδ.add hδ'
  rw [add_zero] at hf
  have hE0 : Tendsto (fun g : I.Ginf => (I.muA μf).restrict fund (E g)) (𝓝 1) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf (fun _ => zero_le)
      (fun g => (hET g).trans (hTle g))
  have hr : (0 : ℝ) < 1 / (2 : ℝ≥0∞).toReal := by norm_num
  have hpow : Tendsto (fun g : I.Ginf =>
      ((I.muA μf).restrict fund (E g)) ^ (1 / (2 : ℝ≥0∞).toReal)) (𝓝 1) (𝓝 0) := by
    have h0 := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos hr] at h0
    exact h0.comp hE0
  have hind : ∀ g : I.Ginf, eLpNorm ((E g).indicator fun _ => (1 : ℂ)) 2 ((I.muA μf).restrict fund)
      ≤ ((I.muA μf).restrict fund (E g)) ^ (1 / (2 : ℝ≥0∞).toReal) := fun g =>
    (eLpNorm_indicator_const_le (1 : ℂ) 2).trans (by simp)
  have he : Tendsto (fun g : I.Ginf =>
      eLpNorm ⇑(R (g, 1) X - X) 2 ((I.muA μf).restrict fund)) (𝓝 1) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow (fun _ => zero_le)
      (fun g => (eLpNorm_mono_ae (hpt g)).trans (hind g))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun g : I.Ginf =>
      (eLpNorm ⇑(R (g, 1) X - X) 2 ((I.muA μf).restrict fund)).toReal) (𝓝 1) (𝓝 0) := by
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
    first
    | rw [ENNReal.zero_toReal] at h3
    | rw [ENNReal.toReal_zero] at h3
    | simp only [ENNReal.zero_toReal] at h3
    exact h3
  refine h2.congr (fun g => ?_)
  exact (Lp.norm_def _).symm
end Formalism.L2.SG.Pf
