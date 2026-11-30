-- Prove2me | solution 1 for Formalism.L2.SG.Pf.reg_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:45:48.059762+00:00
-- url     : https://prove2.me/submissions/d624f976-5f1f-498e-9793-8cfd17b46def

import Mathlib
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary
import Theorems.hex_f9.hex_13.Thm_Formalism_L2_SG_Pf_rp_mul
import Theorems.hex_73.hex_2a.Thm_Formalism_L2_SG_Pf_rp_inst
import Theorems.hex_7c.hex_d9.Thm_Formalism_L2_SG_Pf_rp_inst_inv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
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
theorem _root_.solution (a b : I.Ginf) : R (a * b, 1) = (R (a, 1)).comp (R (b, 1)) := by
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
  have e : ((a * b, 1) : I.GA) = ((a, 1) : I.GA) * ((b, 1) : I.GA) := Prod.ext (by simp) (by simp)
  rw [e]
  exact rp_mul hFD hReg (rp_inst I μf a) (rp_inst_inv I μf a) (by rw [← e]; exact rp_inst I μf (a * b))
end Formalism.L2.SG.Pf
