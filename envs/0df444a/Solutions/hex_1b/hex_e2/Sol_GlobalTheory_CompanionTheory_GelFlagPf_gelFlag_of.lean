-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GelFlagPf.gelFlag_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:24:41.568361+00:00
-- url     : https://prove2.me/submissions/bfd13cef-a659-469d-8ca6-a994bd60b937

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_30.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommuteStatement
import Definitions.hex_8b.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormalStatement
import Definitions.hex_8e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffMulRight
import Theorems.hex_ca.hex_d7.Thm_GlobalTheory_CompanionTheory_GelFlagPf_exists_adapted
import Theorems.hex_22.hex_87.Thm_GlobalTheory_CompanionTheory_GelFlagPf_map_eq
import Theorems.hex_de.hex_7b.Thm_GlobalTheory_CompanionTheory_GelFlagPf_isUnit_unip
import Theorems.hex_64.hex_92.Thm_GlobalTheory_CompanionTheory_GelFlagPf_exists_nil
import Theorems.hex_9c.hex_b6.Thm_GlobalTheory_CompanionTheory_GelFlagPf_mul_mem
import Theorems.hex_e8.hex_99.Thm_GlobalTheory_CompanionTheory_GelFlagPf_contDiff_mul_left
import Theorems.hex_ca.hex_ff.Thm_GlobalTheory_CompanionTheory_GelFlagPf_contDiff_mul_right
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_CompanionTheory_RCalc_mulL_apply
import Theorems.hex_5f.hex_2a.Thm_GlobalTheory_CompanionTheory_RCalc_mulR_apply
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
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulL_apply
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulR_apply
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
open Matrix
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelFlagPf
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.GelFlagPf
theorem _root_.solution (hC : GelComm) (hN : GelN) : GelFlag := by
  intro n V _ _ W₁ W₂ hle A f hA hf hAq hfN s m x hx
  obtain ⟨P, blk, hP, hb, h1, h2⟩ := exists_adapted W₁ W₂ hle
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have hQP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet
  have hPQ : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdet
  have hPm : P ∈ GLs n := hdet.ne_zero
  have hQm : P⁻¹ ∈ GLs n := ((Matrix.isUnit_iff_isUnit_det _).1 ((Matrix.isUnit_nonsing_inv_iff).2 hP)).ne_zero
  have hAf : ContDiffOn ℝ ∞ (fun y => A y (f y)) (GLs n) :=
    ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp_contDiffOn hA).clm_apply hf
  have hAxf : ContDiffOn ℝ ∞ (fun y => A x (f y)) (GLs n) :=
    ((A x).restrictScalars ℝ).contDiff.comp_contDiffOn hf
  let F : Mat n → V × V := fun y => (A y (f y), A x (f y))
  have hF : ContDiffOn ℝ ∞ F (GLs n) := hAf.prodMk hAxf
  let D : Mat n → V := fun y => A y (f y) - A x (f y)
  have hD : ContDiffOn ℝ ∞ D (GLs n) := hAf.sub hAxf
  have e1 : gel s m (fun y => A y (f y)) x = (gel s m F x).1 :=
    ((hC n (V × V) V s m F hF).2 x hx).2.2 (ContinuousLinearMap.fst ℂ V V)
  have e2 : gel s m (fun y => A x (f y)) x = (gel s m F x).2 :=
    ((hC n (V × V) V s m F hF).2 x hx).2.2 (ContinuousLinearMap.snd ℂ V V)
  have e3 : gel s m D x = (gel s m F x).1 - (gel s m F x).2 :=
    ((hC n (V × V) V s m F hF).2 x hx).2.2 (ContinuousLinearMap.fst ℂ V V - ContinuousLinearMap.snd ℂ V V)
  have e4 : gel s m (fun y => A x (f y)) x = A x (gel s m f x) :=
    ((hC n V V s m f hf).2 x hx).2.2 (A x)
  set r : Mat n := P⁻¹ * x with hr
  have hrm : r ∈ GLs n := mul_mem hQm hx
  let D₁ : Mat n → V := fun y => D (P * y)
  have hD₁ : ContDiffOn ℝ ∞ D₁ (GLs n) :=
    hD.comp (contDiff_mul_left P).contDiffOn fun y hy => mul_mem hPm hy
  let h : Mat n → V := fun y => D₁ (y * r)
  have hh : ContDiffOn ℝ ∞ h (GLs n) :=
    hD₁.comp (contDiff_mul_right r).contDiffOn fun y hy => mul_mem hy hrm
  have hone : (1 : Mat n) ∈ GLs n := by simp [GLs]
  have e5 : gel s m h 1 = gel s m D₁ (1 * r) := (((hC n V V s m D₁ hD₁).2 1 hone).2.1 r hrm).2
  have e6 : gel s m D₁ r = gel s m D (P * r) := (((hC n V V s m D hD).2 r hrm).2.1 P hPm).1
  have hPr : P * r = x := by rw [hr, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have hzero : gel s m h 1 = 0 := by
    refine hN n V blk h hh ?_ ?_ s m 1 hone ?_
    · intro u hu g hg
      obtain ⟨U, hUN, hU⟩ := exists_nil hP hb h1 h2 hu
      have hUunit : IsUnit (u : Mat n) := isUnit_unip hb hu
      have hy : P * (g * r) ∈ GLs n := mul_mem hPm (mul_mem hg hrm)
      have hshift : P * (u * g * r) = U.val * (P * (g * r)) := by
        rw [hU]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P⁻¹ P, hQP, Matrix.one_mul]
      have hstab1 := map_eq (g := u) hP hUunit h1 (fun a b hab => by
        have : ¬ blk a < blk b := by omega
        have h0 := hu a b this
        have hne : a ≠ b := by rintro rfl; omega
        simpa [Matrix.sub_apply, Matrix.one_apply, hne] using h0)
      have hstab2 := map_eq (g := u) hP hUunit h2 (fun a b hab => by
        have : ¬ blk a < blk b := by omega
        have h0 := hu a b this
        have hne : a ≠ b := by rintro rfl; omega
        simpa [Matrix.sub_apply, Matrix.one_apply, hne] using h0)
      have hUm : U.val ∈ GLs n := by
        have : IsUnit U.val.det := (Matrix.isUnit_iff_isUnit_det _).1 U.isUnit
        exact this.ne_zero
      show D (P * (u * g * r)) = D (P * (g * r))
      rw [hshift]
      show A _ (f _) - A x (f _) = A _ (f _) - A x (f _)
      rw [hfN U hUN _ hy, hAq U.val hUm (by rw [hU]; exact hstab1) (by rw [hU]; exact hstab2) _ hy]
    · intro g hg hgb
      have hgu : IsUnit g := (Matrix.isUnit_iff_isUnit_det g).2 (isUnit_iff_ne_zero.2 hg)
      have hbl : ∀ a b, blk b < blk a → g a b = 0 := fun a b hab => hgb a b (by omega)
      have hq : P * g * P⁻¹ ∈ GLs n := mul_mem (mul_mem hPm hg) hQm
      have hx' : P * (g * r) = (P * g * P⁻¹) * x := by
        rw [hr]; simp only [Matrix.mul_assoc]
      show D (P * (g * r)) = 0
      rw [hx']
      show A _ (f _) - A x (f _) = 0
      rw [hAq _ hq (map_eq hP hgu h1 hbl) (map_eq hP hgu h2 hbl) x hx]
      exact sub_self _
    · intro a b hab
      exact Matrix.one_apply_ne (fun h => hab (by rw [h]))
  have e7 : gel s m D x = 0 := by
    rw [← hPr, ← e6]
    rw [Matrix.one_mul] at e5
    rw [← e5, hzero]
  have : gel s m (fun y => A y (f y)) x - A x (gel s m f x) = 0 := by
    rw [e1, ← e4, e2, ← e3, e7]
  exact sub_eq_zero.1 this
end GlobalTheory.CompanionTheory.GelFlagPf
