-- Prove2me | solution 1 for Formalism.L2.SG.LsDatumA.gram_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:52:42.46013+00:00
-- url     : https://prove2.me/submissions/daa9388e-834b-4a90-8380-5c97819382c8

import Mathlib
import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_7b.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumA
import Definitions.hex_75.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAGram
import Theorems.hex_8e.hex_8c.Thm_Formalism_L2_SG_LsDatumA_cornerM_mul
import Theorems.hex_cc.hex_8d.Thm_Formalism_L2_SG_LsDatumA_mul_cornerM
import Theorems.hex_27.hex_8b.Thm_Formalism_L2_SG_LsDatumA_gram_eq_fromBlocks
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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


section
noncomputable section
open ValuativeRel Matrix
namespace Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
section Gram
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
private theorem det_sub_cornerM (N : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (t : E) :
    (N - cornerM t).det = N.det - t * (N.submatrix Fin.castSucc Fin.castSucc).det := by
  have hP : (-1 : E) ^ ((Fin.last r : ℕ) + (Fin.last r : ℕ)) = 1 := by
    rw [← two_mul, pow_mul]
    simp
  have hsub : ∀ j : Fin (r + 1), (N - cornerM t).submatrix (Fin.last r).succAbove j.succAbove =
      N.submatrix (Fin.last r).succAbove j.succAbove := by
    intro j
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, cornerM, Matrix.of_apply, Fin.succAbove_last]
    rw [if_neg (fun h => (Fin.castSucc_lt_last a).ne h.1), sub_zero]
  have hrow : ∀ k : Fin r, (N - cornerM t : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (Fin.last r) k.castSucc =
      N (Fin.last r) k.castSucc := by
    intro k
    simp only [Matrix.sub_apply, cornerM, Matrix.of_apply]
    rw [if_neg (fun h => (Fin.castSucc_lt_last k).ne h.2), sub_zero]
  rw [Matrix.det_succ_row (N - cornerM t) (Fin.last r), Matrix.det_succ_row N (Fin.last r),
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [hsub, hrow, hP]
  simp only [Matrix.sub_apply, cornerM, Matrix.of_apply, eq_self_iff_true, and_self, ite_true,
    Fin.succAbove_last]
  ring
private theorem det_cj_transpose_eq_cj_det {n : Type} [Fintype n] [DecidableEq n] (N : Matrix n n E) :
    (Matrix.of fun a b => M.L.cj (N b a)).det = M.L.cj N.det := by
  calc (Matrix.of fun a b => M.L.cj (N b a)).det
      = ((M.L.cj : E →+* E).mapMatrix N).transpose.det := rfl
    _ = ((M.L.cj : E →+* E).mapMatrix N).det := Matrix.det_transpose _
    _ = (M.L.cj : E →+* E) N.det := (RingHom.map_det _ _).symm
    _ = M.L.cj N.det := rfl
end Gram
end Formalism.L2.SG.LsDatumA
end
end

set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LsDatumA
theorem _root_.solution (f f' : Fin (r + 1) → V) (T T' : F) (hF : Formalism.MainNotions.ThinScalesBound.FrameK H f T)
    (hF' : Formalism.MainNotions.ThinScalesBound.FrameK H f' T') (hD : IsUnit (H.Dl f f' (r + 1))) :
    ∃ s : E, s * s = 1 ∧ (H.gram (Sum.elim f f')).det * s = H.Gdet f f' T T' := by
  classical
  have hdB : H.Dl f f' (r + 1) = (H.Zhat f f').det := by
    rw [HermSp.Dl, dif_pos le_rfl]
    exact congrArg Matrix.det (Matrix.ext fun i j => rfl)
  have hdBr : H.Dl f f' r = ((H.Zhat f f').submatrix Fin.castSucc Fin.castSucc).det := by
    rw [HermSp.Dl, dif_pos (by omega : r ≤ r + 1)]
    exact congrArg Matrix.det (Matrix.ext fun i j => rfl)
  haveI hBinv : Invertible (H.Zhat f f') := Matrix.invertibleOfIsUnitDet _ (hdB ▸ hD)
  have hcorner : cornerM (r := r) (-algebraMap F E T') * ⅟(H.Zhat f f') * cornerM (-algebraMap F E T) =
      cornerM (algebraMap F E T * algebraMap F E T' * (⅟(H.Zhat f f')) (Fin.last r) (Fin.last r)) := by
    ext a b
    rw [mul_cornerM, cornerM_mul]
    simp only [cornerM, Matrix.of_apply]
    by_cases ha : a = Fin.last r <;> by_cases hb : b = Fin.last r <;> simp [ha, hb] <;> ring
  have hP : (-1 : E) ^ ((Fin.last r : ℕ) + (Fin.last r : ℕ)) = 1 := by
    rw [← two_mul, pow_mul]
    simp
  have hinv : (⅟(H.Zhat f f')) (Fin.last r) (Fin.last r) =
      Ring.inverse (H.Zhat f f').det * ((H.Zhat f f').submatrix Fin.castSucc Fin.castSucc).det := by
    rw [Matrix.invOf_eq_nonsing_inv, Matrix.inv_def, Matrix.smul_apply,
      Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, smul_eq_mul, hP, one_mul]
  have hC : (Matrix.of fun a b => M.L.cj (H.Zhat f f' b a)).det = M.L.cj (H.Zhat f f').det :=
    det_cj_transpose_eq_cj_det _
  have hCs : ((Matrix.of fun a b => M.L.cj (H.Zhat f f' b a)).submatrix Fin.castSucc Fin.castSucc).det =
      M.L.cj ((H.Zhat f f').submatrix Fin.castSucc Fin.castSucc).det :=
    det_cj_transpose_eq_cj_det _
  have hu : (H.Zhat f f').det * Ring.inverse (H.Zhat f f').det = 1 :=
    Ring.mul_inverse_cancel _ (hdB ▸ hD)
  rw [gram_eq_fromBlocks H f f' T T' hF hF']
  refine ⟨((Equiv.Perm.sign (Equiv.sumComm (Fin (r + 1)) (Fin (r + 1))) : ℤ) : E), ?_, ?_⟩
  · rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  · have h1 := Matrix.det_permute' (Equiv.sumComm (Fin (r + 1)) (Fin (r + 1)))
      (Matrix.fromBlocks (cornerM (-algebraMap F E T)) (H.Zhat f f')
        (Matrix.of fun a b => M.L.cj (H.Zhat f f' b a)) (cornerM (-algebraMap F E T')))
    have hperm : (Matrix.fromBlocks (cornerM (-algebraMap F E T)) (H.Zhat f f')
        (Matrix.of fun a b => M.L.cj (H.Zhat f f' b a)) (cornerM (-algebraMap F E T'))).submatrix id
          (Equiv.sumComm (Fin (r + 1)) (Fin (r + 1))) =
        Matrix.fromBlocks (H.Zhat f f') (cornerM (-algebraMap F E T)) (cornerM (-algebraMap F E T'))
          (Matrix.of fun a b => M.L.cj (H.Zhat f f' b a)) := by
      ext (i | i) (j | j) <;> rfl
    rw [hperm, Matrix.det_fromBlocks₁₁, hcorner, det_sub_cornerM, hinv, hC, hCs] at h1
    simp only [HermSp.Gdet, HermSp.normE]
    rw [hdB, hdBr, (algebraMap F E).map_mul T T']
    linear_combination (-1 : E) * h1 - (algebraMap F E T * algebraMap F E T' *
      (((H.Zhat f f').submatrix Fin.castSucc Fin.castSucc).det *
        M.L.cj ((H.Zhat f f').submatrix Fin.castSucc Fin.castSucc).det)) * hu
end Formalism.L2.SG.LsDatumA
