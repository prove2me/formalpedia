-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mul_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:01:03.89153+00:00
-- url     : https://prove2.me/submissions/d23b4d42-a2c2-4919-9e02-ddbabe262b8e

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
import Definitions.hex_a4.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationBoundDetPowerFactor
import Definitions.hex_07.hex_0f.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GenericMatrixEvaluationDet
import Theorems.hex_ed.hex_6a.Thm_Formalism_MainNotions_G_GLWeightTheory_mul_mL_coefL
import Theorems.hex_bc.hex_ef.Thm_Formalism_MainNotions_G_GLWeightTheory_mul_mL_twist
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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



set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type} [CommRing R] {ι : Type} {r : ℕ} [NeZero r] (LL : Letters ι) (S : Set ι)
  {k1 : Type} [CommRing k1]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (j : R →+* k1) (g0 g0inv : Matrix (Fin r) (Fin r) k1) (h : g0 * g0inv = 1)
    (hK : (C : k1 →+* MvPolynomial (ι × Fin r) k1).mapMatrix g0 *
      (C : k1 →+* MvPolynomial (ι × Fin r) k1).mapMatrix g0inv = 1) :
    (eval₂Hom (AddMonoidAlgebra.mapRingHom ℤ (mul_sp ((C : k1 →+* MvPolynomial (ι × Fin r) k1).comp j) _ _ hK))
      (fun v => LaurentPolynomial.C (mul_xx LL S g0 g0inv v))).comp (twistSub LL S (lastIdx r)) =
      (mul_dl LL S).comp (eBeta LL S j g0 g0inv) := by
  classical
  have hinv : g0inv * g0 = 1 := mul_eq_one_comm.1 h
  set mL := mul_mL ((C : k1 →+* MvPolynomial (ι × Fin r) k1).comp j) hK with hmL
  set G0L : Matrix (Fin r) (Fin r) (LaurentPolynomial (MvPolynomial (ι × Fin r) k1)) :=
    g0.map (fun x => LaurentPolynomial.C (C x)) with hG0L
  set G0iL : Matrix (Fin r) (Fin r) (LaurentPolynomial (MvPolynomial (ι × Fin r) k1)) :=
    g0inv.map (fun x => LaurentPolynomial.C (C x)) with hG0iL
  have hii : G0iL * G0L = 1 := by
    have := congrArg ((LaurentPolynomial.C.comp (C : k1 →+* MvPolynomial (ι × Fin r) k1)).mapMatrix) hinv
    rw [map_mul, map_one] at this
    exact this
  obtain ⟨TW, hTW⟩ : ∃ TW : ℤ → Matrix (Fin r) (Fin r) (LaurentPolynomial (MvPolynomial (ι × Fin r) k1)),
      ∀ k, TW k = G0L * mul_Dg _ r k * G0iL := ⟨_, fun _ => rfl⟩
  have htw : ∀ k : ℤ, mL.mapMatrix (twistMat R r (lastIdx r) k) = TW k := by
    intro k
    rw [hmL, mul_mL_twist, hTW]
    rfl
  apply MvPolynomial.ringHom_ext
  · intro a
    have := mul_mL_coefL ((C : k1 →+* MvPolynomial (ι × Fin r) k1).comp j) hK a
    simp only [RingHom.comp_apply, twistSub, eBeta, mul_dl, coe_eval₂Hom, eval₂_C]
    exact this
  · rintro ⟨l, c⟩
    simp only [RingHom.comp_apply]
    by_cases hS : l ∈ S
    · by_cases hv : LL.vec l = true
      · have e1 : twistSub LL S (lastIdx r) (X (l, c) : MvPolynomial (ι × Fin r) R) =
            ∑ b : Fin r, C (twistMat R r (lastIdx r) 1 b c) * X (l, b) := by
          simp [twistSub, hS, hv]
        have e2 : eBeta LL S j g0 g0inv (X (l, c) : MvPolynomial (ι × Fin r) R) =
            ∑ a : Fin r, C (g0inv a c) * X (l, a) := by
          simp [eBeta, hS, hv]
        have hx : ∀ b, LaurentPolynomial.C (mul_xx LL S g0 g0inv (l, b)) =
            ∑ a, LaurentPolynomial.C (X (l, a)) * G0iL a b := by
          intro b
          simp [mul_xx, hS, hv, hG0iL, mul_comm]
        have ht : ∀ b, mL (twistMat R r (lastIdx r) 1 b c) = TW 1 b c :=
          fun b => congrFun (congrFun (htw 1) b) c
        have hm : Matrix.vecMul (Matrix.vecMul (fun a => LaurentPolynomial.C (X (l, a))) G0iL) (TW 1) =
            Matrix.vecMul (fun a => LaurentPolynomial.C (X (l, a)))
              (mul_Dg _ r 1 * G0iL) := by
          rw [hTW, Matrix.vecMul_vecMul, mul_assoc G0L, ← mul_assoc G0iL, hii, one_mul]
        have hm' := congrFun hm c
        simp only [Matrix.vecMul, dotProduct, mul_Dg, Matrix.diagonal_mul] at hm'
        rw [e1, e2]
        simp only [map_sum, map_mul, coe_eval₂Hom, eval₂_C, eval₂_X, mul_dl, hx]
        have ht' : ∀ b, (AddMonoidAlgebra.mapRingHom ℤ
            (mul_sp ((C : k1 →+* MvPolynomial (ι × Fin r) k1).comp j) _ _ hK))
            (twistMat R r (lastIdx r) 1 b c) = _ := ht
        simp only [ht']
        simp only [mul_comm (TW 1 _ c)]
        rw [hm']
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a = lastIdx r
        · simp [ha, mul_ew, hS, hv, hG0iL]; ring
        · simp [ha, mul_ew, hG0iL]; ring
      · have hv' : LL.vec l = false := by simpa using hv
        have e1 : twistSub LL S (lastIdx r) (X (l, c) : MvPolynomial (ι × Fin r) R) =
            ∑ b : Fin r, C (twistMat R r (lastIdx r) (-1) c b) * X (l, b) := by
          simp [twistSub, hS, hv']
        have e2 : eBeta LL S j g0 g0inv (X (l, c) : MvPolynomial (ι × Fin r) R) =
            ∑ a : Fin r, C (g0 c a) * X (l, a) := by
          simp [eBeta, hS, hv']
        have hx : ∀ b, LaurentPolynomial.C (mul_xx LL S g0 g0inv (l, b)) =
            ∑ a, G0L b a * LaurentPolynomial.C (X (l, a)) := by
          intro b
          simp [mul_xx, hS, hv', hG0L]
        have ht : ∀ b, mL (twistMat R r (lastIdx r) (-1) c b) = TW (-1) c b :=
          fun b => congrFun (congrFun (htw (-1)) c) b
        have hm : Matrix.mulVec (TW (-1))
            (Matrix.mulVec G0L (fun a => LaurentPolynomial.C (X (l, a)))) =
            Matrix.mulVec (G0L * mul_Dg _ r (-1))
              (fun a => LaurentPolynomial.C (X (l, a))) := by
          rw [hTW, Matrix.mulVec_mulVec, mul_assoc _ G0iL, hii, mul_one]
        have hm' := congrFun hm c
        simp only [Matrix.mulVec, dotProduct, mul_Dg, Matrix.mul_diagonal] at hm'
        rw [e1, e2]
        simp only [map_sum, map_mul, coe_eval₂Hom, eval₂_C, eval₂_X, mul_dl, hx]
        have ht' : ∀ b, (AddMonoidAlgebra.mapRingHom ℤ
            (mul_sp ((C : k1 →+* MvPolynomial (ι × Fin r) k1).comp j) _ _ hK))
            (twistMat R r (lastIdx r) (-1) c b) = _ := ht
        simp only [ht']
        rw [hm']
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a = lastIdx r
        · simp [ha, mul_ew, hS, hv', hG0L]; ring
        · simp [ha, mul_ew, hG0L]
    · have e1 : twistSub LL S (lastIdx r) (X (l, c) : MvPolynomial (ι × Fin r) R) = X (l, c) := by
        simp [twistSub, hS]
      have e2 : eBeta LL S j g0 g0inv (X (l, c) : MvPolynomial (ι × Fin r) R) = X (l, c) := by
        simp [eBeta, hS]
      rw [e1, e2]
      simp [mul_dl, mul_xx, mul_ew, hS]
end Formalism.MainNotions.G.GLWeightTheory
