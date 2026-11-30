-- Prove2me | solution 1 for GlobalTheory.LowDet.det_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:07:52.147766+00:00
-- url     : https://prove2.me/submissions/879d31c1-a08f-4faa-8ec3-7859c0937ee1

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_75.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetNeZeroOfLowestFormNeZeroPresentation
import Theorems.hex_f3.hex_d8.Thm_GlobalTheory_LowDet_det_add_smul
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
open Matrix GlobalTheory.NewPrime
open GlobalTheory GlobalTheory.LowDet
variable {B m μ : Type} [CommRing B] [Fintype m] [DecidableEq m] [Fintype μ] [DecidableEq μ]
namespace GlobalTheory.LowDet
theorem _root_.solution (x y : B) (hx : x * x = 0) (hy : y ^ Fintype.card μ = 0) (D : Matrix m (m ⊕ μ) B)
    (w : Matrix μ (m ⊕ μ) B) :
    (fromRows D (y • fromCols 0 1 + x • w)).det = x * y ^ (Fintype.card μ - 1) *
      ∑ j, ((fromRows D (fromCols 0 1)).updateRow (Sum.inr j) (w j)).det := by
  classical
  set E := fromRows D (fromCols (0 : Matrix μ m B) (1 : Matrix μ μ B)) with hE
  set ν : m ⊕ μ → B := Sum.elim (fun _ => 1) (fun _ => y) with hν
  have hsplit : fromRows D (y • fromCols (0 : Matrix μ m B) 1 + x • w) =
      fromRows D (y • fromCols (0 : Matrix μ m B) 1) + x • fromRows (0 : Matrix m (m ⊕ μ) B) w := by
    ext (i | i) c <;> simp
  have hM : fromRows D (y • fromCols (0 : Matrix μ m B) 1) = of fun i c => ν i * E i c := by
    ext (i | i) c <;> simp [hν, hE]
  have hprod : ∏ i, ν i = y ^ Fintype.card μ := by
    simp [hν, Fintype.prod_sum_type]
  have h0 : ∀ b : m, ((of fun i c => ν i * E i c).updateRow (Sum.inl b)
      ((fromRows (0 : Matrix m (m ⊕ μ) B) w) (Sum.inl b))).det = 0 := by
    intro b
    apply Matrix.det_eq_zero_of_row_eq_zero (Sum.inl b)
    intro c
    simp
  have h1 : ∀ j : μ, ((of fun i c => ν i * E i c).updateRow (Sum.inr j)
      ((fromRows (0 : Matrix m (m ⊕ μ) B) w) (Sum.inr j))).det =
      y ^ (Fintype.card μ - 1) * (E.updateRow (Sum.inr j) (w j)).det := by
    intro j
    have e : (of fun i c => ν i * E i c).updateRow (Sum.inr j)
        ((fromRows (0 : Matrix m (m ⊕ μ) B) w) (Sum.inr j)) =
        of fun i c => Function.update ν (Sum.inr j) 1 i * (E.updateRow (Sum.inr j) (w j)) i c := by
      ext i c
      by_cases hi : i = Sum.inr j
      · subst hi; simp
      · simp [Matrix.updateRow_ne hi, Function.update_of_ne hi]
    rw [e, Matrix.det_mul_column]
    congr 1
    rw [Fintype.prod_sum_type]
    simp only [hν, Function.update_apply, reduceCtorEq, if_false, Sum.elim_inl, Sum.elim_inr,
      Finset.prod_const_one, one_mul, Sum.inr.injEq]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    simp [Finset.filter_ne', Finset.card_erase_of_mem]
  rw [hsplit, det_add_smul _ _ x hx, hM, Matrix.det_mul_column, hprod, hy, zero_mul, zero_add,
    Fintype.sum_sum_type, Finset.sum_congr rfl (fun b _ => h0 b), Finset.sum_const_zero, zero_add,
    Finset.sum_congr rfl (fun j _ => h1 j), ← Finset.mul_sum]
  ring
end GlobalTheory.LowDet
