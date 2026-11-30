-- Prove2me | solution 1 for GlobalTheory.GelfValSym.amat_swap_semiconj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:53:35.015416+00:00
-- url     : https://prove2.me/submissions/b20c5fdc-ea7f-4503-98d0-40ce958c4732

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_be.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandValuesShift
import Theorems.hex_8f.hex_c9.Thm_GlobalTheory_GelfValSym_rowdiff
import Theorems.hex_14.hex_03.Thm_GlobalTheory_GelfValSym_coldiff
import Theorems.hex_98.hex_40.Thm_GlobalTheory_GelfValSym_amat_sub_swap
import Theorems.hex_f6.hex_2f.Thm_GlobalTheory_GelfValSym_w_vecMul
import Theorems.hex_fb.hex_bd.Thm_GlobalTheory_GelfValSym_w_mulVec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.GelfValSym
namespace GlobalTheory.GelfValSym
theorem _root_.solution {n : ℕ} (l : Fin n → ℂ) (p q : Fin n) (hpq : q.val = p.val + 1)
    (t : ℂ) (ht : t * (l p - l q - 1) = l p - l q) :
    (1 - t • vecMulVec (Pi.single p 1 - Pi.single q 1) (Pi.single p 1 - Pi.single q 1)) * Formalism.REAL.Amat l =
      Formalism.REAL.Amat (l ∘ Equiv.swap p q) *
        (1 - t • vecMulVec (Pi.single p 1 - Pi.single q 1) (Pi.single p 1 - Pi.single q 1)) := by
  have hne : p ≠ q := by intro h; rw [h] at hpq; omega
  rw [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul, mul_vecMulVec]
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  rw [w_vecMul, w_mulVec, rowdiff l p q hpq, coldiff l p q hpq]
  have hd := amat_sub_swap l p q a b
  rw [← sub_eq_zero]
  have key : (if a = b then l a - l (Equiv.swap p q a) else 0) -
      t * ((Pi.single p 1 - Pi.single q 1 : Fin n → ℂ) a *
        (if b = p then l p else if b = q then -1 - l q else 0)) +
      t * ((if a = p then l q + 1 else if a = q then - l p else 0) *
        (Pi.single p 1 - Pi.single q 1 : Fin n → ℂ) b) = 0 := by
    simp only [Pi.sub_apply, Pi.single_apply]
    have hqp : q ≠ p := Ne.symm hne
    by_cases hab : a = b
    · subst hab
      by_cases hap : a = p
      · subst hap; simp [hne]; linear_combination -ht
      · by_cases haq : a = q
        · subst haq; simp [hqp, Equiv.swap_apply_right]; linear_combination ht
        · simp [hap, haq, Equiv.swap_apply_of_ne_of_ne hap haq]
    · by_cases hap : a = p <;> by_cases haq : a = q <;> by_cases hbp : b = p <;> by_cases hbq : b = q <;>
        (try subst hap) <;> (try subst haq) <;> (try subst hbp) <;> (try subst hbq) <;>
        simp_all <;> first | ring | linear_combination ht | linear_combination -ht | linear_combination (2 : ℂ) * ht | linear_combination (-2 : ℂ) * ht
  linear_combination key + hd
end GlobalTheory.GelfValSym
