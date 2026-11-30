-- Prove2me | solution 1 for GlobalTheory.Dec.FormF.Eab_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:37:27.686988+00:00
-- url     : https://prove2.me/submissions/eff93a80-3ecb-440a-ae1b-52ab8001933d

import Mathlib
import Definitions.hex_5f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScalarOfMultOne
import Definitions.hex_b5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothAddSmul
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_0e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceTransposePow
import Theorems.hex_21.hex_53.Thm_GlobalTheory_Dec_FormF_Rd_neg
import Theorems.hex_a2.hex_dd.Thm_GlobalTheory_Dec_FormF_Rd_conj
import Theorems.hex_7b.hex_9d.Thm_GlobalTheory_Dec_FormF_Jm_single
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


section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace GlobalTheory.Dec.FormF
variable {n : ℕ}
private lemma rd_smul_sign_eq_mul (Y : Matrix (Fin n) (Fin n) ℂ) (f : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (g : Matrix (Fin n) (Fin n) ℂ) (r : ℝ) (hr : r = 1 ∨ r = -1) :
    Rd ((r : ℂ) • Y) f g = r * Rd Y f g := by
  rcases hr with rfl | rfl
  · simp
  · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, Rd_neg]
    ring
private lemma map_star_cpart_single_eq_neg_sgn_smul_swap (ε : Fin n → Bool) (a b : Fin n) :
    (Formalism.REAL.cpart1 ε (Matrix.single a b 1)).map star =
              ((-Formalism.REAL.sgn ε a b : ℝ) : ℂ) • Formalism.REAL.cpart1 ε (Matrix.single b a 1) ∧
      (Formalism.REAL.cpart2 ε (Matrix.single a b 1)).map star =
        ((-Formalism.REAL.sgn ε a b : ℝ) : ℂ) • Formalism.REAL.cpart2 ε (Matrix.single b a 1) := by
  simp only [Formalism.REAL.cpart1, Formalism.REAL.cpart2, Jm_single]
  have hs : Formalism.REAL.sgn ε b a = Formalism.REAL.sgn ε a b := by
    simp only [Formalism.REAL.sgn, eq_comm]
  rw [hs]
  by_cases hab : ε a = ε b
  · have h1 : Formalism.REAL.sgn ε a b = 1 := by simp [Formalism.REAL.sgn, hab]
    rw [h1]
    constructor <;> ext i j <;>
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply,
        smul_eq_mul] <;> split_ifs <;> simp
  · have h1 : Formalism.REAL.sgn ε a b = -1 := by simp [Formalism.REAL.sgn, hab]
    rw [h1]
    constructor <;> ext i j <;>
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply,
        smul_eq_mul] <;> split_ifs <;> simp
end GlobalTheory.Dec.FormF
end
end

set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.FormF
variable {n : ℕ}
namespace GlobalTheory.Dec.FormF
theorem _root_.solution (ε : Fin n → Bool) (a b : Fin n) (f : Matrix (Fin n) (Fin n) ℂ → ℂ) (c : ℂ) (g : Matrix (Fin n) (Fin n) ℂ) :
    Eab ε a b (fun x => c * f (x.map star)) g =
      -((Formalism.REAL.sgn ε a b : ℝ) : ℂ) * c * Eab ε b a f (g.map star) := by
  obtain ⟨h1, h2⟩ := map_star_cpart_single_eq_neg_sgn_smul_swap ε a b
  have hr : (-Formalism.REAL.sgn ε a b) = 1 ∨ (-Formalism.REAL.sgn ε a b) = -1 := by
    unfold Formalism.REAL.sgn
    split_ifs <;> norm_num
  simp only [Formalism.REAL.Eab, Formalism.REAL.Ec, Rd_conj, h1, h2, rd_smul_sign_eq_mul _ _ _ _ hr]
  push_cast
  ring
end GlobalTheory.Dec.FormF
