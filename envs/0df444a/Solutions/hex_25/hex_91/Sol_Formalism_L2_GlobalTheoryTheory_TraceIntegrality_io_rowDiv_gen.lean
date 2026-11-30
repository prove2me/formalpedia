-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.io_rowDiv_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:55:17.979716+00:00
-- url     : https://prove2.me/submissions/5ab68c0e-4421-4682-92af-a8571ec8c785

import Definitions.hex_f8.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDual
import Definitions.hex_2f.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PNabla
import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
import Theorems.hex_c9.hex_fc.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_eval_rowGen_gen
import Theorems.hex_e2.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_eval_C_gen
import Theorems.hex_df.hex_94.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_extM_elemMat
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_2c.hex_80.Thm_Formalism_GradedWeylDivisibility_dualWeylModuleRowDividedPowerStable
import Theorems.hex_e5.hex_c4.Thm_Formalism_GradedWeylDivisibility_dualWeylRowStable
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R] [Infinite R] {n : ℕ} (σ : Fin n → ℕ)
    (io : ↥(dualWeyl R n n σ) →ₗ[R] MvPolynomial (Fin (n + 1) × Fin n) R) (hio2 : RowNat R σ io)
    (a b : Fin n) (k : ℕ) (f : ↥(dualWeyl R n n σ))
    (hk : rowDiv R a b k (f : MvPolynomial (Fin n × Fin n) R) ∈ dualWeyl R n n σ) :
    io ⟨_, hk⟩ = rowDiv R a.castSucc b.castSucc k (io f) := by
  have hmem : ∀ i, rowDiv R a b i (f : MvPolynomial (Fin n × Fin n) R) ∈ dualWeyl R n n σ :=
    fun i => Formalism.GradedWeylDivisibility.dualWeylModuleRowDividedPowerStable R n n σ a b i _ f.2
  set N := (rowGen R a b (f : MvPolynomial (Fin n × Fin n) R)).natDegree +
    (rowGen R a.castSucc b.castSucc (io f)).natDegree + k + 1 with hN
  have h1 : (rowGen R a b (f : MvPolynomial (Fin n × Fin n) R)).natDegree < N := by omega
  have h2 : (rowGen R a.castSucc b.castSucc (io f)).natDegree < N := by omega
  have hk' : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have key : ∀ t : R, ∑ i ∈ Finset.range N, t ^ i • io ⟨_, hmem i⟩ =
      ∑ i ∈ Finset.range N, t ^ i • rowDiv R a.castSucc b.castSucc i (io f) := by
    intro t
    have hrow : rowAct R (elemMat R a b t) (f : MvPolynomial (Fin n × Fin n) R) ∈ dualWeyl R n n σ :=
      Formalism.GradedWeylDivisibility.dualWeylRowStable R n n σ _ _ f.2
    have e := hio2 (elemMat R a b t) f ⟨_, hrow⟩ rfl
    have e2 : rowAct R (elemMat R a.castSucc b.castSucc t) (io f) =
        ∑ i ∈ Finset.range N, C (t ^ i) * (rowGen R a.castSucc b.castSucc (io f)).coeff i := by
      rw [← eval_rowGen_gen, eval_C_gen R _ N h2]
    rw [extM_elemMat, e2] at e
    have hsub : (⟨_, hrow⟩ : ↥(dualWeyl R n n σ)) = ∑ i ∈ Finset.range N, t ^ i • ⟨_, hmem i⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      rw [← eval_rowGen_gen, eval_C_gen R _ N h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_C_mul]
      rfl
    rw [hsub, map_sum] at e
    simp only [map_smul] at e
    rw [e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_C_mul]
    rfl
  ext m
  set P : Polynomial R := ∑ i ∈ Finset.range N, Polynomial.monomial i (coeff m (io ⟨_, hmem i⟩)) with hP
  set Q : Polynomial R := ∑ i ∈ Finset.range N,
    Polynomial.monomial i (coeff m (rowDiv R a.castSucc b.castSucc i (io f))) with hQ
  have hPQ : P = Q := by
    apply Polynomial.funext
    intro t
    simp only [hP, hQ, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    have := congrArg (coeff m) (key t)
    simp only [coeff_sum, coeff_smul, smul_eq_mul] at this
    simpa [mul_comm] using this
  have := congrArg (fun p => Polynomial.coeff p k) hPQ
  simp only [hP, hQ, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_pos hk'] at this
  exact this
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
