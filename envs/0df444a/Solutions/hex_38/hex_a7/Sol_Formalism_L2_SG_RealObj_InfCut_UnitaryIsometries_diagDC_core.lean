-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.diagDC_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:45:45.916292+00:00
-- url     : https://prove2.me/submissions/4dbd8274-957f-4368-9e05-1111d3dd1bdb

import Mathlib
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_00.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianZZEqNeg
import Theorems.hex_ec.hex_db.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_witt_of_gram__3f7a65dddc3f
import Theorems.hex_66.hex_c0.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_zero_left
import Theorems.hex_ce.hex_2a.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_isIsom_uMat
import Theorems.hex_9b.hex_8d.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_famSc_castSucc
import Theorems.hex_29.hex_d0.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_famSc_last__852af07d0f0b
import Theorems.hex_c1.hex_e4.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_famSc
import Theorems.hex_68.hex_67.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_normSq_last_gt
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_6b.hex_2e.Thm_Formalism_FourierDecayAlt_P_S6x6_conj_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ComplexConjugate
namespace Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
section Core
variable {n r : ℕ} (ε : Fin n → Bool)
private theorem hJ_eq_conj_hJ_swap (x y : Fin n → ℂ) : hJ ε x y = conj (hJ ε y x) := by
  simp only [hJ, Formalism.REAL.Jm, Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, map_sum, map_mul,
    Complex.star_def, Complex.conj_conj]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ε i <;> simp [h] <;> ring
end Core
section Glob
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
end Glob
end Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
end
end

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n r : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
theorem _root_.solution (sc : ℝ) (e : Fin r → Fin n → ℂ) (z z' : Fin n → ℂ) (T T' : ℝ)
    (hee : ∀ a b, hJ ε (e a) (e b) = 0) (hez : ∀ a, hJ ε (e a) z = 0) (hez' : ∀ a, hJ ε (e a) z' = 0)
    (hzz : hJ ε z z = -(T : ℂ)) (hzz' : hJ ε z' z' = -(T' : ℂ))
    (c : Fin (r + 1) → ℂ) (hc : ∀ l, c l ≠ 0) (hG : 0 < Gv T T' (Matrix.diagonal c))
    (g g' : Formalism.REAL.UJ ε)
    (h1 : Zhat ε (famSc sc e z) (famSc sc e z') (Formalism.MainNotions.S.uMat g) = Matrix.diagonal c)
    (h2 : Zhat ε (famSc sc e z) (famSc sc e z') (Formalism.MainNotions.S.uMat g') = Matrix.diagonal c) :
    ∃ s : Formalism.REAL.UJ ε, (∀ a, Formalism.MainNotions.S.uMat s *ᵥ e a = e a) ∧ Formalism.MainNotions.S.uMat s *ᵥ z = z ∧
      ∀ b, Formalism.MainNotions.S.uMat s *ᵥ (Formalism.MainNotions.S.uMat g *ᵥ famSc sc e z' b) = Formalism.MainNotions.S.uMat g' *ᵥ famSc sc e z' b := by
  have hlt := normSq_last_gt T T' c hG
  obtain ⟨α, hα⟩ : ∃ α : Fin (r + 1) → ℂ, ∀ i, α i = if i = Fin.last r then -(T : ℂ) else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin (r + 1) → ℂ, ∀ i, γ i = if i = Fin.last r then -(T' : ℂ) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hdiag : ∀ (U : ℂ) (δ : Fin (r + 1) → ℂ), (∀ i, δ i = if i = Fin.last r then -U else 0) →
      ∀ a b : Fin (r + 1), (if a = Fin.last r ∧ b = Fin.last r then -U else 0) = Matrix.diagonal δ a b := by
    intro U δ hδ a b
    rw [Matrix.diagonal_apply, hδ]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab, if_neg (fun h => hab (h.1.trans h.2.symm))]
  have hA : ∀ a b, hJ ε (famSc sc e z a) (famSc sc e z b) = Matrix.diagonal α a b := fun a b => by
    rw [hJ_famSc ε sc e z (T : ℂ) hee hez hzz a b]
    exact hdiag _ α hα a b
  have hC : ∀ a b, hJ ε (Formalism.MainNotions.S.uMat g *ᵥ famSc sc e z' a) (Formalism.MainNotions.S.uMat g *ᵥ famSc sc e z' b) =
      Matrix.diagonal γ a b := fun a b => by
    rw [isIsom_uMat ε g (famSc sc e z' a) (famSc sc e z' b), hJ_famSc ε sc e z' (T' : ℂ) hee hez' hzz' a b]
    exact hdiag _ γ hγ a b
  have hB : ∀ g0 : Formalism.REAL.UJ ε, Zhat ε (famSc sc e z) (famSc sc e z') (Formalism.MainNotions.S.uMat g0) = Matrix.diagonal c →
      ∀ a b, hJ ε (famSc sc e z a) (Formalism.MainNotions.S.uMat g0 *ᵥ famSc sc e z' b) = Matrix.diagonal c a b :=
    fun g0 h a b => congrFun (congrFun h a) b
  have hBt : ∀ a b, hJ ε (Formalism.MainNotions.S.uMat g *ᵥ famSc sc e z' a) (famSc sc e z b) =
      Matrix.diagonal (fun i => conj (c i)) a b := fun a b => by
    rw [hJ_eq_conj_hJ_swap ε, hB g h1 b a, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]

  have hcc : ∀ i, c i * conj (c i) = (‖c i‖ : ℂ) ^ 2 := fun i => by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    norm_cast
  have hΔ : ∀ i, α i * γ i - c i * conj (c i) ≠ 0 := by
    intro i
    rw [hcc, hα, hγ]
    by_cases hi : i = Fin.last r
    · rw [if_pos hi, if_pos hi, hi]
      intro h0
      have h1' : ((T * T' - ‖c (Fin.last r)‖ ^ 2 : ℝ) : ℂ) = 0 := by
        push_cast
        linear_combination h0
      have := Complex.ofReal_eq_zero.mp h1'
      linarith
    · rw [if_neg hi, if_neg hi, zero_mul, zero_sub, neg_ne_zero]
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hc i)))
  have hΔi : ∀ i, (α i * γ i - c i * conj (c i)) * (α i * γ i - c i * conj (c i))⁻¹ = 1 :=
    fun i => mul_inv_cancel₀ (hΔ i)
  have hinv : Matrix.fromBlocks (Matrix.diagonal α) (Matrix.diagonal c) (Matrix.diagonal fun i => conj (c i))
      (Matrix.diagonal γ) *
      Matrix.fromBlocks (Matrix.diagonal fun i => γ i * (α i * γ i - c i * conj (c i))⁻¹)
        (Matrix.diagonal fun i => -c i * (α i * γ i - c i * conj (c i))⁻¹)
        (Matrix.diagonal fun i => -conj (c i) * (α i * γ i - c i * conj (c i))⁻¹)
        (Matrix.diagonal fun i => α i * (α i * γ i - c i * conj (c i))⁻¹) = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
    rw [← Matrix.fromBlocks_one, ← Matrix.diagonal_one, ← Matrix.diagonal_zero]
    congr 1 <;> congr 1 <;> funext i
    · linear_combination hΔi i
    · ring
    · ring
    · linear_combination hΔi i
  let x : Fin (r + 1) ⊕ Fin (r + 1) → Fin n → ℂ :=
    Sum.elim (famSc sc e z) (fun b => Formalism.MainNotions.S.uMat g *ᵥ famSc sc e z' b)
  let y : Fin (r + 1) ⊕ Fin (r + 1) → Fin n → ℂ :=
    Sum.elim (famSc sc e z) (fun b => Formalism.MainNotions.S.uMat g' *ᵥ famSc sc e z' b)
  have hM : (Matrix.of fun i j => hJ ε (x i) (x j)) = Matrix.fromBlocks (Matrix.diagonal α) (Matrix.diagonal c)
      (Matrix.diagonal fun i => conj (c i)) (Matrix.diagonal γ) := by
    ext i j
    rcases i with a | a <;> rcases j with b | b
    · exact hA a b
    · exact hB g h1 a b
    · exact hBt a b
    · exact hC a b
  have hdet : (Matrix.of fun i j => hJ ε (x i) (x j)).det ≠ 0 := by
    rw [hM]
    exact Matrix.det_ne_zero_of_right_inverse hinv
  have hGram : ∀ i j, hJ ε (x i) (x j) = hJ ε (y i) (y j) := by
    intro i j
    rcases i with a | a <;> rcases j with b | b
    · rfl
    · show hJ ε (famSc sc e z a) (Formalism.MainNotions.S.uMat g *ᵥ famSc sc e z' b) =
        hJ ε (famSc sc e z a) (Formalism.MainNotions.S.uMat g' *ᵥ famSc sc e z' b)
      rw [hB g h1, hB g' h2]
    · show hJ ε (Formalism.MainNotions.S.uMat g *ᵥ famSc sc e z' a) (famSc sc e z b) =
        hJ ε (Formalism.MainNotions.S.uMat g' *ᵥ famSc sc e z' a) (famSc sc e z b)
      rw [hJ_eq_conj_hJ_swap ε (Formalism.MainNotions.S.uMat g *ᵥ _), hB g h1, hJ_eq_conj_hJ_swap ε (Formalism.MainNotions.S.uMat g' *ᵥ _), hB g' h2]
    · show hJ ε (Formalism.MainNotions.S.uMat g *ᵥ famSc sc e z' a) (Formalism.MainNotions.S.uMat g *ᵥ famSc sc e z' b) =
        hJ ε (Formalism.MainNotions.S.uMat g' *ᵥ famSc sc e z' a) (Formalism.MainNotions.S.uMat g' *ᵥ famSc sc e z' b)
      rw [isIsom_uMat ε g, isIsom_uMat ε g']
  obtain ⟨s, hs⟩ := witt_of_gram' ε x y hGram hdet
  refine ⟨s, fun a => ?_, ?_, fun b => hs (.inr b)⟩
  · have hs0 : ((sc : ℂ) ^ (r - a.1))⁻¹ ≠ 0 := by
      intro h0
      have h5 := hB g h1 a.castSucc a.castSucc
      rw [Matrix.diagonal_apply_eq, famSc_castSucc, h0, zero_smul, hJ_zero_left] at h5
      exact hc _ h5.symm
    have h4 : Formalism.MainNotions.S.uMat s *ᵥ famSc sc e z a.castSucc = famSc sc e z a.castSucc := hs (.inl a.castSucc)
    rw [famSc_castSucc, Matrix.mulVec_smul] at h4
    exact smul_right_injective _ hs0 h4
  · have h4 : Formalism.MainNotions.S.uMat s *ᵥ famSc sc e z (Fin.last r) = famSc sc e z (Fin.last r) := hs (.inl (Fin.last r))
    rwa [famSc_last'] at h4
end Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
