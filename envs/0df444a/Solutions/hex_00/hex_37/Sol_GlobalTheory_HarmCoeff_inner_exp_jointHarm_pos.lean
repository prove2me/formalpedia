-- Prove2me | solution 1 for GlobalTheory.HarmCoeff.inner_exp_jointHarm_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:46:55.507534+00:00
-- url     : https://prove2.me/submissions/b2ec358e-0af7-4516-8834-1e3cfb2f2ee8

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionPowAnalyticVectorNormLeStatement
import Definitions.hex_c4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembersStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_1a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSpectralPartsAnticommuteStatement
import Definitions.hex_9c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerFockOmegaActionAdjointLinesStatement
import Definitions.hex_c6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeOmActKronBlockDiagonalLeStatement
import Definitions.hex_0f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockLoweringPartEqSubFockOperatorsStatement
import Definitions.hex_73.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosOfPosMulInnerOnJointEigenvectorsStatement
import Definitions.hex_53.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnalyticOnNhdOrbitOfDerivSeqNormEq
import Definitions.hex_14.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerExpJointHarmPos
import Theorems.hex_af.hex_04.Thm_GlobalTheory_HarmCoeff_coeff_eigen
import Theorems.hex_81.hex_0f.Thm_GlobalTheory_HarmCoeff_Jm_mul_Jm
import Theorems.hex_7a.hex_63.Thm_GlobalTheory_HarmCoeff_Jm_ct
import Theorems.hex_22.hex_d2.Thm_GlobalTheory_HarmCoeff_isPC_iff
import Theorems.hex_33.hex_a3.Thm_GlobalTheory_HarmCoeff_isKC_of
import Theorems.hex_d7.hex_8f.Thm_GlobalTheory_HarmCoeff_sub_kron
import Theorems.hex_9f.hex_47.Thm_GlobalTheory_HarmCoeff_neg_kron
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2e.hex_c8.Thm_GlobalTheory_FockAlg_isFockIsometry_of_fockData
import Theorems.hex_57.hex_10.Thm_GlobalTheory_OrbitAnalytic_analyticAt_of_bound
import Theorems.hex_65.hex_c0.Thm_GlobalTheory_OrbitAnalytic_hasDerivAt_orbit
import Theorems.hex_bf.hex_20.Thm_GlobalTheory_T_fockAction_pow_analyticVector_norm_le
import Theorems.hex_ad.hex_c8.Thm_GlobalTheory_T_fockLoweringPart_eq_sub_fockOperators
import Theorems.hex_38.hex_a0.Thm_GlobalTheory_T_fockOperators_lie_representation_commute
import Theorems.hex_1a.hex_dd.Thm_GlobalTheory_T_fock_derived_actions_tensor_members
import Theorems.hex_67.hex_ad.Thm_GlobalTheory_T_hermitian_spectral_projections_anticommute
import Theorems.hex_88.hex_d7.Thm_GlobalTheory_T_inner_fockOmegaAction_adjoint_lines
import Theorems.hex_6e.hex_a7.Thm_GlobalTheory_T_inner_pos_of_pos_on_joint_eigenvectors
import Theorems.hex_fb.hex_dc.Thm_GlobalTheory_T_totalDegree_omAct_kron_blockDiagonal_le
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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.HarmCoeff
open Matrix Kronecker
namespace GlobalTheory.HarmCoeff
theorem _root_.solution : ∀ (p q r s : ℕ) (T0 : GrpData (p * r + q * s) (p * s + q * r)) (T1 : GrpData p q) (T2 : GrpData r s) (F : FockData T0 T1 T2), ∀ Y ∈ pR p q, ∀ P ∈ jointHarm p q r s, P ≠ 0 → (inner ℂ (F.ι P) (F.π (T1.expt Y, 1) (F.ι P))).im = 0 ∧ 0 < (inner ℂ (F.ι P) (F.π (T1.expt Y, 1) (F.ι P))).re := by
  intro p q r s T0 T1 T2 F Y hY P hP hP0
  have hJY : Jm p q * Y = -(Y * Jm p q) := (isPC_iff Y).1 hY.2
  have hJ := Jm_mul_Jm p q
  have hJ2 := Jm_mul_Jm r s
  have hJ' : ∀ Z : Mat p q, Z * Jm p q * Jm p q = Z := fun Z => by
    rw [Matrix.mul_assoc, hJ, Matrix.mul_one]
  have hYh : Y.IsHermitian := by
    have h1 : Yᴴ * Jm p q + Jm p q * Y = 0 := hY.1
    rw [hJY, ← sub_eq_add_neg, sub_eq_zero] at h1
    have := congrArg (· * Jm p q) h1
    simp only [hJ'] at this
    exact this
  obtain ⟨s₀, N, E, hsum, hNE, hEE⟩ := GlobalTheory.T.hermitian_spectral_projections_anticommute _ Y (Jm p q) hYh hJY
  have lie := (GlobalTheory.T.fockOperators_lie_representation_commute p q r s).1
  have adj := GlobalTheory.T.inner_fockOmegaAction_adjoint_lines p q r s F.H F.ι (isFockIsometry_of_fockData F)
  set ω := omAct p q r s with hω
  set J := Jm p q with hJdef
  set J₂ := Jm r s with hJ2def
  have hJh : Jᴴ = J := Jm_ct p q
  have hJ2h : J₂ᴴ = J₂ := Jm_ct r s
  have hYJ : Y * J = -(J * Y) := by rw [hJY, neg_neg]

  let U : ℝ → F.H →L[ℂ] F.H := fun t => F.π (T1.expt (t • Y), 1)
  have hU : ∀ a b, U (a + b) = U a * U b := fun a b => by
    simp only [U, T1.expt_add Y hY.1, ← map_mul, Prod.mk_mul_mk, mul_one]
  let u : ℝ → Pol p q r s →ₗ[ℂ] F.H := fun t => (U t : F.H →ₗ[ℂ] F.H) ∘ₗ F.ι
  have h0 : u 0 = F.ι := by
    refine LinearMap.ext fun x => ?_
    have : ((1 : T1.G), (1 : T2.G)) = 1 := rfl
    simp [u, U, T1.expt_zero, this]
  have hder : ∀ P t, HasDerivAt (fun t => u t P) (u t (ω (Y ⊗ₖ (1 : Mat r s)) P)) t := fun P t =>
    GlobalTheory.OrbitAnalytic.hasDerivAt_orbit U hU _ _
      ((GlobalTheory.T.fock_derived_actions_tensor_members p q r s T0 T1 T2 F).2.1 Y hY.1 P) t
  have han : ∀ P, AnalyticOnNhd ℝ (fun t => u t P) Set.univ := fun P a _ => by
    set Z : Matrix (Ln p q r s) (Ln p q r s) ℂ := Y ⊗ₖ (1 : Mat r s)
    set S : ℝ := 4 * ∑ l, ∑ l', ‖Z l l'‖ with hS
    have hS0 : 0 ≤ S := by positivity
    have := GlobalTheory.OrbitAnalytic.analyticAt_of_bound (fun k t => u t ((ω Z ^ k) P))
      (fun k t => by simpa only [pow_succ', Module.End.mul_apply] using hder ((ω Z ^ k) P) t)
      ((2 : ℝ) ^ ((P.totalDegree : ℝ) / 2 + 1) * ‖F.ι P‖) (S + 1)⁻¹
      (by positivity) (fun k t => ?_) a
    · simpa using this
    have hb := (GlobalTheory.T.fockAction_pow_analyticVector_norm_le p q r s F.H F.ι (isFockIsometry_of_fockData F) Z P.totalDegree k P le_rfl).2
    have e : ‖u t ((ω Z ^ k) P)‖ = ‖F.ι ((ω Z ^ k) P)‖ := F.isom _ _
    rw [e]
    refine hb.trans ?_
    rw [← hS, inv_pow, div_inv_eq_mul]
    calc _ ≤ (S + 1) ^ k * (k.factorial : ℝ) * (2 : ℝ) ^ ((P.totalDegree : ℝ) / 2 + 1) * ‖F.ι P‖ := by
          gcongr; linarith
      _ = _ := by ring

  let L : Mat p q → Matrix (Ln p q r s) (Ln p q r s) ℂ :=
    fun Z => Z ⊗ₖ (1 : Mat r s) - (J * Z) ⊗ₖ J₂
  let W : Submodule ℂ (Pol p q r s) :=
    (⨅ Z : Mat p q, ⨅ _ : J * Z = -(Z * J), LinearMap.ker (ω (L Z))) ⊓
      restrictTotalDegree (Ln p q r s) ℂ P.totalDegree
  have memW : ∀ w, w ∈ W ↔ (∀ Z : Mat p q, J * Z = -(Z * J) → ω (L Z) w = 0) ∧
      w.totalDegree ≤ P.totalDegree := fun w => by
    simp [W, Submodule.mem_iInf, mem_restrictTotalDegree]
  have hfin : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le inf_le_right
  have hPW : P ∈ W := (memW P).2 ⟨fun Z hZ => by
    have hZ' := (isPC_iff Z).2 hZ
    have := GlobalTheory.T.fockLoweringPart_eq_sub_fockOperators p q r s Z hZ' P
    rw [hP.1 Z hZ', smul_zero] at this
    simpa only [L, map_sub, LinearMap.sub_apply] using this, le_rfl⟩
  have aK : ∀ ν x y, inner ℂ (F.ι (ω ((J * E ν) ⊗ₖ J₂) x)) (F.ι y) =
      inner ℂ (F.ι x) (F.ι (ω ((J * E ν) ⊗ₖ J₂) y)) := fun ν x y => by
    rw [adj, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, conjTranspose_mul,
      (hNE ν).2.1.eq, hJh, hJ2h, hJ2, Matrix.one_mul, ← Matrix.mul_assoc, hJ']
  have hNS : ∀ w ∈ W, ∀ ν, ω (N ν ⊗ₖ (1 : Mat r s)) w = ω ((J * N ν) ⊗ₖ J₂) w := fun w hw ν => by
    have := ((memW w).1 hw).1 (N ν) (hNE ν).2.2.2.2.2.2.1
    simpa only [L, map_sub, LinearMap.sub_apply, sub_eq_zero] using this
  have key := GlobalTheory.T.inner_pos_of_pos_on_joint_eigenvectors _ F.H F.ι F.ι_inj W hfin ℝ (fun ν => ω ((J * E ν) ⊗ₖ J₂))
    (fun ν w hw => ?_) aK (fun ν ν' => ?_) (u 1) (fun m y hy hm => ?_) P hPW hP0
  · simpa [u, U] using key
  · obtain ⟨h1, h2⟩ := (memW w).1 hw
    have hE : J * E ν = E ν * J := (hNE ν).2.2.2.2.2.2.2
    refine (memW _).2 ⟨fun Z hZ => ?_, GlobalTheory.T.totalDegree_omAct_kron_blockDiagonal_le p q r s _ (isKC_of _ ?_) _ w h2⟩
    · have hZ' : Z * J = -(J * Z) := by rw [hZ, neg_neg]
      have e : L Z * ((J * E ν) ⊗ₖ J₂) - ((J * E ν) ⊗ₖ J₂) * L Z = L (Z * E ν + E ν * Z) := by
        have e1 : Z * (J * E ν) = -(J * (Z * E ν)) := by
          rw [← Matrix.mul_assoc, hZ', Matrix.neg_mul, Matrix.mul_assoc]
        have e2 : J * Z * (J * E ν) = -(Z * E ν) := by
          rw [Matrix.mul_assoc, e1, Matrix.mul_neg, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
        have e3 : J * E ν * (J * Z) = E ν * Z := by
          rw [hE, ← Matrix.mul_assoc, hJ']
        simp only [L, Matrix.sub_mul, Matrix.mul_sub, ← mul_kronecker_mul, e1, e2, e3, hJ2,
          Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, add_kronecker, neg_kron,
          Matrix.mul_assoc J (E ν) Z]
        abel
      have e' := LinearMap.congr_fun (lie (L Z) ((J * E ν) ⊗ₖ J₂)) w
      rw [e, h1 _ ?_] at e'
      · simp only [LinearMap.sub_apply, Module.End.mul_apply, h1 Z hZ, map_zero, sub_zero] at e'
        exact e'.symm
      · rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hZ, hE,
          Matrix.mul_assoc (E ν), hZ, Matrix.mul_assoc Z (E ν), ← hE]
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, neg_add]
    · rw [← hJdef, Matrix.mul_assoc, ← hE]
  · have e1 : ∀ a b, J * E a * (J * E b) = E a * E b := fun a b => by
      rw [(hNE a).2.2.2.2.2.2.2, ← Matrix.mul_assoc, hJ']
    rw [← sub_eq_zero, ← lie, ← mul_kronecker_mul, ← mul_kronecker_mul, e1, e1, hEE, sub_self,
      map_zero]
  · refine Exists.imp (fun c h => ⟨h.1, fun x hx => h.2 x (hNS x hx)⟩) <| coeff_eigen h0 han hder s₀
      (fun ν => ω (N ν ⊗ₖ (1 : Mat r s)))
      (fun ν => ω ((J * N ν) ⊗ₖ J₂)) (fun ν => ω ((J * E ν) ⊗ₖ J₂)) ?_ (fun ν => ?_) (fun ν => ?_)
      (fun ν => ?_) (fun ν x y => ?_) (fun ν x y => ?_) aK y (hNS y hy) m hm
    · have e : Y ⊗ₖ (1 : Mat r s) = ∑ ν ∈ s₀, (ν : ℂ) • N ν ⊗ₖ (1 : Mat r s) := by
        conv_lhs => rw [hsum]
        ext a b
        simp [Matrix.sum_apply, Finset.sum_mul, mul_assoc]
      rw [e, map_sum]
      simp only [map_smul]
    · rw [← sub_eq_zero, ← lie, ← mul_kronecker_mul, ← mul_kronecker_mul, (hNE ν).2.2.1,
        (hNE ν).2.2.2.1, sub_self, map_zero]
    · rw [← lie, ← mul_kronecker_mul, ← mul_kronecker_mul, ← map_smul, Matrix.one_mul,
        Matrix.mul_one, ← sub_kron, ← smul_kronecker, ← Matrix.mul_assoc, hYJ, Matrix.neg_mul,
        Matrix.mul_assoc, Matrix.mul_assoc, (hNE ν).2.2.1, (hNE ν).2.2.2.1, Matrix.mul_smul]
      congr 2
      module
    · rw [← lie, ← mul_kronecker_mul, ← mul_kronecker_mul, ← map_smul, Matrix.one_mul,
        Matrix.mul_one, ← sub_kron, ← smul_kronecker, ← Matrix.mul_assoc, hYJ, Matrix.neg_mul,
        Matrix.mul_assoc, Matrix.mul_assoc, (hNE ν).2.2.2.2.1, (hNE ν).2.2.2.2.2.1, Matrix.mul_smul]
      congr 2
      module
    · rw [adj, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
        (hNE ν).1.eq, conjTranspose_one, Matrix.mul_one, hJ2, (hNE ν).2.2.2.2.2.2.1,
        Matrix.neg_mul, hJ', neg_kron, map_neg, LinearMap.neg_apply, map_neg, inner_neg_right]
    · rw [adj, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, conjTranspose_mul,
        (hNE ν).1.eq, hJh, hJ2h, hJ2, Matrix.one_mul, ← Matrix.mul_assoc, hJ']
end GlobalTheory.HarmCoeff
