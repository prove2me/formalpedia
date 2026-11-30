-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.hasDerivAt_exp_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:50:12.705197+00:00
-- url     : https://prove2.me/submissions/18fe4799-7257-4b92-954e-14da5907a11e

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_ab.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HasDerivAtMexpCommAddBracket
import Theorems.hex_01.hex_d0.Thm_ReciprocityTheory_ChartRestriction_DS_hasDerivAt_mexp_comm_add_bracket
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
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
section Banach
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
end Banach
section Operator
end Operator
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
private theorem hasDerivAt_exp_conj_diag (U U' : Matrix (Fin n) (Fin n) ℂ) (h1 : U * U' = 1) (h2 : U' * U = 1)
    (x : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp
        ((2 : ℂ) • (U * diagonal (fun i => (x i : ℂ)) * U') + (s : ℂ) • W))
      (NormedSpace.exp (U * diagonal (fun i => (x i : ℂ)) * U') *
        (U * Matrix.of (fun i j => ((shc (x i - x j) : ℝ) : ℂ) * (U' * W * U) i j) * U') *
        NormedSpace.exp (U * diagonal (fun i => (x i : ℂ)) * U')) 0 := by
  classical
  set D : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => (x i : ℂ)) with hD
  set W' := U' * W * U with hW'
  set A : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => (2 * x i : ℂ)) with hA
  set V : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun i j => if x i = x j then W' i j else 0) with hV
  set Xm : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of (fun i j => if x i = x j then 0 else W' i j / (2 * (x j : ℂ) - 2 * x i)) with hXm
  have hcomm : Commute A V := by
    show A * V = V * A
    ext i j
    simp only [hA, hV, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
    by_cases h : x i = x j
    · simp only [h, if_true]
      ring
    · simp only [h, if_false, mul_zero, zero_mul]
  have hsplit : V + (Xm * A - A * Xm) = W' := by
    ext i j
    simp only [hA, hV, hXm, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.of_apply]
    split_ifs with h
    · simp
    · have h' : (2 * (x j : ℂ) - 2 * x i) ≠ 0 := by
        intro h0
        apply h
        have : ((x i : ℝ) : ℂ) = x j := by linear_combination -h0 / 2
        exact_mod_cast this
      calc _ = W' i j / (2 * (x j : ℂ) - 2 * x i) * (2 * x j - 2 * x i) := by ring
        _ = W' i j := div_mul_cancel₀ _ h'
  have hder := hasDerivAt_mexp_comm_add_bracket A V Xm hcomm
  rw [hsplit] at hder
  have hexpA : NormedSpace.exp A = diagonal (fun i => Complex.exp (2 * x i)) := by
    rw [hA, Matrix.exp_diagonal]
    rw [Pi.exp_def]
    congr 1
    funext i
    exact (congrFun Complex.exp_eq_exp_ℂ _).symm
  have hexpD : NormedSpace.exp D = diagonal (fun i => Complex.exp (x i)) := by
    rw [hD, Matrix.exp_diagonal]
    rw [Pi.exp_def]
    congr 1
    funext i
    exact (congrFun Complex.exp_eq_exp_ℂ _).symm
  have hval : NormedSpace.exp A * V + (Xm * NormedSpace.exp A - NormedSpace.exp A * Xm) =
      NormedSpace.exp D * Matrix.of (fun i j => ((shc (x i - x j) : ℝ) : ℂ) * W' i j) *
        NormedSpace.exp D := by
    rw [hexpA, hexpD]
    ext i j
    simp only [hV, hXm, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.of_apply]
    by_cases h : x i = x j
    · simp only [h, if_true, sub_self, shc, if_true, Complex.ofReal_one, mul_zero, zero_mul,
        sub_zero, add_zero, one_mul]
      rw [show (2 * (x j : ℂ)) = x j + x j by ring, Complex.exp_add]
      ring
    · simp only [h, if_false, mul_zero, zero_add]
      have hne : x i - x j ≠ 0 := sub_ne_zero.mpr h
      have hreal : (Real.exp (2 * x j) - Real.exp (2 * x i)) / (2 * x j - 2 * x i) =
          Real.exp (x i) * Real.exp (x j) * (Real.sinh (x i - x j) / (x i - x j)) := by
        have h3 : (2 * x j - 2 * x i) ≠ 0 := by
          intro h0
          apply hne
          linarith
        have ei := Real.exp_pos (x i)
        have ej := Real.exp_pos (x j)
        rw [Real.sinh_eq, Real.exp_neg, Real.exp_sub, two_mul, two_mul, Real.exp_add, Real.exp_add]
        field_simp
        ring
      unfold shc
      rw [if_neg hne]
      have hC := congrArg (fun r : ℝ => (r : ℂ)) hreal
      push_cast at hC
      push_cast
      calc _ = W' i j * ((Complex.exp (2 * (x j : ℂ)) - Complex.exp (2 * (x i : ℂ))) /
            (2 * (x j : ℂ) - 2 * x i)) := by ring
        _ = _ := by
          rw [hC]
          ring
  rw [hval] at hder

  have hunit : IsUnit U := ⟨⟨U, U', h1, h2⟩, rfl⟩
  have hconjExp : ∀ M : Matrix (Fin n) (Fin n) ℂ, NormedSpace.exp (U * M * U') = U * NormedSpace.exp M * U' :=
    fun M => Matrix.exp_units_conj ⟨U, U', h1, h2⟩ M
  have hfun : (fun s : ℝ => NormedSpace.exp ((2 : ℂ) • (U * D * U') + (s : ℂ) • W)) =
      fun s : ℝ => U * NormedSpace.exp (A + s • W') * U' := by
    funext s
    rw [← hconjExp]
    congr 1
    have hA2 : A = (2 : ℂ) • D := by
      rw [hA, hD]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]
    rw [hA2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← Complex.coe_smul,
      Matrix.mul_smul, Matrix.smul_mul, hW']
    congr 1
    rw [show U * (U' * W * U) * U' = (U * U') * W * (U * U') by simp only [Matrix.mul_assoc], h1,
      Matrix.one_mul, Matrix.mul_one]
  have hD2 : U * D * U' = U * diagonal (fun i => (x i : ℂ)) * U' := rfl
  rw [← hD2, hfun]
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun M => U * M * U'
      map_add' := fun a b => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c a => by
        simp only [RingHom.id_apply]
        rw [Matrix.mul_smul, Matrix.smul_mul] }
  have hL := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hder
  have hL' : HasDerivAt (fun s : ℝ => U * NormedSpace.exp (A + s • W') * U')
      (U * (NormedSpace.exp D * Matrix.of (fun i j => ((shc (x i - x j) : ℝ) : ℂ) * W' i j) *
        NormedSpace.exp D) * U') 0 := hL
  refine hL'.congr_deriv ?_
  rw [hconjExp D]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U' U, h2, Matrix.one_mul, ← Matrix.mul_assoc U' U, h2, Matrix.one_mul]
private theorem pmat_spectral {ε : Fin n → Bool} (y : PCoord ε → ℂ) :
    pmat y = ((pmat_isHermitian y).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i => (pev y i : ℂ)) *
      (((pmat_isHermitian y).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ))ᴴ := by
  have h := (pmat_isHermitian y).spectral_theorem
  conv_lhs => rw [h]
  first
  | rfl
  | simp [Function.comp_def, Matrix.star_eq_conjTranspose, pev]
end ReciprocityTheory.ChartRestriction.DS
end
end

set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} (y : PCoord ε → ℂ) (W : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((2 : ℂ) • pmat y + (s : ℂ) • W))
      (NormedSpace.exp (pmat y) * shcAd y W * NormedSpace.exp (pmat y)) 0 := by
  set U : Matrix (Fin n) (Fin n) ℂ :=
    ((pmat_isHermitian y).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hUdef
  have hU1 : U * Uᴴ = 1 := by
    have h0 := Matrix.mem_unitaryGroup_iff.mp (pmat_isHermitian y).eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose] at h0
  have hU2 : Uᴴ * U = 1 := by
    have h0 := Matrix.mem_unitaryGroup_iff'.mp (pmat_isHermitian y).eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose] at h0
  have key := hasDerivAt_exp_conj_diag U Uᴴ hU1 hU2 (pev y) W
  rw [← pmat_spectral y] at key
  exact key
end ReciprocityTheory.ChartRestriction.DS
