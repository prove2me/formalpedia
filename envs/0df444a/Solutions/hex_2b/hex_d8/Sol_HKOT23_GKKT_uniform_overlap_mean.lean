-- Prove2me | solution 1 for HKOT23.GKKT.uniform_overlap_mean
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:16:25.838177+00:00
-- url     : https://prove2.me/submissions/fcfaeb8a-d595-454c-9730-fc48ac5898e2

import Definitions.hex_23.hex_d8.Def_HKOT23Verified_Def_HKOT23_TensorHeadTail
import Definitions.hex_01.hex_4f.Def_HKOT23Verified_HKOT23BHHPermutationAlgebra
import Definitions.hex_5a.hex_c3.Def_HKOT23Verified_HKOT23BHHTwoPermutationOverlap
import Definitions.hex_f7.hex_82.Def_HKOT23Verified_HKOT23TensorAlgebra
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_20.hex_df.Thm_HKOT23_GKKT_uniform_pure_expectation
import Theorems.hex_cb.hex_00.Thm_IncoherentPurity_Adaptive_haar_moments
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
open InnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace HKOT23

theorem toEuclideanCLM_vecMulVec {d : ℕ}
    (u v : EuclideanSpace ℂ (Fin d)) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ))
      (Matrix.vecMulVec u.ofLp (star v.ofLp)) = rankOne ℂ u v := by
  ext x i
  change ((Matrix.vecMulVec u.ofLp (star v.ofLp)).mulVec x.ofLp) i =
    ((inner ℂ v x) • u).ofLp i
  simp [Matrix.vecMulVec,Matrix.mulVec,dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
    Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]



set_option backward.isDefEq.respectTransparency false in
theorem trace_vecMulVec_mul {d : ℕ} (u v : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (Matrix.vecMulVec u.ofLp (star v.ofLp)*A) =
      inner ℂ v ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) A u) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.vecMulVec,
    Matrix.of_apply,EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec,dotProduct,Pi.star_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end HKOT23

end
section
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT

theorem pureDensity_trace {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) (hz : ‖z‖=1) :
    Matrix.trace (Matrix.vecMulVec z.ofLp (star z.ofLp))=1 := by
  rw [Matrix.trace_vecMulVec]
  change inner ℂ z z=1
  rw [inner_self_eq_norm_sq_to_K,hz]
  norm_num







theorem pureDensity_pair_trace {d : ℕ} (v z : EuclideanSpace ℂ (Fin d)) :
    Matrix.trace (Matrix.vecMulVec v.ofLp (star v.ofLp)*
      Matrix.vecMulVec z.ofLp (star z.ofLp))=(Complex.normSq (inner ℂ z v):ℂ) := by
  rw [HKOT23.trace_vecMulVec_mul,HKOT23.toEuclideanCLM_vecMulVec,
    InnerProductSpace.rankOne_apply,inner_smul_right,← inner_conj_symm v z,Complex.mul_conj]



end HKOT23.GKKT

end
section
set_option autoImplicit false
open MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (outer tensorPower pureHaar HaarBasis permutationOp)



theorem integral_trace_pairing {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (M : Ω → Matrix I I ℂ) (hM : ∀ i j, Integrable (fun x => M x i j) μ)
    (C : Matrix I I ℂ) :
    (∫ x, Matrix.trace (M x*C) ∂μ)=
      Matrix.trace ((Matrix.of fun i j => ∫ x, M x i j ∂μ)*C) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.of_apply]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (hM i j).mul_const (C j i)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (hM i j).mul_const (C j i))]
  apply Finset.sum_congr rfl
  intro j _
  exact integral_mul_const _ _





end HKOT23.GKKT

end
section
set_option autoImplicit false
open scoped ComplexOrder

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (tensorPower)



theorem tensorPower_trace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (r : ℕ) :
    Matrix.trace (tensorPower A r)=(Matrix.trace A)^r := by
  classical
  exact (Fintype.sum_pow (fun i => A i i) r).symm





end HKOT23.GKKT

end
section
set_option autoImplicit false
open scoped ComplexOrder

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (tensorPower)

theorem trace_submatrix_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (A : Matrix J J ℂ) : Matrix.trace (A.submatrix e e)=Matrix.trace A :=
  e.sum_comp (fun i => A i i)

theorem tensorHeadTail_trace {d : ℕ} (rho B : Matrix (Fin d) (Fin d) ℂ) (p : ℕ) :
    Matrix.trace (tensorHeadTail rho B p)=Matrix.trace rho*(Matrix.trace B)^p := by
  rw [tensorHeadTail,trace_submatrix_equiv]
  erw [Matrix.trace_kronecker]
  rw [tensorPower_trace]



theorem tensorPower_succ_head {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (p : ℕ) :
    tensorPower A (p+1)=tensorHeadTail A A p := by
  ext i j
  simp [tensorPower,tensorHeadTail,Fin.consEquiv,Fin.prod_univ_succ,Fin.tail]

theorem tensorHeadTail_mul {d : ℕ} (rho B sigma C : Matrix (Fin d) (Fin d) ℂ) (p : ℕ) :
    tensorHeadTail rho B p*tensorHeadTail sigma C p=tensorHeadTail (rho*sigma) (B*C) p := by
  unfold tensorHeadTail
  dsimp only
  rw [Matrix.submatrix_mul_equiv]
  erw [← Matrix.mul_kronecker_mul]
  rw [← tensorPower_mul]
  rfl

theorem tensor_trace_pairing {d : ℕ} (A rho B : Matrix (Fin d) (Fin d) ℂ) (p : ℕ) :
    Matrix.trace (tensorPower A (p+1)*tensorHeadTail rho B p)=
      Matrix.trace (A*rho)*(Matrix.trace (A*B))^p := by
  rw [tensorPower_succ_head,tensorHeadTail_mul,tensorHeadTail_trace]

end HKOT23.GKKT

end
section
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis pureHaar uniformLaw outer tensorPower permutationOp)



theorem permutation_sum_two (d : ℕ) :
    (∑ π : Equiv.Perm (Fin 2),permutationOp d 2 π)=1+permutationOp d 2 (Equiv.swap 0 1) := by
  classical
  have hne : Equiv.swap (0:Fin 2) 1 ≠ (1:Equiv.Perm (Fin 2)) := by
    intro h
    have he := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) h
    norm_num at he
  have hs : Finset.univ.erase (1:Equiv.Perm (Fin 2))={Equiv.swap 0 1} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [hne]
    · simp [Finset.card_erase_of_mem,Finset.mem_univ,Fintype.card_perm]
  have he := Finset.sum_erase_add Finset.univ (fun π : Equiv.Perm (Fin 2) => permutationOp d 2 π)
    (Finset.mem_univ (1:Equiv.Perm (Fin 2)))
  rw [hs,Finset.sum_singleton,BHH.permutationOp_one] at he
  exact he.symm.trans (add_comm _ _)

theorem trace_swap_headTail_one {d : ℕ} (rho B : Matrix (Fin d) (Fin d) ℂ) :
    (permutationOp d 2 (Equiv.swap 0 1)*tensorHeadTail rho B 1).trace=(rho*B).trace := by
  classical
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,permutationOp,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have he (w : Fin 2 → Fin d) :
      tensorHeadTail rho B 1 w (w ∘ (Equiv.swap (0:Fin 2) 1).symm)=
        rho (w 0) (w 1)*B (w 1) (w 0) := by
    simp [tensorHeadTail,Matrix.kronecker,Matrix.kroneckerMap_apply,tensorPower,
      Fin.consEquiv,Fin.tail,Function.comp_def]
  simp_rw [he]
  have hh := Equiv.sum_comp (BHH.twoWordEquiv d)
    (fun p : Fin d × Fin d => rho p.1 p.2*B p.2 p.1)
  change (∑ w : Fin 2 → Fin d,rho (w 0) (w 1)*B (w 1) (w 0)) = _ at hh
  simpa only [Fintype.sum_prod_type] using hh

theorem pure_haar_pair_trace {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u z : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (hz : ‖z‖=1) :
    (∫ v, (outer v*Matrix.vecMulVec u.ofLp (star u.ofLp)).trace*
      (outer v*Matrix.vecMulVec z.ofLp (star z.ofLp)).trace ∂pureHaar H)=
      (1/((d:ℝ)*((d:ℝ)+1))) • (1+(Complex.normSq (inner ℂ z u):ℂ)) := by
  let rho := Matrix.vecMulVec u.ofLp (star u.ofLp)
  let B := Matrix.vecMulVec z.ofLp (star z.ofLp)
  have hm := IncoherentPurity.Adaptive.haar_moments hd H 2
  calc
    _ = ∫ v,(tensorPower (outer v) 2*tensorHeadTail rho B 1).trace ∂pureHaar H := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun v => by
        change (outer v*rho).trace*(outer v*B).trace=_
        simpa only [pow_one] using (tensor_trace_pairing (outer v) rho B 1).symm)
    _ = ((Matrix.of fun i j => ∫ v,tensorPower (outer v) 2 i j ∂pureHaar H)*
        tensorHeadTail rho B 1).trace := integral_trace_pairing _ _ hm.1 _
    _ = _ := by
      rw [hm.2,Matrix.smul_mul,Matrix.trace_smul,permutation_sum_two,add_mul,
        Matrix.trace_add,Matrix.one_mul,tensorHeadTail_trace,trace_swap_headTail_one]
      simp only [rho,B,pureDensity_trace u hu,pureDensity_trace z hz,pow_one,mul_one,
        pureDensity_pair_trace,Fin.prod_univ_two,Fin.val_zero,Fin.val_one,Nat.cast_zero,
        Nat.cast_one,add_zero]



end HKOT23.GKKT

end
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis pureHaar uniformLaw outer tensorPower permutationOp)

theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u z : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (hz : ‖z‖=1) :
    (∫ v,Complex.normSq (inner ℂ z (WithLp.toLp 2 v))
      ∂uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp)))=
      (1+Complex.normSq (inner ℂ u z))/((d:ℝ)+1) := by
  let f := fun v : Fin d → ℂ => (Complex.normSq (inner ℂ z (WithLp.toLp 2 v)):ℂ)
  have hf : Continuous f := by fun_prop
  have he := HKOT23.GKKT.uniform_pure_expectation H u hf
  have hsymm (v w : EuclideanSpace ℂ (Fin d)) :
      Complex.normSq (inner ℂ v w)=Complex.normSq (inner ℂ w v) := by
    rw [← inner_conj_symm w v,Complex.normSq_conj]
  have hpair (v : Fin d → ℂ) :
      Complex.normSq (inner ℂ (WithLp.toLp 2 v) u) • f v=
        (outer v*Matrix.vecMulVec u.ofLp (star u.ofLp)).trace*
          (outer v*Matrix.vecMulVec z.ofLp (star z.ofLp)).trace := by
    change _ = ((Matrix.vecMulVec (WithLp.toLp 2 v).ofLp (star (WithLp.toLp 2 v).ofLp))*
        Matrix.vecMulVec u.ofLp (star u.ofLp)).trace*
      ((Matrix.vecMulVec (WithLp.toLp 2 v).ofLp (star (WithLp.toLp 2 v).ofLp))*
        Matrix.vecMulVec z.ofLp (star z.ofLp)).trace
    rw [HKOT23.GKKT.pureDensity_pair_trace,HKOT23.GKKT.pureDensity_pair_trace,hsymm u]
    rfl
  simp_rw [hpair] at he
  rw [HKOT23.GKKT.pure_haar_pair_trace hd H u z hu hz,smul_smul] at he
  have hc : (d:ℝ)*(1/((d:ℝ)*((d:ℝ)+1)))=1/((d:ℝ)+1) := by
    field_simp [show (d:ℝ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt hd),
      show (d:ℝ)+1 ≠ 0 by positivity]
  rw [hc] at he
  have hr := congrArg Complex.re he
  simpa only [f,integral_complex_ofReal,Complex.ofReal_re,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.add_re,Complex.one_re,
    hsymm z u,div_eq_mul_inv,mul_comm,one_mul,zero_mul] using hr
