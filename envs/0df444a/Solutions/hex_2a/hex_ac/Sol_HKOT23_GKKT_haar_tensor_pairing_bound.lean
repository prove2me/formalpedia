-- Prove2me | solution 1 for HKOT23.GKKT.haar_tensor_pairing_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:16:24.960157+00:00
-- url     : https://prove2.me/submissions/d0ee2096-8e0b-4a8b-a1aa-ed7d02f27f31

import Definitions.hex_23.hex_d8.Def_HKOT23Verified_Def_HKOT23_TensorHeadTail
import Definitions.hex_f7.hex_82.Def_HKOT23Verified_HKOT23TensorAlgebra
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
import Theorems.hex_cc.hex_ce.Thm_HKOT23_GKKT_symmetric_average_norm_le_one
import Theorems.hex_53.hex_99.Thm_HKOT23_GKKT_tensorPower_posSemidef
import Theorems.hex_82.hex_89.Thm_HKOT23_LocalTraceNorm_trace_pairing_contraction
import Theorems.hex_cb.hex_00.Thm_IncoherentPurity_Adaptive_haar_moments
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace HKOT23.GKKT

/-- Normalization identity converting the Haar permutation sum to the
symmetric-projector normalization in GKKT20 Eq. (14). -/
theorem haar_frame_normalization (d r : ℕ) :
    (∏ j : Fin r, ((d:ℝ)+j)) = (r.factorial:ℝ)*((d+r-1).choose r:ℝ) := by
  have h := Nat.ascFactorial_eq_factorial_mul_choose' d r
  rw [Nat.ascFactorial_eq_prod_range] at h
  have hc : (∏ j : Fin r, ((d:ℝ)+j)) = ((∏ j ∈ Finset.range r, (d+j : ℕ)):ℝ) := by
    rw [← Fin.prod_univ_eq_prod_range]
    push_cast
    rfl
  rw [hc]
  exact_mod_cast h

/-- The exact Haar frame identity in the symmetric-average normalization.
The imported theorem is already Proved on Prove2Me; this is a reduction to that
identity, not a new proof of the underlying Haar integration theorem. -/
theorem haar_frame_symmetric_average {d : ℕ} (hd : 0 < d)
    (H : IncoherentPurity.Adaptive.HaarBasis d) (r : ℕ) :
    (Matrix.of fun i j => ∫ v,
      IncoherentPurity.Adaptive.tensorPower (IncoherentPurity.Adaptive.outer v) r i j
        ∂IncoherentPurity.Adaptive.pureHaar H) =
      (1 / ((d+r-1).choose r:ℝ)) •
        ((1 / (r.factorial:ℝ)) • ∑ π : Equiv.Perm (Fin r),
          IncoherentPurity.Adaptive.permutationOp d r π) := by
  rw [(IncoherentPurity.Adaptive.haar_moments hd H r).2,
    haar_frame_normalization,smul_smul]
  congr 1
  simp only [one_div,mul_inv_rev]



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

theorem tensorHeadTail_posSemidef {d : ℕ} (rho B : Matrix (Fin d) (Fin d) ℂ)
    (hrho : rho.PosSemidef) (hB : B.PosSemidef) (p : ℕ) :
    (tensorHeadTail rho B p).PosSemidef :=
  (hrho.kronecker (tensorPower_posSemidef B hB p)).submatrix _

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

/-- The Haar integral evaluation in GKKT20 Section X.D, using exactly the
(p+1)-fold frame operator and the tensor rho tensor B^(tensor p). -/
theorem haar_tensor_trace_pairing {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (rho B : Matrix (Fin d) (Fin d) ℂ) (p : ℕ) :
    (∫ v, Matrix.trace (outer v*rho)*(Matrix.trace (outer v*B))^p ∂pureHaar H) =
      (1/((d+p).choose (p+1):ℝ)) •
        Matrix.trace (((1/((p+1).factorial:ℝ)) • ∑ π : Equiv.Perm (Fin (p+1)),
          permutationOp d (p+1) π)*tensorHeadTail rho B p) := by
  have he (v : Fin d → ℂ) := tensor_trace_pairing (outer v) rho B p
  calc
    _ = ∫ v, Matrix.trace (tensorPower (outer v) (p+1)*tensorHeadTail rho B p) ∂pureHaar H := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun v => (he v).symm)
    _ = _ := by
      rw [integral_trace_pairing _ _ (IncoherentPurity.Adaptive.haar_moments hd H (p+1)).1,
        haar_frame_symmetric_average hd H (p+1),Matrix.smul_mul,Matrix.trace_smul]
      rw [show d+(p+1)-1=d+p by omega]



end HKOT23.GKKT

end
section
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT

theorem traceNorm_of_posSemidef {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (hA : A.PosSemidef) : WildeQIT.traceNorm A = A.trace.re := by
  unfold WildeQIT.traceNorm
  rw [hA.isHermitian.eq,CFC.sqrt_mul_self A hA.nonneg]



/-- The Schatten Holder inequality used in the proof of GKKT20 Lemma 4,
with its first factor a contraction. -/
theorem trace_pairing_contraction {I : Type} [Fintype I] [DecidableEq I] (A S : Matrix I I ℂ)
    (hS : ‖S‖ ≤ 1) : ‖Matrix.trace (A*S)‖ ≤ WildeQIT.traceNorm A := by
  exact HKOT23.LocalTraceNorm.trace_pairing_contraction A S hS

theorem trace_pairing_posSemidef {I : Type} [Fintype I] [DecidableEq I] (A S : Matrix I I ℂ)
    (hA : A.PosSemidef) (hS : ‖S‖ ≤ 1) : ‖Matrix.trace (S*A)‖ ≤ A.trace.re := by
  rw [Matrix.trace_mul_comm]
  exact (trace_pairing_contraction A S hS).trans_eq (traceNorm_of_posSemidef A hA)









end HKOT23.GKKT

end
set_option autoImplicit false
open MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (outer tensorPower pureHaar HaarBasis permutationOp)

theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (rho B : Matrix (Fin d) (Fin d) ℂ) (hrho : rho.PosSemidef) (hB : B.PosSemidef)
    (hrhoTrace : rho.trace=1) (hBTrace : B.trace.re ≤ 3) (p : ℕ) :
    ‖∫ v, Matrix.trace (outer v*rho)*(Matrix.trace (outer v*B))^p ∂pureHaar H‖ ≤
      (1/((d+p).choose (p+1):ℝ))*(3:ℝ)^p := by
  have hreal : B.trace=(B.trace.re:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using (Complex.nonneg_iff.mp hB.trace_nonneg).2.symm
  have hC : (HKOT23.GKKT.tensorHeadTail rho B p).PosSemidef := HKOT23.GKKT.tensorHeadTail_posSemidef rho B hrho hB p
  have hCtrace : (HKOT23.GKKT.tensorHeadTail rho B p).trace.re=(B.trace.re)^p := by
    rw [HKOT23.GKKT.tensorHeadTail_trace,hrhoTrace,one_mul,hreal]
    simp only [← Complex.ofReal_pow,Complex.ofReal_re]
  rw [HKOT23.GKKT.haar_tensor_trace_pairing hd H rho B p,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1/((d+p).choose (p+1):ℝ))]
  have he := HKOT23.GKKT.trace_pairing_posSemidef (HKOT23.GKKT.tensorHeadTail rho B p) _ hC
    (HKOT23.GKKT.symmetric_average_norm_le_one d (p+1) hd)
  rw [hCtrace] at he
  exact mul_le_mul_of_nonneg_left (he.trans (pow_le_pow_left₀
    (Complex.nonneg_iff.mp hB.trace_nonneg).1 hBTrace p)) (by positivity)
