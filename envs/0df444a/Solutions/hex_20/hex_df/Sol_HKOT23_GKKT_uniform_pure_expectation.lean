-- Prove2me | solution 1 for HKOT23.GKKT.uniform_pure_expectation
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:35.067954+00:00
-- url     : https://prove2.me/submissions/596df2d7-9345-4b0f-a0e0-a058f8470748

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









theorem pureDensity_pair_trace {d : ℕ} (v z : EuclideanSpace ℂ (Fin d)) :
    Matrix.trace (Matrix.vecMulVec v.ofLp (star v.ofLp)*
      Matrix.vecMulVec z.ofLp (star z.ofLp))=(Complex.normSq (inner ℂ z v):ℂ) := by
  rw [HKOT23.trace_vecMulVec_mul,HKOT23.toEuclideanCLM_vecMulVec,
    InnerProductSpace.rankOne_apply,inner_smul_right,← inner_conj_symm v z,Complex.mul_conj]



end HKOT23.GKKT

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis pureHaar uniformLaw outer)

theorem solution {d : ℕ} (H : HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) {f : (Fin d → ℂ) → ℂ} (hf : Continuous f) :
    (∫ v, f v ∂uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) =
      (d:ℝ) • (∫ v, Complex.normSq (inner ℂ (WithLp.toLp 2 v) u) • f v ∂pureHaar H) := by
  have ht (v : Fin d → ℂ) :
      (Matrix.trace (Matrix.vecMulVec u.ofLp (star u.ofLp)*outer v)).re =
        Complex.normSq (inner ℂ (WithLp.toLp 2 v) u) := by
    change (Matrix.trace (Matrix.vecMulVec u.ofLp (star u.ofLp)*
      Matrix.vecMulVec (WithLp.toLp 2 v).ofLp (star (WithLp.toLp 2 v).ofLp))).re=_
    rw [HKOT23.GKKT.pureDensity_pair_trace,Complex.ofReal_re]
  unfold uniformLaw
  simp_rw [ht]
  have hm : Measurable (fun v : Fin d → ℂ => ENNReal.ofReal
      ((d:ℝ)*Complex.normSq (inner ℂ (WithLp.toLp 2 v) u))) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg d) (Complex.normSq_nonneg _)),mul_smul]
  exact integral_smul _ _
