-- Prove2me | solution 1 for HKOT23.GKKT.scalarObservation_trace_formula
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:36:28.888294+00:00
-- url     : https://prove2.me/submissions/0ced1340-2051-4ba9-8a9f-42d8b2a0a21e

import Definitions.hex_ae.hex_d4.Def_HKOT23Verified_Def_HKOT23_GKKTScalar
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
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
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {d : ℕ} (u z v : EuclideanSpace ℂ (Fin d))
    (hv : ‖v‖=1) :
    HKOT23.GKKT.scalarObservation u z v=((d:ℝ)+1)*
      (Matrix.trace (Matrix.vecMulVec v.ofLp (star v.ofLp)*HKOT23.GKKT.scalarCenter u z)).re := by
  have he : Matrix.trace (Matrix.vecMulVec v.ofLp (star v.ofLp)*HKOT23.GKKT.scalarCenter u z) =
      (Complex.normSq (inner ℂ z v):ℂ)-
        (((1+Complex.normSq (inner ℂ u z))/((d:ℝ)+1):ℝ):ℂ) := by
    unfold HKOT23.GKKT.scalarCenter
    rw [Matrix.mul_sub,Matrix.trace_sub,Matrix.mul_smul,Matrix.trace_smul,
      Matrix.mul_one,HKOT23.GKKT.pureDensity_trace v hv,HKOT23.GKKT.pureDensity_pair_trace]
    simp [Complex.real_smul]
  rw [he]
  simp only [Complex.sub_re,Complex.ofReal_re,HKOT23.GKKT.scalarObservation]
  have hn : (d:ℝ)+1 ≠ 0 := by positivity
  field_simp
