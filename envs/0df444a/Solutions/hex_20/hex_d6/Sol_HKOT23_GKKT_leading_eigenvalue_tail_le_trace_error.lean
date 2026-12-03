-- Prove2me | solution 1 for HKOT23.GKKT.leading_eigenvalue_tail_le_trace_error
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:06:57.080709+00:00
-- url     : https://prove2.me/submissions/ed55ffea-6c1b-42d9-9f7c-d44ed5529ffd

import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_82.hex_89.Thm_HKOT23_LocalTraceNorm_trace_pairing_contraction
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

theorem vecMulVec_operatorNorm {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    ‖Matrix.vecMulVec u.ofLp (star v.ofLp)‖ = ‖u‖*‖v‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM,toEuclideanCLM_vecMulVec,norm_rankOne]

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
section
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT





/-- The Schatten Holder inequality used in the proof of GKKT20 Lemma 4,
with its first factor a contraction. -/
theorem trace_pairing_contraction {I : Type} [Fintype I] [DecidableEq I] (A S : Matrix I I ℂ)
    (hS : ‖S‖ ≤ 1) : ‖Matrix.trace (A*S)‖ ≤ WildeQIT.traceNorm A := by
  exact HKOT23.LocalTraceNorm.trace_pairing_contraction A S hS











end HKOT23.GKKT

end
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {d : ℕ}
    (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.PosSemidef) (i : Fin d)
    (hnorm : ‖σ‖=hσ.isHermitian.eigenvalues i)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (delta : ℝ)
    (hclose : WildeQIT.traceNorm (σ-Matrix.vecMulVec u.ofLp (star u.ofLp)) ≤ delta) :
    1-hσ.isHermitian.eigenvalues i ≤ delta := by
  let P := Matrix.vecMulVec u.ofLp (star u.ofLp)
  have hPnorm : ‖P‖=1 := by rw [HKOT23.vecMulVec_operatorNorm,hu,mul_one]
  have hP2 : Matrix.trace (P*P)=1 := by
    rw [HKOT23.GKKT.pureDensity_pair_trace u u,inner_self_eq_norm_sq_to_K,hu]
    norm_num
  have hb := (Complex.abs_re_le_norm _).trans
    ((HKOT23.GKKT.trace_pairing_contraction (σ-P) P hPnorm.le).trans hclose)
  rw [Matrix.sub_mul,Matrix.trace_sub,hP2,Complex.sub_re,Complex.one_re] at hb
  have hq : (Matrix.trace (σ*P)).re ≤ ‖σ‖ := by
    rw [Matrix.trace_mul_comm,HKOT23.trace_vecMulVec_mul]
    calc
      _ ≤ ‖inner ℂ u (((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d)) σ) u)‖ := Complex.re_le_norm _
      _ ≤ ‖u‖*‖((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d)) σ) u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖*(‖((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d)) σ)‖*‖u‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖σ‖ := by rw [hu,mul_one,one_mul,Matrix.l2_opNorm_toEuclideanCLM]
  rw [hnorm] at hq
  linarith [(abs_le.mp hb).1]
