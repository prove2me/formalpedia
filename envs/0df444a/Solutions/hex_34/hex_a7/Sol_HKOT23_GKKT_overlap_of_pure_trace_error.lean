-- Prove2me | solution 1 for HKOT23.GKKT.overlap_of_pure_trace_error
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:12.587171+00:00
-- url     : https://prove2.me/submissions/7148b369-1433-4e87-ac3b-2e4149e83270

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









theorem pureDensity_pair_trace {d : ℕ} (v z : EuclideanSpace ℂ (Fin d)) :
    Matrix.trace (Matrix.vecMulVec v.ofLp (star v.ofLp)*
      Matrix.vecMulVec z.ofLp (star z.ofLp))=(Complex.normSq (inner ℂ z v):ℂ) := by
  rw [HKOT23.trace_vecMulVec_mul,HKOT23.toEuclideanCLM_vecMulVec,
    InnerProductSpace.rankOne_apply,inner_smul_right,← inner_conj_symm v z,Complex.mul_conj]



end HKOT23.GKKT

end
section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.TraceMoments

theorem trace_power_eigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (q : ℕ) :
    (Matrix.trace (A^q)).re=∑ i, (hA.eigenvalues i)^q := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [← map_pow]
  simp only [Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  simp [Matrix.diagonal_pow, Matrix.trace, Function.comp_def, ← Complex.ofReal_pow]









end HKOT23.TraceMoments

end
section
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT









theorem traceNorm_hermitian {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    WildeQIT.traceNorm A=∑ i, |hA.eigenvalues i| := by
  have heq : CFC.sqrt (A.conjTranspose*A)=cfc (fun x : ℝ => |x|) A := by
    change CFC.abs A=cfc (fun x : ℝ => |x|) A
    rw [CFC.abs_eq_cfcₙ_norm A hA.isSelfAdjoint,cfcₙ_eq_cfc (hf0 := by simp)]
    simp only [Real.norm_eq_abs]
  unfold WildeQIT.traceNorm
  rw [heq,hA.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  simp only [Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul]
  simp [Matrix.trace,Function.comp_def,Complex.re_sum]

/-- The elementary Schatten-2 versus Schatten-1 comparison used when passing
from a pure-state trace-distance estimate to an overlap estimate. -/
theorem trace_square_le_traceNorm_square {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    (Matrix.trace (A^2)).re ≤ (WildeQIT.traceNorm A)^2 := by
  rw [HKOT23.TraceMoments.trace_power_eigenvalues A hA,traceNorm_hermitian A hA]
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i => |hA.eigenvalues i|) (fun _ _ => abs_nonneg _)





end HKOT23.GKKT

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {d : ℕ}
    (u v : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (delta : ℝ) (hclose : WildeQIT.traceNorm
      (Matrix.vecMulVec v.ofLp (star v.ofLp)-Matrix.vecMulVec u.ofLp (star u.ofLp)) ≤ delta) :
    1-delta^2/2 ≤ ‖inner ℂ u v‖ := by
  let P := Matrix.vecMulVec v.ofLp (star v.ofLp)
  let Q := Matrix.vecMulVec u.ofLp (star u.ofLp)
  have hA : (P-Q).IsHermitian := (Matrix.posSemidef_vecMulVec_self_star _).isHermitian.sub
    (Matrix.posSemidef_vecMulVec_self_star _).isHermitian
  have hnorm : 0 ≤ WildeQIT.traceNorm (P-Q) := by
    rw [HKOT23.GKKT.traceNorm_hermitian _ hA]
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hsq := (HKOT23.GKKT.trace_square_le_traceNorm_square (P-Q) hA).trans
    (pow_le_pow_left₀ hnorm hclose 2)
  have hcomm : Complex.normSq (inner ℂ v u)=Complex.normSq (inner ℂ u v) := by
    rw [← inner_conj_symm v u,Complex.normSq_conj]
  have htr : (Matrix.trace ((P-Q)^2)).re=2-2*Complex.normSq (inner ℂ u v) := by
    have he : (P-Q)^2=P*P-P*Q-Q*P+Q*Q := by noncomm_ring
    rw [he,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_sub]
    dsimp only [P,Q]
    rw [HKOT23.GKKT.pureDensity_pair_trace v v,HKOT23.GKKT.pureDensity_pair_trace v u,
      HKOT23.GKKT.pureDensity_pair_trace u v,HKOT23.GKKT.pureDensity_pair_trace u u]
    simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,hcomm,
      inner_self_eq_norm_sq_to_K,hu,hv]
    norm_num
    <;> ring
  rw [htr,Complex.normSq_eq_norm_sq] at hsq
  have hn : ‖inner ℂ u v‖ ≤ 1 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) u v
    simpa only [hu,hv,mul_one] using h
  nlinarith [norm_nonneg (inner ℂ u v)]
