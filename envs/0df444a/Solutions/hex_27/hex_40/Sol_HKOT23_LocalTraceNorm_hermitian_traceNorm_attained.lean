-- Prove2me | solution 1 for HKOT23.LocalTraceNorm.hermitian_traceNorm_attained
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:52.556409+00:00
-- url     : https://prove2.me/submissions/d5d5c848-8f07-4012-80d5-1c6cae58819f

import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
section
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.LocalTraceNorm

theorem traceNorm_hermitian {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    WildeQIT.traceNorm A=∑ i,|hA.eigenvalues i| := by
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









end HKOT23.LocalTraceNorm

end
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.LocalTraceNorm
end HKOT23.LocalTraceNorm
open HKOT23.LocalTraceNorm

theorem solution {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    ∃ S : Matrix I I ℂ,‖S‖ ≤ 1 ∧ ‖(A*S).trace‖=WildeQIT.traceNorm A := by
  classical
  let D : Matrix I I ℂ := Matrix.diagonal (fun i =>
    ((if hA.eigenvalues i < 0 then (-1:ℝ) else 1):ℂ))
  let F := Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
  let S := F D
  have hD : ‖D‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : 0 ≤ (1:ℝ))).mpr
    intro i
    split_ifs <;> norm_num
  have hS : ‖S‖ ≤ 1 := by
    dsimp only [S,F]
    rw [Unitary.conjStarAlgAut_apply,← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
    exact hD
  have hprod : Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ))*D=
      Matrix.diagonal (fun i => ((|hA.eigenvalues i|:ℝ):ℂ)) := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs with hi
    · simp [abs_of_neg hi]
    · simp [abs_of_nonneg (le_of_not_gt hi)]
  have hspec : A=F (Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ))) := hA.spectral_theorem
  have hAS : A*S=F (Matrix.diagonal (fun i => ((|hA.eigenvalues i|:ℝ):ℂ))) := by
    calc
      _ = F (Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ)))*F D :=
        congrArg (fun B => B*S) hspec
      _ = F (Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ))*D) := (F.map_mul' _ _).symm
      _ = _ := congrArg F hprod
  refine ⟨S,hS,?_⟩
  rw [hAS,HKOT23.LocalTraceNorm.traceNorm_hermitian A hA]
  dsimp only [F]
  rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,
    Matrix.one_mul,Matrix.trace_diagonal,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
