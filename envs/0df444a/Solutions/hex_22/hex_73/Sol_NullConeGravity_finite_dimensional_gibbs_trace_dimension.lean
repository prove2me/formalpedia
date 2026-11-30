-- Prove2me | solution 1 for NullConeGravity.finite_dimensional_gibbs_trace_dimension
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T19:11:22.072721+00:00
-- url     : https://prove2.me/submissions/959e641c-d8c2-4348-b1f7-729de492fdab

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open NormedSpace
open scoped InnerProductSpace

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] [FiniteDimensional ℂ H]
    (s : H →L[ℂ] H) (hs : IsSelfAdjoint s) :
    let Z := LinearMap.trace ℂ H (exp (-s)).toLinearMap
    let ρ := Z⁻¹ • exp (-s)
    0 < Z.re ∧ Z.im = 0 ∧
      (Module.finrank ℂ H : ℂ) = Z * LinearMap.trace ℂ H (ρ * exp s).toLinearMap := by
  classical
  intro Z ρ
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  let a := (-(1 / 2) : ℝ) • s
  have haa : a + a = -s := by
    rw [← add_smul]
    norm_num
  have ha : IsSelfAdjoint a := (IsSelfAdjoint.all (-(1 / 2) : ℝ)).smul hs
  have hexp : IsSelfAdjoint (exp a) := by
    change star (exp a) = exp a
    rw [NormedSpace.star_exp, ha.star_eq]
  have inverse (t : H →L[ℂ] H) : exp (-t) * exp t = 1 := by
    rw [← exp_add_of_commute (Commute.refl t).neg_left, neg_add_cancel, exp_zero]
  let b := stdOrthonormalBasis ℂ H
  have diagonal (i : Fin (Module.finrank ℂ H)) :
      inner ℂ (b i) ((exp (-s)) (b i)) = (‖exp a (b i)‖ ^ 2 : ℝ) := by
    rw [← haa, exp_add_of_commute (Commute.refl a), mul_apply_eq_comp]
    have h := ContinuousLinearMap.adjoint_inner_right (exp a) (b i) (exp a (b i))
    rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp hexp] at h
    rw [h]
    apply Complex.ext
    · exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    · exact inner_self_im (𝕜 := ℂ) _
  have trace_sum : Z = ((∑ i, ‖exp a (b i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    change LinearMap.trace ℂ H _ = _
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
    apply Finset.sum_congr rfl
    intro i _
    simpa [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply] using diagonal i
  have each_pos (i : Fin (Module.finrank ℂ H)) : 0 < ‖exp a (b i)‖ ^ 2 := by
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro hi
    have hb : b i = 0 := by
      have hh := congrArg (fun T : H →L[ℂ] H => T (b i)) (inverse a)
      simpa [mul_apply_eq_comp, hi] using hh.symm
    exact b.orthonormal.ne_zero i hb
  have : Nonempty (Fin (Module.finrank ℂ H)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  have hZ : 0 < Z.re := by
    rw [trace_sum, Complex.ofReal_re]
    exact Finset.sum_pos (fun i _ => each_pos i) Finset.univ_nonempty
  refine ⟨hZ, by rw [trace_sum, Complex.ofReal_im], ?_⟩
  have hZne : Z ≠ 0 := fun hz => by simp [hz] at hZ
  have normalized : ρ * exp s = Z⁻¹ • (1 : H →L[ℂ] H) := by
    change (Z⁻¹ • exp (-s)) * exp s = _
    rw [smul_mul_assoc, inverse]
  rw [normalized]
  change _ = Z * LinearMap.trace ℂ H (Z⁻¹ • LinearMap.id)
  rw [map_smul, LinearMap.trace_id, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hZne, one_mul]
