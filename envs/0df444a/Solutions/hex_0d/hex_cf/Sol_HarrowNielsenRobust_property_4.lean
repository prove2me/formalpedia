-- Prove2me | solution 1 for HarrowNielsenRobust.property_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:59:23.90258+00:00
-- url     : https://prove2.me/submissions/4d00358a-a611-4317-b275-78374d6f905b

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

lemma kraus_adjoint {n : Type*} [Fintype n] (Φ Ψ : MatrixMap n n ℂ) {N : ℕ}
    (M : Fin N → Matrix n n ℂ) (hΦ : ∀ X, Φ X = ∑ j, M j * X * (M j)ᴴ)
    (hpair : ∀ X Y, trace (Yᴴ * Φ X) = trace ((Ψ Y)ᴴ * X)) :
    ∀ Y, Ψ Y = ∑ j, (M j)ᴴ * Y * M j := by
  intro Y
  set Z := Ψ Y - ∑ j, (M j)ᴴ * Y * M j
  have h1 : trace ((Ψ Y)ᴴ * Z) = trace ((∑ j, (M j)ᴴ * Y * M j)ᴴ * Z) := by
    rw [← hpair, hΦ, Matrix.conjTranspose_sum, Matrix.mul_sum, Matrix.sum_mul, trace_sum,
      trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc trace (Yᴴ * (M j * Z * (M j)ᴴ)) = trace (((M j)ᴴ * Yᴴ * M j) * Z) := by
          rw [show Yᴴ * (M j * Z * (M j)ᴴ) = (Yᴴ * M j * Z) * (M j)ᴴ by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = trace ((M j)ᴴ * (Yᴴ * M j) * Z) := by simp only [Matrix.mul_assoc]
  have h0 : trace (Zᴴ * Z) = 0 := by
    rw [show Zᴴ * Z = (Ψ Y)ᴴ * Z - (∑ j, (M j)ᴴ * Y * M j)ᴴ * Z by
      simp only [Z, Matrix.conjTranspose_sub, Matrix.sub_mul], trace_sub, h1, sub_self]
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0)

lemma pair_adU_depol {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) (t : ℝ)
    (X Y : Matrix n n ℂ) :
    trace (Yᴴ * (adU U + ((t : ℝ) : ℂ) • depol n) X) =
      trace (((adU Uᴴ + ((t : ℝ) : ℂ) • depol n) Y)ᴴ * X) := by
  simp only [adU, depol, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.conjTranspose_conjTranspose, Matrix.mul_add, Matrix.conjTranspose_add,
    Matrix.add_mul, trace_add, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, Matrix.mul_one, Matrix.one_mul, Matrix.conjTranspose_one, smul_eq_mul,
    Matrix.trace_conjTranspose]
  congr 1
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ Uᴴ]
    simp only [Matrix.mul_assoc]
  · simp only [star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_natCast]
    ring

lemma sep_adjoint {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (U : Matrix (a × b) (a × b) ℂ) (t : ℝ)
    (h : IsSeparableOp (adU U + ((t : ℝ) : ℂ) • depol (a × b))) :
    IsSeparableOp (adU Uᴴ + ((t : ℝ) : ℂ) • depol (a × b)) := by
  obtain ⟨N, K, L, hKL⟩ := h
  refine ⟨N, fun j => (K j)ᴴ, fun j => (L j)ᴴ, fun X => ?_⟩
  rw [kraus_adjoint _ _ (fun j => K j ⊗ₖ L j) hKL (pair_adU_depol U t) X]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]

end HarrowNielsenRobust

open HarrowNielsenRobust in
theorem solution {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (U : Matrix (a × b) (a × b) ℂ) (_hU : U ∈ Matrix.unitaryGroup (a × b) ℂ) :
    HarrowNielsenRobust.randomRob (HarrowNielsenRobust.adU U) =
      HarrowNielsenRobust.randomRob (HarrowNielsenRobust.adU Uᴴ) := by
  unfold randomRob relRob
  refine iInf_congr fun t => iInf_congr_Prop ⟨sep_adjoint U t, fun h => ?_⟩ fun _ => rfl
  simpa using sep_adjoint Uᴴ t h
