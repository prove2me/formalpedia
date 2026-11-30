-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.ky_fan_trace_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:52:26.654287+00:00
-- url     : https://prove2.me/submissions/b0fac0e7-ced4-48a8-98c0-0472dc98a81c

import Mathlib
import Theorems.hex_fd.hex_4b.Thm_QuantumOnePCA369_PauliPCA_cauchy_interlacing_compression
open Matrix
namespace QuantumOnePCA369.PauliPCA.KFaux
open QuantumOnePCA369.PauliPCA
lemma trace_re_eq_sum_eigenvalues₀ {m : Type} [Fintype m] [DecidableEq m] (B : Matrix m m ℂ)
    (hB : B.IsHermitian) : B.trace.re = ∑ j : Fin (Fintype.card m), hB.eigenvalues₀ j := by
  rw [hB.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp only [Matrix.IsHermitian.eigenvalues]
  exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm (fun j => hB.eigenvalues₀ j)
theorem ky_fan {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (V : Matrix n m ℂ) (hV : Vᴴ * V = 1)
    (hm : Fintype.card m ≤ Fintype.card n) :
    (Vᴴ * A * V).trace.re ≤ ∑ j : Fin (Fintype.card m), hA.eigenvalues₀ (Fin.castLE hm j) := by
  have hVA : (Vᴴ * A * V).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  rw [trace_re_eq_sum_eigenvalues₀ _ hVA]
  refine Finset.sum_le_sum fun j _ => ?_
  exact cauchy_interlacing_compression A hA V hV hVA j j.isLt (lt_of_lt_of_le j.isLt hm)
end QuantumOnePCA369.PauliPCA.KFaux
open Matrix in
theorem solution :
    ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (A : Matrix n n ℂ) (hA : A.IsHermitian) (V : Matrix n m ℂ), Vᴴ * V = 1 → ∀ (hm : Fintype.card m ≤ Fintype.card n), (Vᴴ * A * V).trace.re ≤ ∑ j : Fin (Fintype.card m), hA.eigenvalues₀ (Fin.castLE hm j) := by
  intro n m _ _ _ _ A hA V hV hm
  exact QuantumOnePCA369.PauliPCA.KFaux.ky_fan A hA V hV hm
