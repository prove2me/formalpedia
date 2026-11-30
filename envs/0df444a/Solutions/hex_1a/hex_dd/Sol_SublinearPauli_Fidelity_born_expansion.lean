-- Prove2me | solution 1 for SublinearPauli.Fidelity.born_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:16:17.771649+00:00
-- url     : https://prove2.me/submissions/a45a0ae7-4763-4804-923a-60abcb70c3e3

import Mathlib
import Definitions.hex_d6.hex_fd.Def_SublinearPauli_Fidelity_Protocol

open ClassicalShadow.Linear SublinearPauli.Fidelity

namespace PABorn

lemma pauli1_I (a b : Fin 2) :
    DirectFidelity.State.pauli1 (Letter.index Letter.I) a b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [DirectFidelity.State.pauli1, Letter.index]

lemma W_restrict {N : ℕ} (B : PauliBasis N) (S : Finset (Fin N)) (a b : Bits N) :
    DirectFidelity.State.W (fun j => (restrict B S j).index) a b =
      (∏ j ∈ S, SublinearPauli.Fidelity.pauli1 (B j).toLetter (a j) (b j)) *
        ∏ j ∈ Finset.univ \ S, (if a j = b j then (1 : ℂ) else 0) := by
  simp only [DirectFidelity.State.W]
  rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    simp [restrict, hj, SublinearPauli.Fidelity.pauli1]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : j ∉ S := (Finset.mem_sdiff.1 hj).2
    simp only [restrict, hj', if_false]
    exact pauli1_I _ _

lemma povm_eq {N : ℕ} (B : PauliBasis N) (x : PSDPolyApprox.Cube N) :
    povm B x = ∑ S : Finset (Fin N),
      ((PSDPolyApprox.chi S x / (2 : ℝ) ^ N : ℝ) : ℂ) •
        DirectFidelity.State.W (fun j => (restrict B S j).index) := by
  ext a b
  simp only [povm, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, W_restrict]
  have h1 : ∀ j, ((if a j = b j then (1 : ℂ) else 0) +
      (((x j : ℤ) : ℂ)) * SublinearPauli.Fidelity.pauli1 (B j).toLetter (a j) (b j)) / 2 =
      (1 / 2 : ℂ) * ((((x j : ℤ) : ℂ)) * SublinearPauli.Fidelity.pauli1 (B j).toLetter (a j) (b j) +
        (if a j = b j then (1 : ℂ) else 0)) := by intro j; ring
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_add, Finset.powerset_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_mul_distrib]
  simp only [PSDPolyApprox.chi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rw [one_div, inv_pow]
  ring

end PABorn

theorem solution {N : ℕ} (σ : Op N) (B : PauliBasis N) (x : PSDPolyApprox.Cube N) :
    bornProb σ B x = (1 / Real.sqrt ((2 : ℝ) ^ N)) *
      ∑ S : Finset (Fin N), coeff σ (restrict B S) * PSDPolyApprox.chi S x := by
  unfold bornProb
  rw [PABorn.povm_eq, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  unfold coeff DirectFidelity.State.chi DirectFidelity.State.dim
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hd : Real.sqrt ((2 : ℝ) ^ N) * Real.sqrt ((2 : ℝ) ^ N) = 2 ^ N :=
    Real.mul_self_sqrt (by positivity)
  have hpos : 0 < Real.sqrt ((2 : ℝ) ^ N) := Real.sqrt_pos.2 (by positivity)
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring
