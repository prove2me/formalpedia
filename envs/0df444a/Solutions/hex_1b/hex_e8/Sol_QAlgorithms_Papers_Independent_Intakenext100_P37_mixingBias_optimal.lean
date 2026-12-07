-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P37.mixingBias_optimal
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T15:17:52.052755+00:00
-- url     : https://prove2.me/submissions/2119455b-37ff-4ef7-8836-7e8d3d1bf57c

import Mathlib
import Definitions.hex_f8.hex_4a.Def_QAlgorithms_Papers_Independent_Intakenext100_P37

open QAlgorithms.Papers.Independent.Intakenext100.P37
open QAlgorithms.Papers.Independent.Information100.P21 (Op)
open scoped Matrix ComplexConjugate BigOperators

namespace MixingBiasAux

theorem ratio_eq {d : ℕ} (hd : 0 < d) (U : Op (Fin d)) :
    weightOne U / weightTwo U = entrySum U / d := by
  have hS : 0 ≤ entrySum U := by
    unfold entrySum; positivity
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  unfold weightOne weightTwo
  have : entrySum U + d ≠ 0 := by linarith
  field_simp

theorem sum_normSq {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    ∑ i, ∑ j, ‖(U : Op (Fin d)) i j‖ ^ 2 = d := by
  have h := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hcol : ∀ j, ∑ i, ‖(U : Op (Fin d)) i j‖ ^ 2 = 1 := by
    intro j
    have := congrFun (congrFun h j) j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at this
    have h2 : ((∑ i, ‖(U : Op (Fin d)) i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← this]; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.conj_mul']; simp [RCLike.star_def]
    exact_mod_cast h2
  rw [Finset.sum_comm]
  simp [hcol]

theorem entrySum_sq_le {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    entrySum (U : Op (Fin d)) ^ 2 ≤ (d : ℝ) ^ 3 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
    (fun _ => (1 : ℝ)) (fun ij => ‖(U : Op (Fin d)) ij.1 ij.2‖)
  have e1 : entrySum (U : Op (Fin d)) =
      ∑ ij : Fin d × Fin d, 1 * ‖(U : Op (Fin d)) ij.1 ij.2‖ := by
    unfold entrySum; rw [← Finset.univ_product_univ, Finset.sum_product]; simp
  have e2 : ∑ ij : Fin d × Fin d, ‖(U : Op (Fin d)) ij.1 ij.2‖ ^ 2 = d := by
    rw [← Finset.univ_product_univ, Finset.sum_product]; exact sum_normSq U
  rw [e1]
  refine hcs.trans (le_of_eq ?_)
  rw [e2]; simp; ring

theorem flat_entrySum {d : ℕ} (hd : 0 < d) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : IsFlatUnitary U) : entrySum U / d = Real.sqrt d := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
  have e : entrySum U = ∑ _i : Fin d, ∑ _j : Fin d, 1 / Real.sqrt d :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hU i j
  rw [e]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := Real.mul_self_sqrt hdpos.le
  field_simp
  nlinarith

/-- The normalized DFT matrix. -/
noncomputable def dft (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j =>
  Complex.exp (2 * Real.pi * Complex.I / d) ^ ((i : ℕ) * (j : ℕ)) / (Real.sqrt d : ℂ)

theorem dft_norm {d : ℕ} (i j : Fin d) : ‖dft d i j‖ = 1 / Real.sqrt d := by
  have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hω : ‖Complex.exp (2 * Real.pi * Complex.I / d)‖ = 1 := by
    rw [Complex.norm_exp]
    have : (2 * Real.pi * Complex.I / d).re = 0 := by
      rw [show (2 * Real.pi * Complex.I / d) = ((2 * Real.pi / d : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      simp
    rw [this, Real.exp_zero]
  simp [dft, Matrix.of_apply, norm_pow, hω, Complex.norm_real, abs_of_nonneg hs]

theorem dft_unitary {d : ℕ} (hd : 0 < d) : dft d ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  set ω := Complex.exp (2 * Real.pi * Complex.I / d) with hωdef
  have hprim : IsPrimitiveRoot ω d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  have hconj : (starRingEnd ℂ) ω = ω⁻¹ := by
    rw [hωdef, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp [map_div₀, Complex.conj_ofReal, Complex.conj_I, map_mul, map_ofNat]; ring
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hsq : ((Real.sqrt d : ℂ)) * (Real.sqrt d : ℂ) = d := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hdpos.le]; simp
  have hs0 : (Real.sqrt d : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hdpos).ne'
  refine Matrix.ext fun j k => ?_
  simp only [Matrix.mul_apply, Matrix.star_apply, dft, Matrix.of_apply, RCLike.star_def, map_div₀, map_pow,
    Complex.conj_ofReal]
  rw [← hωdef, hconj]
  have key : ∀ i : Fin d, (ω⁻¹ ^ ((i : ℕ) * (j : ℕ)) / (Real.sqrt d : ℂ)) *
      (ω ^ ((i : ℕ) * (k : ℕ)) / (Real.sqrt d : ℂ)) =
      (ω ^ (k : ℕ) * ω⁻¹ ^ (j : ℕ)) ^ (i : ℕ) / d := by
    intro i
    rw [← hsq, mul_pow, ← pow_mul, ← pow_mul]
    field_simp
    ring
  simp only [key]
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun i => (ω ^ (k : ℕ) * ω⁻¹ ^ (j : ℕ)) ^ i)]
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  by_cases hjk : j = k
  · subst hjk
    rw [Matrix.one_apply_eq, ← mul_pow, mul_inv_cancel₀ hω0, one_pow]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact div_self hdC
  · rw [Matrix.one_apply_ne hjk]
    set ζ := ω ^ (k : ℕ) * ω⁻¹ ^ (j : ℕ)
    have hζd : ζ ^ d = 1 := by
      simp only [ζ, mul_pow, inv_pow, ← pow_mul]
      rw [mul_comm (k : ℕ) d, mul_comm (j : ℕ) d, pow_mul, pow_mul, hprim.pow_eq_one]
      simp
    have hζ1 : ζ ≠ 1 := by
      intro h
      have : ω ^ (k : ℕ) = ω ^ (j : ℕ) := by
        simp only [ζ, inv_pow] at h
        exact (mul_inv_eq_one₀ (pow_ne_zero _ hω0)).mp h
      exact hjk (Fin.ext (hprim.pow_inj j.2 k.2 this.symm))
    have : ∑ i ∈ Finset.range d, ζ ^ i = 0 := by
      rw [geom_sum_eq hζ1, hζd, sub_self, zero_div]
    rw [this, zero_div]

end MixingBiasAux

open MixingBiasAux in
theorem solution (d : ℕ) (hd : 0 < d) :
    (∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      weightOne (U : Op (Fin d)) / weightTwo (U : Op (Fin d)) ≤ Real.sqrt d) ∧
    (∀ U : Matrix.unitaryGroup (Fin d) ℂ, IsFlatUnitary (U : Op (Fin d)) →
      weightOne (U : Op (Fin d)) / weightTwo (U : Op (Fin d)) = Real.sqrt d) ∧
    (∃ U : Matrix.unitaryGroup (Fin d) ℂ, IsFlatUnitary (U : Op (Fin d)) ∧
      weightOne (U : Op (Fin d)) / weightTwo (U : Op (Fin d)) = Real.sqrt d) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨fun U => ?_, fun U hU => ?_, ?_⟩
  · rw [ratio_eq hd]
    have hS : 0 ≤ entrySum (U : Op (Fin d)) := by unfold entrySum; positivity
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_iff₀ (by positivity)]
    have := entrySum_sq_le U
    nlinarith
  · rw [ratio_eq hd]; exact flat_entrySum hd _ hU
  · refine ⟨⟨dft d, dft_unitary hd⟩, fun i j => dft_norm i j, ?_⟩
    rw [ratio_eq hd]; exact flat_entrySum hd _ (fun i j => dft_norm i j)
