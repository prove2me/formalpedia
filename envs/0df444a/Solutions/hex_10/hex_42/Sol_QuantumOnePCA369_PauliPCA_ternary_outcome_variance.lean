-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.ternary_outcome_variance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:03:13.649826+00:00
-- url     : https://prove2.me/submissions/955cd1a4-cbfd-45b0-8352-329189687131

import Mathlib
open scoped Matrix.Norms.L2Operator MatrixOrder
open Matrix
namespace QuantumOnePCA369.PauliPCA.NVaux
theorem weighted_square_le {d : ℕ} {ι : Type*} [Fintype ι] (v : ι → ℝ) (P : ℝ)
    (π : ι → Matrix (Fin d) (Fin d) ℂ) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ P)
    (hπ : ∀ x, (π x).IsHermitian) :
    ∑ x, v x • (π x * π x) ≤ P • ∑ x, π x * π x := by
  rw [Finset.smul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hsq : 0 ≤ π x * π x := by
    have : π x * π x = star (π x) * π x := by rw [show star (π x) = π x from hπ x]
    rw [this]; exact star_mul_self_nonneg _
  exact smul_le_smul_of_nonneg_right (hv x).2 hsq
theorem ternary_variance_le {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (_hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (Z : Ω → ℝ) (hZ : ∀ ω, Z ω = -1 ∨ Z ω = 0 ∨ Z ω = 1) :
    ∑ ω, p ω * (Z ω - ∑ ω', p ω' * Z ω') ^ 2
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω => Z ω ≠ 0), p ω := by
  set μ := ∑ ω', p ω' * Z ω' with hμ
  have e : ∑ ω, p ω * (Z ω - μ) ^ 2 = ∑ ω, p ω * Z ω ^ 2 - μ ^ 2 := by
    have : ∀ ω, p ω * (Z ω - μ) ^ 2 = p ω * Z ω ^ 2 - 2 * μ * (p ω * Z ω) + μ ^ 2 * p ω := by
      intro ω; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1,
      ← hμ]
    ring
  have hsq : ∀ ω, p ω * Z ω ^ 2 = if Z ω ≠ 0 then p ω else 0 := by
    intro ω
    rcases hZ ω with h | h | h <;> simp [h]
  rw [e, Finset.sum_filter]
  simp only [hsq]
  nlinarith [sq_nonneg μ]
end QuantumOnePCA369.PauliPCA.NVaux
theorem solution :
    ∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ), (∀ ω, 0 ≤ p ω) → ∑ ω, p ω = 1 → ∀ (Z : Ω → ℝ), (∀ ω, Z ω = -1 ∨ Z ω = 0 ∨ Z ω = 1) → ∑ ω, p ω * (Z ω - ∑ ω', p ω' * Z ω') ^ 2 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => Z ω ≠ 0), p ω := by
  intro Ω _ p hp hp1 Z hZ
  exact QuantumOnePCA369.PauliPCA.NVaux.ternary_variance_le p hp hp1 Z hZ
