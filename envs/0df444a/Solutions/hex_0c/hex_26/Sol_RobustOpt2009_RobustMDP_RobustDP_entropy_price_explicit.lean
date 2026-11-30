-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.entropy_price_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:11:32.890837+00:00
-- url     : https://prove2.me/submissions/ee9bd43f-a24a-4f4d-859a-01ed4fd4997d

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_dc.hex_e2.Thm_RobustOpt2009_RobustMDP_RobustDP_finite_pinsker
import Theorems.hex_b9.hex_e1.Thm_RobustOpt2009_RobustMDP_RobustDP_rows_perturbation_span
import Theorems.hex_59.hex_4b.Thm_RobustOpt2009_RobustMDP_RobustDP_value_mono_rows
import Theorems.hex_15.hex_6a.Thm_RobustOpt2009_RobustMDP_RobustDP_value_span_bound

open RobustOpt2009.RobustMDP

theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M M0 : Robust.Model n m N)
    (hD : M.toData = M0.toData) (qn : Fin N → Fin n → Fin m → Fin n → ℝ)
    (hqn : ∀ t i a, qn t i a ∈ stdSimplex ℝ (Fin n)) (hqpos : ∀ t i a j, 0 < qn t i a j)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hrows : ∀ t i a, M.rows t i a =
      {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / qn t i a j) ≤ ρ})
    (hrows0 : ∀ t i a, M0.rows t i a = {qn t i a})
    (Cs Ts : ℝ) (hCs : 0 ≤ Cs)
    (hc : ∀ t i k a, |M0.cost t i a - M0.cost t k a| ≤ Cs)
    (hT : ∀ i k, |M0.terminal i - M0.terminal k| ≤ Ts) :
    ∀ (t : ℕ) (i : Fin n),
      Robust.robustValue M0 t i ≤ Robust.robustValue M t i ∧
      Robust.robustValue M t i ≤ Robust.robustValue M0 t i +
        ((N - t : ℕ) : ℝ) * (Real.sqrt (2 * ρ) * (Ts + N * Cs) / 2) := by
  have hsub : ∀ t i a, M0.rows t i a ⊆ M.rows t i a := by
    intro t i a x hx
    rw [hrows0] at hx; rw [Set.mem_singleton_iff] at hx; subst hx
    rw [hrows]
    refine ⟨hqn t i a, ?_⟩
    have : ∀ j, qn t i a j * Real.log (qn t i a j / qn t i a j) = 0 := fun j => by
      rw [div_self (hqpos t i a j).ne', Real.log_one, mul_zero]
    simp only [this, Finset.sum_const_zero]; exact hρ
  have low := (RobustDP.value_mono_rows M0 M hD hsub).1
  have hclose : ∀ t i a, ∀ x ∈ M.rows t i a, ∃ p ∈ M0.rows t i a,
      ∑ j, |x j - p j| ≤ Real.sqrt (2 * ρ) := by
    intro t i a x hx
    rw [hrows] at hx
    refine ⟨qn t i a, by rw [hrows0]; rfl, ?_⟩
    have hp := RobustDP.finite_pinsker x (qn t i a) hx.1 (hqn t i a) (hqpos t i a)
    have h2 : (∑ j, |x j - qn t i a j|) ^ 2 ≤ 2 * ρ := by linarith [hx.2]
    exact (le_abs_self _).trans (Real.abs_le_sqrt h2)
  have hspan : ∀ s j k, |Robust.robustValue M0 s j - Robust.robustValue M0 s k| ≤ Ts + N * Cs := by
    intro s j k
    have := RobustDP.value_span_bound M0 Cs Ts hc hT s j k
    have hle : ((N - s : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N s
    nlinarith [mul_le_mul_of_nonneg_right hle hCs]
  have up := (RobustDP.rows_perturbation_span M0 M hD _ _ hclose).1 hspan
  intro t i
  exact ⟨low t i, up t i⟩
