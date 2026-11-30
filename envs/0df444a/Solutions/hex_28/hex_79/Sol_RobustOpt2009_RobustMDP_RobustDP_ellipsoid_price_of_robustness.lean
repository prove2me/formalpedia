-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.ellipsoid_price_of_robustness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:57:19.157171+00:00
-- url     : https://prove2.me/submissions/77461f07-a45e-44bd-98ce-ff85c9772aab

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_9c.hex_eb.Thm_RobustOpt2009_RobustMDP_RobustDP_rows_perturbation
import Theorems.hex_59.hex_4b.Thm_RobustOpt2009_RobustMDP_RobustDP_value_mono_rows

open RobustOpt2009.RobustMDP

theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M M0 : Robust.Model n m N)
    (hD : M.toData = M0.toData) (qn : Fin N → Fin n → Fin m → Fin n → ℝ)
    (H : Fin N → Fin n → Fin m → Matrix (Fin n) (Fin n) ℝ) (c ρ : ℝ) (hc : 0 < c) (hρ : 0 ≤ ρ)
    (hHc : ∀ t i a (z : Fin n → ℝ), c * ∑ j, z j ^ 2 ≤ ∑ k, ∑ j, z k * H t i a k j * z j)
    (hqn : ∀ t i a, qn t i a ∈ stdSimplex ℝ (Fin n))
    (hrows : ∀ t i a, M.rows t i a =
      {p | p ∈ stdSimplex ℝ (Fin n) ∧
        ∑ k, ∑ j, (p k - qn t i a k) * H t i a k j * (p j - qn t i a j) ≤ ρ ^ 2})
    (hrows0 : ∀ t i a, M0.rows t i a = {qn t i a})
    (B : ℝ) (hB : ∀ s j, |Robust.robustValue M0 s j| ≤ B) :
    ∀ (t : ℕ) (i : Fin n),
      Robust.robustValue M0 t i ≤ Robust.robustValue M t i ∧
      Robust.robustValue M t i ≤
        Robust.robustValue M0 t i + ((N - t : ℕ) : ℝ) * (ρ * Real.sqrt (n / c) * B) := by
  have hsub : ∀ t i a, M0.rows t i a ⊆ M.rows t i a := by
    intro t i a x hx
    rw [hrows0] at hx; rw [Set.mem_singleton_iff] at hx; subst hx
    rw [hrows]
    refine ⟨hqn t i a, ?_⟩
    simp only [sub_self, zero_mul, mul_zero, Finset.sum_const_zero]; positivity
  have low := (RobustDP.value_mono_rows M0 M hD hsub).1
  have hclose : ∀ t i a, ∀ x ∈ M.rows t i a, ∃ p ∈ M0.rows t i a,
      ∑ j, |x j - p j| ≤ ρ * Real.sqrt (n / c) := by
    intro t i a x hx
    rw [hrows] at hx
    refine ⟨qn t i a, by rw [hrows0]; rfl, ?_⟩
    set z : Fin n → ℝ := fun j => x j - qn t i a j
    have h1 : c * ∑ j, z j ^ 2 ≤ ρ ^ 2 := (hHc t i a z).trans hx.2
    have h2 : (∑ j, |z j|) ^ 2 ≤ n * ∑ j, z j ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => |z j|)
      simpa [sq_abs] using this
    have h3 : (∑ j, |z j|) ^ 2 ≤ ρ ^ 2 * (n / c) := by
      have hs : ∑ j, z j ^ 2 ≤ ρ ^ 2 / c := by rw [le_div_iff₀ hc]; linarith
      calc (∑ j, |z j|) ^ 2 ≤ n * ∑ j, z j ^ 2 := h2
        _ ≤ n * (ρ ^ 2 / c) := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)
        _ = ρ ^ 2 * (n / c) := by ring
    have h4 := (le_abs_self _).trans (Real.abs_le_sqrt h3)
    rwa [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ] at h4
  have up := (RobustDP.rows_perturbation M0 M hD _ B hclose).1 hB
  intro t i
  exact ⟨low t i, up t i⟩
