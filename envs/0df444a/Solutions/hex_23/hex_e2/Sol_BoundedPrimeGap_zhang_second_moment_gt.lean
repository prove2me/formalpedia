-- Prove2me | solution 1 for BoundedPrimeGap.zhang_second_moment_gt
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-14T07:46:22.382234+00:00
-- url     : https://prove2.me/submissions/c70fe10f-1cf3-4474-a80e-d8c39578a5c2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Theorems.hex_d6.hex_9f.Thm_BoundedPrimeGap_zhang_theta_gain


open Filter

set_option maxRecDepth 10000

open BoundedPrimeGap

/-- Pointwise step from the paper's (2.3) to the indicator-form inequality:
    since θ(n+h_i) ≤ log(3x) for n ∈ (x,2x] and h_i ≤ x, the theta-weighted
    S2 is at most log(3x) times the indicator-weighted second moment. -/
lemma zhang_theta_gain_implies_second_moment {k : ℕ} (h : Fin k → ℕ) (R : ℕ)
    (lam : (Fin k → ℕ) → ℝ) {x : ℕ}
    (hx : 1 ≤ x) (hh : ∀ i, h i ≤ x)
    (hgain :
      Real.log (3 * (x : ℝ)) * (∑ n ∈ Finset.Ioc x (2 * x), (zhangW h R lam n)^2)
        < (∑ n ∈ Finset.Ioc x (2 * x),
            (∑ i : Fin k, if (n + h i).Prime then Real.log (n + h i : ℝ) else 0) *
              (zhangW h R lam n)^2)) :
    (∑ n ∈ Finset.Ioc x (2 * x), (zhangW h R lam n)^2) <
    (∑ n ∈ Finset.Ioc x (2 * x),
        (∑ i : Fin k, (if (n + h i).Prime then (1 : ℝ) else 0)) *
          (zhangW h R lam n)^2) := by
  have hlogpos : 0 < Real.log (3 * (x : ℝ)) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < 3 * x)
  have hbound : (∑ n ∈ Finset.Ioc x (2 * x),
          (∑ i : Fin k, if (n + h i).Prime then Real.log (n + h i : ℝ) else 0) *
              (zhangW h R lam n)^2)
      ≤ Real.log (3 * (x : ℝ)) *
        (∑ n ∈ Finset.Ioc x (2 * x),
          (∑ i : Fin k, (if (n + h i).Prime then (1 : ℝ) else 0)) *
            (zhangW h R lam n)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hnle : n ≤ 2 * x := (Finset.mem_Ioc.mp hn).2
    have hterm : (∑ i : Fin k,
            if (n + h i).Prime then Real.log (n + h i : ℝ) else 0)
        ≤ Real.log (3 * (x : ℝ)) *
          (∑ i : Fin k, (if (n + h i).Prime then (1 : ℝ) else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      by_cases hp : (n + h i).Prime
      · simp [hp]
        have hpos : 0 < (n + h i : ℝ) := by
          have : 0 < n + h i := by
            have hnx : x < n := (Finset.mem_Ioc.mp hn).1
            omega
          exact_mod_cast this
        have hle : (n + h i : ℝ) ≤ 3 * (x : ℝ) := by
          have hhi : h i ≤ x := hh i
          have : n + h i ≤ 3 * x := by omega
          exact_mod_cast this
        exact Real.log_le_log hpos hle
      · simp [hp]
    have hsq : 0 ≤ (zhangW h R lam n)^2 := sq_nonneg _
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hterm hsq
  nlinarith

/-- The paper's Theorem 1 analytic core in the platform's GPY language:
    the indicator-form second moment inequality.  Deduced from the single
    Open theta-gain leaf by the elementary comparison θ ≤ log(3x). -/
theorem solution {h : Fin 3500000 → ℕ} (hh : IsAdmissible h) :
    ∀ᶠ x : ℕ in atTop,
      ∃ R : ℕ, ∃ lam : (Fin 3500000 → ℕ) → ℝ,
        (∑ n ∈ Finset.Ioc x (2 * x), (zhangW h R lam n)^2)
        <
        (∑ n ∈ Finset.Ioc x (2 * x),
          (∑ i : Fin 3500000, (if (n + h i).Prime then (1 : ℝ) else 0)) *
            (zhangW h R lam n)^2) := by
  let M : ℕ := Finset.univ.sup h
  have hM : ∀ᶠ x : ℕ in atTop, 1 ≤ x ∧ M ≤ x := by
    filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 1] with x hxM hx1
    exact ⟨hx1, hxM⟩
  filter_upwards [zhang_theta_gain hh, hM] with x htheta hx
  rcases htheta with ⟨R, lam, htheta⟩
  refine ⟨R, lam, ?_⟩
  apply zhang_theta_gain_implies_second_moment h R lam hx.1 ?_ htheta
  intro i
  have hi_le : h i ≤ M := Finset.le_sup (s := (Finset.univ : Finset (Fin 3500000))) (f := h) (Finset.mem_univ i)
  exact le_trans hi_le hx.2

