-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_lc_two_cubic
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:26:47.343815+00:00
-- url     : https://prove2.me/submissions/75106c6e-7be3-4c1f-bd0c-beb412870e62
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_4c.hex_24.Thm_OfflineStochMatch_Attenuation_side_lc_two_budget

namespace OfflineStochMatch.Attenuation.BudgetAux

/-- Integration by parts for the cubic form: with `L(v) = vK - Σ_{k<6} m_k v^{k+1}/(k+1)` and
`H + Π = Σ_{k<6} m_k v^k`,
`∫ e^{-vK} H P₃(L) = 1 - e^{-K} P₄(L 1) - (K/24) ∫ e^{-vK} L⁴ - ∫ e^{-vK} Π P₃(L)`. -/
lemma budget_identity (K : ℝ) (m : ℕ → ℝ) (L H Pk : ℝ → ℝ)
    (hL : ∀ v, L v = v * K - ∑ k ∈ Finset.range 6, v ^ (k + 1) * m k / (k + 1))
    (hHP : ∀ v, H v + Pk v = ∑ k ∈ Finset.range 6, v ^ k * m k)
    (hPc : Continuous Pk) :
    (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * H v * (1 + L v + L v ^ 2 / 2 + L v ^ 3 / 6))
      = 1 - Real.exp (-K) * (1 + L 1 + L 1 ^ 2 / 2 + L 1 ^ 3 / 6 + L 1 ^ 4 / 24)
        - K / 24 * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * L v ^ 4)
        - (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * Pk v * (1 + L v + L v ^ 2 / 2 + L v ^ 3 / 6)) := by
  have hLf : L = fun v => v * K - ∑ k ∈ Finset.range 6, v ^ (k + 1) * m k / (k + 1) := funext hL
  have hHf : H = fun v => ∑ k ∈ Finset.range 6, v ^ k * m k - Pk v := by
    funext v; linarith [hHP v]
  have hLc : Continuous L := by rw [hLf]; fun_prop
  have hHc : Continuous H := by rw [hHf]; fun_prop
  -- derivative of L
  have hLd : ∀ x : ℝ, HasDerivAt L (K - ∑ k ∈ Finset.range 6, x ^ k * m k) x := by
    intro x
    have hs := HasDerivAt.fun_sum (u := Finset.range 6)
      (A := fun k v => v ^ (k + 1) * m k / (k + 1))
      (A' := fun k => ((k + 1 : ℕ) : ℝ) * x ^ k * m k / (k + 1))
      (fun k _ => ((hasDerivAt_pow (k + 1) x).mul_const (m k)).div_const _)
    have hs' : HasDerivAt (fun v => ∑ k ∈ Finset.range 6, v ^ (k + 1) * m k / (k + 1))
        (∑ k ∈ Finset.range 6, x ^ k * m k) x := by
      refine hs.congr_deriv (Finset.sum_congr rfl (fun k _ => ?_))
      have : ((k : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp
    have h1 : HasDerivAt (fun v : ℝ => v * K) K x := by
      simpa using (hasDerivAt_id' x).mul_const K
    rw [hLf]; exact h1.fun_sub hs'
  -- derivative of e^{-vK} P₄(L v)
  have hE : ∀ x : ℝ, HasDerivAt (fun v : ℝ => -(v * K)) (-K) x := by
    intro x; simpa using ((hasDerivAt_id' x).mul_const K).fun_neg
  have hg : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun v => Real.exp (-(v * K)) * (1 + L v + L v ^ 2 / 2 + L v ^ 3 / 6 + L v ^ 4 / 24))
      (-(Real.exp (-(x * K)) * (∑ k ∈ Finset.range 6, x ^ k * m k) *
          (1 + L x + L x ^ 2 / 2 + L x ^ 3 / 6))
        - K / 24 * (Real.exp (-(x * K)) * L x ^ 4)) x := by
    intro x _
    have hl := hLd x
    have hP : HasDerivAt (fun v => 1 + L v + L v ^ 2 / 2 + L v ^ 3 / 6 + L v ^ 4 / 24)
        ((K - ∑ k ∈ Finset.range 6, x ^ k * m k) * (1 + L x + L x ^ 2 / 2 + L x ^ 3 / 6)) x := by
      have h2 := (hl.fun_pow 2).div_const 2
      have h3 := (hl.fun_pow 3).div_const 6
      have h4 := (hl.fun_pow 4).div_const 24
      refine ((((hasDerivAt_const x (1 : ℝ)).fun_add hl).fun_add h2).fun_add h3 |>.fun_add h4).congr_deriv ?_
      push_cast; ring
    exact ((hE x).exp.fun_mul hP).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x => -(Real.exp (-(x * K)) * (∑ k ∈ Finset.range 6, x ^ k * m k) *
          (1 + L x + L x ^ 2 / 2 + L x ^ 3 / 6))
        - K / 24 * (Real.exp (-(x * K)) * L x ^ 4)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg hint
  have hi1 : IntervalIntegrable (fun x => Real.exp (-(x * K)) * (∑ k ∈ Finset.range 6, x ^ k * m k) *
          (1 + L x + L x ^ 2 / 2 + L x ^ 3 / 6)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have hi2 : IntervalIntegrable (fun x => Real.exp (-(x * K)) * L x ^ 4) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul] at hftc
  rotate_left
  · exact hi1.neg
  · exact hi2.const_mul _
  have hL0 : L 0 = 0 := by rw [hL]; simp
  rw [hL0] at hftc
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul] at hftc
  -- split H = S - Pk
  have hsplit : (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * H v * (1 + L v + L v ^ 2 / 2 + L v ^ 3 / 6))
      = (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (∑ k ∈ Finset.range 6, v ^ k * m k) *
          (1 + L v + L v ^ 2 / 2 + L v ^ 3 / 6))
        - (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * Pk v * (1 + L v + L v ^ 2 / 2 + L v ^ 3 / 6)) := by
    rw [← intervalIntegral.integral_sub hi1 (by apply Continuous.intervalIntegrable; fun_prop)]
    apply intervalIntegral.integral_congr; intro v _
    simp only [hHf]; ring
  rw [hsplit]
  norm_num at hftc ⊢
  linarith

lemma exp_int (K : ℝ) : K * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K))) = 1 - Real.exp (-K) := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun v : ℝ => -Real.exp (-(v * K))) (K * Real.exp (-(x * K))) x := by
    intro x _
    have h1 : HasDerivAt (fun v : ℝ => -(v * K)) (-K) x := by
      simpa using ((hasDerivAt_id' x).mul_const K).fun_neg
    exact (h1.exp).fun_neg.congr_deriv (by ring)
  have hi : IntervalIntegrable (fun x : ℝ => K * Real.exp (-(x * K))) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_const_mul] at this
  rw [this]; simp; ring

end OfflineStochMatch.Attenuation.BudgetAux

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.BudgetAux in
theorem solution {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1)
    (L H : ℝ → ℝ)
    (hL : ∀ v, L v = v * K - ∑ k ∈ Finset.range 6, v ^ (k + 1) * (∑ g ∈ D, a g ^ (k + 1)) / (k + 1))
    (hH : ∀ v, H v = ∑ f ∈ D, (1 - p f) * ∑ k ∈ Finset.range 6, a f ^ (k + 1) * v ^ k) :
    0 ≤ (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * H v * (1 + L v + L v ^ 2 / 2 + L v ^ 3 / 6))
      - (∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1,
          Real.exp (-(v * ∑ g ∈ D, a g) - v ^ 2 * (∑ g ∈ D, a g ^ 2) / 2) * (v * a f) ^ 6
            / (1 - v * a f))
      - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by
  have key := side_lc_two_budget D a p hp ha R c K Θ hR hc hK hΘ hbud L H hL hH
    (fun v => ∑ f ∈ D, p f * ∑ k ∈ Finset.range 6, a f ^ (k + 1) * v ^ k) (fun v => rfl)
  have hid := budget_identity K (fun k => ∑ g ∈ D, a g ^ (k + 1)) L H
    (fun v => ∑ f ∈ D, p f * ∑ k ∈ Finset.range 6, a f ^ (k + 1) * v ^ k) hL
    (fun v => by
      have hq : ∀ (q X : ℝ), (1 - q) * X + q * X = X := fun q X => by ring
      rw [hH, ← Finset.sum_add_distrib]
      simp_rw [hq]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro g _
      ring)
    (by fun_prop)
  have hpsi := exp_int K
  linarith
