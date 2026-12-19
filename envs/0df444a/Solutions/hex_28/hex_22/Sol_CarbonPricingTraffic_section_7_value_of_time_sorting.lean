-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_value_of_time_sorting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:39:41.741275+00:00
-- url     : https://prove2.me/submissions/2a5a9b8a-47b0-40af-b72e-e6dd4091d089

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution {I R : Type} [Fintype I] [Fintype R] [Nonempty R]
    (d : I → ℝ) (hd : ∀ i, 0 < d i) (α : I → ℝ) (hα : ∀ i, 0 < α i) (e : R → ℝ) :
    let N : Inst := { I := I, P := fun _ => R, d := d, d_pos := hd }
    ∀ (T : N.Flow → R → ℝ) (lam : ℝ), 0 < lam →
      ∀ x ∈ N.WE1 (fun x ip => T x ip.2) (fun ip => e ip.2 / α ip.1) lam,
      ∀ i k : I, α k < α i →
        (∀ r s : R, 0 < x ⟨i, r⟩ → 0 < x ⟨k, s⟩ → T x r ≤ T x s ∧ e s ≤ e r) ∧
        d i * ∑ s : R, e s * x ⟨k, s⟩ ≤ d k * ∑ r : R, e r * x ⟨i, r⟩ := by
  intro N T lam hlam x hx i k hik
  obtain ⟨⟨hx0, hxd⟩, hw⟩ := hx
  have hc : ∀ (j : I) (r : R), Inst.pricedCost (fun x ip => T x ip.2) (N.single (fun ip => e ip.2 / α ip.1))
      (fun _ => lam) x ⟨j, r⟩ = T x r + lam * (e r / α j) := by
    intro j r
    simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]
  have hαi := hα i
  have hαk := hα k
  have part1 : ∀ r s : R, 0 < x ⟨i, r⟩ → 0 < x ⟨k, s⟩ → T x r ≤ T x s ∧ e s ≤ e r := by
    intro r s hr hs
    have w1 := hw i r s hr
    have w2 := hw k s r hs
    change Inst.pricedCost _ _ _ x ⟨i, r⟩ ≤ Inst.pricedCost _ _ _ x ⟨i, s⟩ at w1
    change Inst.pricedCost _ _ _ x ⟨k, s⟩ ≤ Inst.pricedCost _ _ _ x ⟨k, r⟩ at w2
    rw [hc, hc] at w1 w2
    -- (e_s − e_r)(1/α_k − 1/α_i) ≤ 0 with 1/α_k > 1/α_i
    have hinv : 1 / α i < 1 / α k := one_div_lt_one_div_of_lt hαk hik
    have key : lam * (e s - e r) * (1 / α k - 1 / α i) ≤ 0 := by
      have e1 : lam * (e r / α i) = lam * e r * (1 / α i) := by ring
      have e2 : lam * (e s / α i) = lam * e s * (1 / α i) := by ring
      have e3 : lam * (e r / α k) = lam * e r * (1 / α k) := by ring
      have e4 : lam * (e s / α k) = lam * e s * (1 / α k) := by ring
      rw [e1, e2] at w1
      rw [e3, e4] at w2
      nlinarith
    have hes : e s ≤ e r := by
      by_contra hcon
      push Not at hcon
      have : 0 < lam * (e s - e r) * (1 / α k - 1 / α i) :=
        mul_pos (mul_pos hlam (by linarith)) (by linarith)
      linarith
    refine ⟨?_, hes⟩
    have : lam * (e r / α i) - lam * (e s / α i) = lam * (e r - e s) / α i := by ring
    have hnn : 0 ≤ lam * (e r - e s) / α i :=
      div_nonneg (mul_nonneg hlam.le (by linarith)) hαi.le
    linarith
  refine ⟨part1, ?_⟩
  -- double sum: ∑_r ∑_s x_{i,r} x_{k,s} (e_r − e_s) ≥ 0
  have hdi : ∑ r : R, x ⟨i, r⟩ = d i := hxd i
  have hdk : ∑ s : R, x ⟨k, s⟩ = d k := hxd k
  have hdouble : 0 ≤ ∑ r : R, ∑ s : R, x ⟨i, r⟩ * x ⟨k, s⟩ * (e r - e s) := by
    refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => ?_
    rcases (hx0 ⟨i, r⟩).lt_or_eq with hr | hr
    · rcases (hx0 ⟨k, s⟩).lt_or_eq with hs | hs
      · exact mul_nonneg (mul_nonneg hr.le hs.le) (by linarith [(part1 r s hr hs).2])
      · rw [← hs]; ring_nf; exact le_rfl
    · rw [← hr]; ring_nf; exact le_rfl
  have hexp : ∑ r : R, ∑ s : R, x ⟨i, r⟩ * x ⟨k, s⟩ * (e r - e s) =
      d k * ∑ r : R, e r * x ⟨i, r⟩ - d i * ∑ s : R, e s * x ⟨k, s⟩ := by
    have h1 : ∑ r : R, ∑ s : R, x ⟨i, r⟩ * x ⟨k, s⟩ * (e r - e s) =
        ∑ r : R, (e r * x ⟨i, r⟩) * ∑ s : R, x ⟨k, s⟩ -
          ∑ r : R, x ⟨i, r⟩ * ∑ s : R, e s * x ⟨k, s⟩ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h1, hdk, ← Finset.sum_mul, ← Finset.sum_mul, hdi]
    ring
  linarith
