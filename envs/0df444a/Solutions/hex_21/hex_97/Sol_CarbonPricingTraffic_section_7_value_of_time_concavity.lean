-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_value_of_time_concavity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:52:36.77905+00:00
-- url     : https://prove2.me/submissions/34230b2e-c57b-4b82-b5a4-0882d03a4ec0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution {I R : Type} [Fintype I] [Fintype R] [Nonempty R]
    (d : I → ℝ) (hd : ∀ i, 0 < d i) (α : I → ℝ) (hα : ∀ i, 0 < α i) (e : R → ℝ) :
    let N : Inst := { I := I, P := fun _ => R, d := d, d_pos := hd }
    ∀ (T : N.Flow → R → ℝ) (lam : ℝ),
      ∀ x ∈ N.WE1 (fun x ip => T x ip.2) (fun ip => e ip.2 / α ip.1) lam,
      ∀ i j k : I, α k < α j → α j < α i → ∀ r s t : R,
        0 < x ⟨i, r⟩ → 0 < x ⟨j, s⟩ → 0 < x ⟨k, t⟩ →
        (α i * T x r + lam * e r) - (α j * T x s + lam * e s) ≤ (α i - α j) * T x s ∧
        (α j - α k) * T x s ≤ (α j * T x s + lam * e s) - (α k * T x t + lam * e t) ∧
        ((α i * T x r + lam * e r) - (α j * T x s + lam * e s)) * (α j - α k) ≤
          ((α j * T x s + lam * e s) - (α k * T x t + lam * e t)) * (α i - α j) := by
  intro N T lam x hx i j k hkj hji r s t hr hs ht
  obtain ⟨-, hw⟩ := hx
  have hc : ∀ (a : I) (q : R), Inst.pricedCost (fun x ip => T x ip.2)
      (N.single (fun ip => e ip.2 / α ip.1)) (fun _ => lam) x ⟨a, q⟩ = T x q + lam * (e q / α a) := by
    intro a q
    simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]
  have w1 := hw i r s hr
  have w2 := hw k t s ht
  change Inst.pricedCost _ _ _ x ⟨i, r⟩ ≤ Inst.pricedCost _ _ _ x ⟨i, s⟩ at w1
  change Inst.pricedCost _ _ _ x ⟨k, t⟩ ≤ Inst.pricedCost _ _ _ x ⟨k, s⟩ at w2
  rw [hc, hc] at w1 w2
  have m1 := mul_le_mul_of_nonneg_left w1 (hα i).le
  have m2 := mul_le_mul_of_nonneg_left w2 (hα k).le
  have f : ∀ (a : ℝ) (q : R), 0 < a → a * (T x q + lam * (e q / a)) = a * T x q + lam * e q := by
    intro a q ha
    field_simp
  rw [f _ _ (hα i), f _ _ (hα i)] at m1
  rw [f _ _ (hα k), f _ _ (hα k)] at m2
  have up : (α i * T x r + lam * e r) - (α j * T x s + lam * e s) ≤ (α i - α j) * T x s := by
    linarith
  have lo : (α j - α k) * T x s ≤ (α j * T x s + lam * e s) - (α k * T x t + lam * e t) := by
    linarith
  refine ⟨up, lo, ?_⟩
  have h1 := mul_le_mul_of_nonneg_right up (by linarith : (0 : ℝ) ≤ α j - α k)
  have h2 := mul_le_mul_of_nonneg_right lo (by linarith : (0 : ℝ) ≤ α i - α j)
  nlinarith
