-- Prove2me | solution 1 for CrossLicensing.Innovation.equation_2
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:03:58.918032+00:00
-- url     : https://prove2.me/submissions/d4080682-385b-4fd6-9de8-c7686227beca

import Mathlib
import Definitions.hex_b4.hex_a4.Def_CrossLicensing_Innovation_Model

open CrossLicensing.Innovation

namespace A_Cross

lemma br (c q : ℝ) (hq : 0 ≤ q) :
    (∀ y : ℝ, 0 ≤ y → (c - y) * y ≤ (c - q) * q) ↔ q = max (c / 2) 0 := by
  constructor
  · intro h
    rcases le_or_gt 0 c with hc | hc
    · have := h (c / 2) (by linarith)
      rw [max_eq_left (by linarith)]
      nlinarith [sq_nonneg (q - c / 2)]
    · have := h 0 le_rfl
      rw [max_eq_right (by linarith)]
      rcases eq_or_lt_of_le hq with h0 | h0
      · exact h0.symm
      · nlinarith
  · rintro rfl y hy
    rcases le_or_gt 0 c with hc | hc
    · rw [max_eq_left (by linarith)]; nlinarith [sq_nonneg (y - c / 2)]
    · rw [max_eq_right (by linarith)]; nlinarith

lemma ne_iff (β T1 T2 r : ℝ) (q1 q2 : NNReal) :
    IsQuantityEquilibrium β T1 T2 r q1 q2 ↔
      ((q1 : ℝ) = max ((qual1 β T1 T2 - r - q2) / 2) 0 ∧
        (q2 : ℝ) = max ((qual2 β T1 T2 - r - q1) / 2) 0) := by
  unfold IsQuantityEquilibrium CompetingChains.Cournot.IsPureNash quantityPayoff1 quantityPayoff2
    mfrProfit1 mfrProfit2
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(br _ _ (NNReal.coe_nonneg q1)).1 (fun y hy => ?_), (br _ _ (NNReal.coe_nonneg q2)).1 (fun y hy => ?_)⟩
    · have := h1 (Real.toNNReal y)
      rw [Real.coe_toNNReal y hy] at this; unfold qual1; linear_combination this
    · have := h2 (Real.toNNReal y)
      rw [Real.coe_toNNReal y hy] at this; unfold qual2; linear_combination this
  · rintro ⟨e1, e2⟩
    have g1 := (br _ _ (NNReal.coe_nonneg q1)).2 e1
    have g2 := (br _ _ (NNReal.coe_nonneg q2)).2 e2
    refine ⟨fun y => ?_, fun y => ?_⟩
    · have := g1 y (NNReal.coe_nonneg y); unfold qual1 at this; linear_combination this
    · have := g2 y (NNReal.coe_nonneg y); unfold qual2 at this; linear_combination this

end A_Cross

theorem solution (β T1 T2 r : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hT1 : 0 ≤ T1)
    (hT2 : 0 ≤ T2) (hr : 0 ≤ r) :
    0 ≤ (quantities β T1 T2 r).1 ∧ 0 ≤ (quantities β T1 T2 r).2 ∧
    ∀ q1 q2 : NNReal,
      IsQuantityEquilibrium β T1 T2 r q1 q2 ↔ ((q1 : ℝ), (q2 : ℝ)) = quantities β T1 T2 r := by
  simp only [A_Cross.ne_iff]
  have ha : 1 ≤ qual1 β T1 T2 := by unfold qual1; nlinarith
  unfold quantities
  simp only []
  generalize qual1 β T1 T2 = a at *
  generalize qual2 β T1 T2 = b
  refine ⟨?_, ?_, fun q1 q2 => ?_⟩
  · split_ifs <;> simp only [] <;> rcases min_cases a b with m | m <;>
      rcases max_cases a b with M | M <;> linarith
  · split_ifs <;> simp only [] <;> rcases min_cases a b with m | m <;>
      rcases max_cases a b with M | M <;> linarith
  · have hx := (NNReal.coe_nonneg q1)
    have hy := (NNReal.coe_nonneg q2)
    generalize (q1 : ℝ) = x at *
    generalize (q2 : ℝ) = y at *
    constructor
    · rintro ⟨e1, e2⟩
      split_ifs <;> rcases min_cases a b with ⟨m1, m2⟩ | ⟨m1, m2⟩ <;>
        rcases max_cases a b with ⟨M1, M2⟩ | ⟨M1, M2⟩ <;>
        rcases max_cases ((a - r - y) / 2) 0 with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;>
        rcases max_cases ((b - r - x) / 2) 0 with ⟨v1, v2⟩ | ⟨v1, v2⟩ <;>
        simp only [Prod.mk.injEq] <;>
        first | (exfalso; linarith) | (refine ⟨?_, ?_⟩ <;> linarith)
    · intro h
      split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h <;>
        rcases min_cases a b with ⟨m1, m2⟩ | ⟨m1, m2⟩ <;>
        rcases max_cases a b with ⟨M1, M2⟩ | ⟨M1, M2⟩ <;>
        rcases max_cases ((a - r - y) / 2) 0 with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;>
        rcases max_cases ((b - r - x) / 2) 0 with ⟨v1, v2⟩ | ⟨v1, v2⟩ <;>
        first | (exfalso; linarith) | (refine ⟨?_, ?_⟩ <;> linarith)
