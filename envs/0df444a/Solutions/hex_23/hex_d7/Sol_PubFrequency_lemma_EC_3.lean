-- Prove2me | solution 1 for PubFrequency.lemma_EC_3
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-29T02:35:02.023543+00:00
-- url     : https://prove2.me/submissions/949c027e-3757-4c4e-841a-e716021f3a63

import Mathlib
import Definitions.hex_7d.hex_c8.Def_PubFrequency_PublishingGame

open PubFrequency

namespace P2MHole01_3893c024
theorem solution (α k u₂ : ℝ) (hα : (0 : ℝ) < α) (hk : (0 : ℝ) < k) (hαk : α * k < (1 / 2 : ℝ))
  (h0₂ : (0 : ℝ) < u₂) (ha : (1 : ℝ) < α * u₂) :
  Feasible ((2 : ℝ) * u₂) u₂ ∧ pay α k ((2 : ℝ) * u₂) u₂ > -k / u₂ := by
  constructor
  · constructor
    · nlinarith
    · exact Or.inr (Or.inr le_rfl)
  · have hlt : u₂ < 2 * u₂ := by nlinarith
    have hno : ¬ 2 * u₂ < u₂ := by nlinarith
    have hshort2 : ¬ α * (2 * u₂) ≤ 1 := by nlinarith
    have hshort : ¬ α * u₂ ≤ 1 := not_le_of_gt ha
    simp only [pay, slowPay]
    simp [hlt, hno, hshort, hshort2]
    rw [slowEC48]
    field_simp
    nlinarith
end P2MHole01_3893c024

/-- Equal-cycle case: if the two equilibrium cycles are equal (`u₁ = u₂`) and the fast cycle is
    above the steady-state threshold (`α u₂ > 1`), then slowing down to `2 * u₂` is a feasible
    deviation that strictly raises the fast firm's payoff (the slow-(EC.48) branch). -/
theorem case_eq (α k u₂ : ℝ) (hα : 0 < α) (hk : 0 < k) (hαk : α * k < 1 / 2)
    (h0₂ : 0 < u₂) (ha : 1 < α * u₂) :
    Feasible (2 * u₂) u₂ ∧ pay α k (2 * u₂) u₂ > -k / u₂ := by
  (first | exact P2MHole01_3893c024.solution α k u₂ hα hk hαk h0₂ ha | (apply P2MHole01_3893c024.solution <;> assumption))

namespace P2MHole02_0b5b6ad6
/-- v = 1/α is positive. -/
theorem sol_hv0 (α : ℝ) (hα : 0 < α) : 0 < 1 / α := by
  exact div_pos (by norm_num) hα

/-- 1/α < u₁, from 1 < α*u₁. -/
theorem sol_hinvu1 (α u₁ : ℝ) (hα : 0 < α) (ha : 1 < α * u₁) : 1 / α < u₁ := by
  have hne : α ≠ 0 := ne_of_gt hα
  have h : (1 / α) * α < u₁ * α := by
    have hL : (1 / α) * α = 1 := by field_simp [hne]
    rw [hL]
    nlinarith [ha]
  exact lt_of_mul_lt_mul_right h (le_of_lt hα)

/-- α*u₂ > 1, from 1 < α*u₁ and u₁ < u₂. -/
theorem sol_hu2 (α u₁ u₂ : ℝ) (hα : 0 < α) (h1 : u₁ < u₂) (ha : 1 < α * u₁) :
    1 < α * u₂ := by
  have h : α * u₁ < α * u₂ := mul_lt_mul_of_pos_left h1 hα
  linarith

/-- 3 < 2*α*u₂, from 1 < α*u₁ and 2*u₁ ≤ u₂. -/
theorem sol_h3lt (α u₁ u₂ : ℝ) (hα : 0 < α) (h2 : 2 * u₁ ≤ u₂) (ha : 1 < α * u₁) :
    3 < 2 * α * u₂ := by
  have hnonneg : 0 ≤ 2 * α := by positivity
  have h : 2 * α * (2 * u₁) ≤ 2 * α * u₂ := mul_le_mul_of_nonneg_left h2 hnonneg
  have hlt : 4 * (α * u₁) ≤ 2 * α * u₂ := by
    calc
      4 * (α * u₁) = 2 * α * (2 * u₁) := by ring
      _ ≤ 2 * α * u₂ := h
  have h4 : 4 ≤ 4 * (α * u₁) := by nlinarith [ha]
  have h34 : (3 : ℝ) < 4 := by norm_num
  linarith

/-- The fastEC3 branch test (1/α ≤ (4 - 2*α*u₂)/α) is false; equivalently (4 - 2*α*u₂)/α < 1/α. -/
theorem sol_hlt (α u₂ : ℝ) (hα : 0 < α) (h3lt : 3 < 2 * α * u₂) :
    (4 - 2 * α * u₂) / α < 1 / α := by
  have hne : α ≠ 0 := ne_of_gt hα
  have hlt0 : 4 - 2 * α * u₂ < 1 := by linarith [h3lt]
  have hL : ((4 - 2 * α * u₂) / α) * α = 4 - 2 * α * u₂ := by field_simp [hne]
  have hR : (1 / α) * α = 1 := by field_simp [hne]
  have hm : ((4 - 2 * α * u₂) / α) * α < (1 / α) * α := by
    rw [hL, hR]
    exact hlt0
  exact lt_of_mul_lt_mul_right hm (le_of_lt hα)

/-- k < 1/(2*α), from α*k < 1/2. -/
theorem sol_hklt (α k : ℝ) (hα : 0 < α) (hαk : α * k < 1 / 2) : k < 1 / (2 * α) := by
  have hne : α ≠ 0 := ne_of_gt hα
  have hR : (1 / (2 * α)) * α = 1 / 2 := by field_simp [hne]
  have hm : k * α < (1 / (2 * α)) * α := by
    calc
      k * α = α * k := by ring
      _ < 1 / 2 := hαk
      _ = (1 / (2 * α)) * α := by rw [hR]
  exact lt_of_mul_lt_mul_right hm (le_of_lt hα)

/-- Feasible (1/α) u₂. -/
theorem sol_hfeas (α k u₁ u₂ : ℝ) (hα : 0 < α) (h1 : u₁ < u₂) (h2 : 2 * u₁ ≤ u₂) (ha : 1 < α * u₁) :
    Feasible (1 / α) u₂ := by
  have hv0 : 0 < 1 / α := sol_hv0 α hα
  have hinvu1 : 1 / α < u₁ := sol_hinvu1 α u₁ hα ha
  have hlt2 : 2 * (1 / α) < u₂ := by
    calc
      2 * (1 / α) < 2 * u₁ := mul_lt_mul_of_pos_left hinvu1 (by norm_num)
      _ ≤ u₂ := h2
  exact ⟨hv0, Or.inr (Or.inl (le_of_lt hlt2))⟩

/-- The current payoff pay(u₁,u₂) = fastEC48 = 1/(2α)*(1/u₁ - 1/u₂) - k/u₁. -/
theorem sol_hP (α k u₁ u₂ : ℝ) (h1 : u₁ < u₂) (hu2 : 1 < α * u₂) (ha : 1 < α * u₁) :
    pay α k u₁ u₂ = 1 / (2 * α) * (1 / u₁ - 1 / u₂) - k / u₁ := by
  unfold pay fastPay fastEC48
  rw [if_pos h1]
  rw [if_neg (not_le.mpr hu2)]
  rw [if_neg (not_le.mpr ha)]

/-- The deviation payoff pay(1/α,u₂) = 1/2 - 1/(2αu₂) - k*α. -/
theorem sol_hQ (α k u₂ : ℝ) (hα : 0 < α) (hlt : (4 - 2 * α * u₂) / α < 1 / α) (hu2 : 1 < α * u₂)
    (h1lt : 1 / α < u₂) : pay α k (1 / α) u₂ = 1 / 2 - 1 / (2 * α * u₂) - k * α := by
  unfold pay fastPay fastEC3
  rw [if_pos h1lt]
  rw [if_neg (not_le.mpr hu2)]
  have hne : α ≠ 0 := ne_of_gt hα
  rw [if_pos (by rw [mul_one_div, div_self hne])]
  rw [if_neg (not_le.mpr hlt)]
  have hu2ne : u₂ ≠ 0 := by
    contrapose! hu2
    rw [hu2]
    nlinarith [hα]
  have hA : α * (1 / α) = 1 := by rw [mul_one_div, div_self hne]
  rw [hA]
  field_simp [hne, hu2ne]
  ring

/-- 1/u₁ < α, from 1 < α*u₁. -/
theorem sol_hmu (α u₁ : ℝ) (h0₁ : 0 < u₁) (ha : 1 < α * u₁) : 1 / u₁ < α := by
  have h : (1 / u₁) * u₁ < α * u₁ := by
    have hne : u₁ ≠ 0 := ne_of_gt h0₁
    have hL : (1 / u₁) * u₁ = 1 := by field_simp [hne]
    rw [hL]
    exact ha
  exact lt_of_mul_lt_mul_right h (le_of_lt h0₁)

/-- (k - 1/(2α))/u₁ > (k - 1/(2α))*α. -/
theorem sol_hkey (α k u₁ : ℝ) (h0₁ : 0 < u₁) (hα : 0 < α) (hm : α * k < 1 / 2) (hmu : 1 / u₁ < α) :
    (k - 1 / (2 * α)) / u₁ > (k - 1 / (2 * α)) * α := by
  have hc : k - 1 / (2 * α) < 0 := sub_lt_zero.2 (sol_hklt α k hα hm)
  have a : 0 < -(k - 1 / (2 * α)) := by linarith [hc]
  have b : 0 < α - 1 / u₁ := by linarith [hmu]
  have heq : (k - 1 / (2 * α)) * (1 / u₁ - α) = (-(k - 1 / (2 * α))) * (α - 1 / u₁) := by ring
  have hprod : 0 < (k - 1 / (2 * α)) * (1 / u₁ - α) := by
    rw [heq]
    exact mul_pos a b
  have hne : u₁ ≠ 0 := ne_of_gt h0₁
  have hdiff : (k - 1 / (2 * α)) / u₁ - (k - 1 / (2 * α)) * α =
      (k - 1 / (2 * α)) * (1 / u₁ - α) := by
    field_simp [hne]
  refine sub_pos.mp ?_
  rw [hdiff]
  exact hprod

/-- Q - P > 0, where P = 1/(2α)*(1/u₁ - 1/u₂) - k/u₁ and Q = 1/2 - 1/(2αu₂) - kα. -/
theorem sol_hfinal (α k u₁ u₂ : ℝ) (hα : 0 < α) (hk : 0 < k) (hαk : α * k < 1 / 2)
    (h0₁ : 0 < u₁) (h1 : u₁ < u₂) (h2 : 2 * u₁ ≤ u₂) (ha : 1 < α * u₁)
    (hP : pay α k u₁ u₂ = 1 / (2 * α) * (1 / u₁ - 1 / u₂) - k / u₁)
    (hQ : pay α k (1 / α) u₂ = 1 / 2 - 1 / (2 * α * u₂) - k * α) :
    pay α k (1 / α) u₂ > pay α k u₁ u₂ := by
  rw [hQ, hP]
  have hmu : 1 / u₁ < α := sol_hmu α u₁ h0₁ ha
  have hkey := sol_hkey α k u₁ h0₁ hα hαk hmu
  have hne : α ≠ 0 := ne_of_gt hα
  have hdiff : (1 / 2 - 1 / (2 * α * u₂) - k * α) - (1 / (2 * α) * (1 / u₁ - 1 / u₂) - k / u₁) =
      1 / 2 - k * α + (k - 1 / (2 * α)) / u₁ := by
    field_simp [hne]
    ring
  refine sub_pos.mp ?_
  rw [hdiff]
  calc
    1 / 2 - k * α + (k - 1 / (2 * α)) / u₁ > 1 / 2 - k * α + (k - 1 / (2 * α)) * α := by
      linarith [hkey]
    _ = 0 := by
      have hsum : (k - 1 / (2 * α)) * α = k * α - 1 / 2 := by
        field_simp [hne]
      rw [hsum]
      ring

theorem solution (α k u₁ u₂ : ℝ) (hα : (0 : ℝ) < α) (hk : (0 : ℝ) < k) (hαk : α * k < (1 / 2 : ℝ))
  (h0₁ : (0 : ℝ) < u₁) (h1 : u₁ < u₂) (h2 : (2 : ℝ) * u₁ ≤ u₂) (ha : (1 : ℝ) < α * u₁) :
  ∃ (v : ℝ), Feasible v u₂ ∧ pay α k v u₂ > pay α k u₁ u₂ := by
  have hv0 : 0 < 1 / α := sol_hv0 α hα
  have hinvu1 : 1 / α < u₁ := sol_hinvu1 α u₁ hα ha
  have hu2 : 1 < α * u₂ := sol_hu2 α u₁ u₂ hα h1 ha
  have h3lt : 3 < 2 * α * u₂ := sol_h3lt α u₁ u₂ hα h2 ha
  have hlt : (4 - 2 * α * u₂) / α < 1 / α := sol_hlt α u₂ hα h3lt
  have hklt : k < 1 / (2 * α) := sol_hklt α k hα hαk
  have hfeas : Feasible (1 / α) u₂ := sol_hfeas α k u₁ u₂ hα h1 h2 ha
  have hP : pay α k u₁ u₂ = 1 / (2 * α) * (1 / u₁ - 1 / u₂) - k / u₁ := sol_hP α k u₁ u₂ h1 hu2 ha
  have hQ : pay α k (1 / α) u₂ = 1 / 2 - 1 / (2 * α * u₂) - k * α :=
    sol_hQ α k u₂ hα hlt hu2 (by linarith [hinvu1, h1])
  have hcmp : pay α k (1 / α) u₂ > pay α k u₁ u₂ :=
    sol_hfinal α k u₁ u₂ hα hk hαk h0₁ h1 h2 ha hP hQ
  refine ⟨1 / α, ⟨hfeas, ?_⟩⟩
  exact hcmp
end P2MHole02_0b5b6ad6

-- riskiest
/-- Strict-cycle case: if `u₁ < u₂`, `2 * u₁ ≤ u₂`, and the fast cycle is above the
    steady-state threshold (`α u₁ > 1`), then a faster feasible cycle is strictly profitable for
    the fast firm (the fast-(EC.48) branch, decreasing in the own cycle). -/
theorem case_strict (α k u₁ u₂ : ℝ) (hα : 0 < α) (hk : 0 < k) (hαk : α * k < 1 / 2)
    (h0₁ : 0 < u₁) (h1 : u₁ < u₂) (h2 : 2 * u₁ ≤ u₂) (ha : 1 < α * u₁) :
    ∃ v, Feasible v u₂ ∧ pay α k v u₂ > pay α k u₁ u₂ := by
  (first | exact P2MHole02_0b5b6ad6.solution α k u₁ u₂ hα hk hαk h0₁ h1 h2 ha | (apply P2MHole02_0b5b6ad6.solution <;> assumption))

/-- **Lemma EC.3**, Chen–Roels, *Fast or Slow? Competing on Publication Frequency*, SSRN 3986163
(INSEAD WP 2021/74/TOM), p. ec2 (PDF 31): "Suppose that u∗1 ≤ u∗2. Then, αu∗1 ≤ 1." Here
`(u₁, u₂)` is any pure-strategy equilibrium of the publishing game (10) with `α > 0`, `k > 0`,
`α k < 1/2`. -/
theorem solution (α k : ℝ) (hα : 0 < α) (hk : 0 < k) (hαk : α * k < 1 / 2)
    (u₁ u₂ : ℝ) (heq : IsPubEq α k u₁ u₂) (hle : u₁ ≤ u₂) :
    α * u₁ ≤ 1 := by
  by_contra h
  push Not at h
  have h0₁ : 0 < u₁ := (heq.1).1
  have h0₂ : 0 < u₂ := (heq.2.1).1
  rcases (heq.1).2 with (h_eq | h_le | h_gt)
  · -- u₁ = u₂ : deviate to 2*u₂ (slow-(EC.48) branch)
    rw [h_eq] at h
    have hv := case_eq α k u₂ hα hk hαk h0₂ h
    have hmax := heq.2.2.1 (2 * u₂) hv.1
    have hcur : pay α k u₁ u₂ = -k / u₂ := by
      simp [pay, h_eq]
    linarith [hv.2, hmax, hcur]
  · -- 2*u₁ ≤ u₂ (with u₁ < u₂): a faster cycle is profitable
    have h1 : u₁ < u₂ := by
      by_contra h₁
      have hge : u₂ ≤ u₁ := not_lt.mp h₁
      nlinarith [hle, hge, h_le, h0₁]
    have hv := case_strict α k u₁ u₂ hα hk hαk h0₁ h1 h_le h
    rcases hv with ⟨v, hvf, hvgt⟩
    have hmax := heq.2.2.1 v hvf
    linarith [hvgt, hmax]
  · -- 2*u₂ ≤ u₁ is impossible given u₁ ≤ u₂ and u₂ > 0
    nlinarith [h_gt, hle, h0₂]
