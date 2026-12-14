-- Prove2me | solution 1 for RecallTesting.Duopoly.payoffs_rival_tests
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:04.741831+00:00
-- url     : https://prove2.me/submissions/490e8aae-f515-4aab-88ac-2073b9595a85

import Mathlib
import Definitions.hex_13.hex_d2.Def_RecallTesting_Duopoly_Model

open RecallTesting.Duopoly MeasureTheory

private lemma profits {H L : ℝ} (hL : 0 < L) (hLH : L < H) :
    periodProfit H L = 4 * H ^ 2 * (H - L) / (4 * H - L) ^ 2 ∧
    periodProfit L H = L * H * (H - L) / (4 * H - L) ^ 2 := by
  let p := eqPrice H L
  let q := eqPrice L H
  let r := (H - L) / (4 * H - L)
  let s := (2 * H - L) / (4 * H - L)
  have hd : 0 < 4 * H - L := by linarith
  have hg : 0 < H - L := sub_pos.mpr hLH
  have hr : 0 < r := div_pos hg hd
  have hrs : r < s := (div_lt_div_iff_of_pos_right hd).mpr (by linarith)
  have hs : s < 1 := (div_lt_one hd).mpr (by linarith)
  have hp : p = 2 * H * (H - L) / (4 * H - L) := by simp [p, eqPrice, hLH]
  have hq : q = L * (H - L) / (4 * H - L) := by
    simp [q, eqPrice, hLH, not_lt.mpr hLH.le]
  have hdiff : p - q = s * (H - L) := by rw [hp, hq]; unfold s; ring
  have low (x : ℝ) : 0 ≤ x * L - q ↔ r ≤ x := by
    rw [sub_nonneg, show q = r * L by rw [hq]; unfold r; ring, mul_le_mul_iff_left₀ hL]
  have high (x : ℝ) : x * L - q < x * H - p ↔ s < x := by
    conv_rhs => rw [← mul_lt_mul_iff_left₀ hg]
    constructor <;> intro h <;> linarith only [hdiff, h]
  have below (x : ℝ) : x * H - p < x * L - q ↔ x < s := by
    conv_rhs => rw [← mul_lt_mul_iff_left₀ hg]
    constructor <;> intro h <;> linarith only [hdiff, h]
  have tie (x : ℝ) (h : x * H - p = x * L - q) : x = s := by
    apply mul_right_cancel₀ hg.ne'
    linarith only [hdiff, h]
  have dh : demand H p L q = 1 - s := by
    have buyers : {x : ℝ | x ∈ Set.Icc 0 1 ∧ 0 ≤ x * H - p ∧ x * L - q < x * H - p}
        = Set.Ioc s 1 := by
      ext x
      constructor
      · rintro ⟨hx, _, h⟩
        exact ⟨(high x).mp h, hx.2⟩
      · rintro ⟨hx, hx1⟩
        have hrx := hrs.trans hx
        have h := (high x).mpr hx
        exact ⟨⟨(hr.trans hrx).le, hx1⟩, ((low x).mpr hrx.le).trans h.le, h⟩
    have null : volume {x : ℝ | x ∈ Set.Icc 0 1 ∧ 0 ≤ x * H - p ∧ x * H - p = x * L - q}
        = 0 := measure_mono_null (fun x hx => Set.mem_singleton_iff.mpr (tie x hx.2.2))
          (measure_singleton s)
    unfold demand
    rw [buyers, null, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hs.le)]
    simp
  have dl : demand L q H p = s - r := by
    have buyers : {x : ℝ | x ∈ Set.Icc 0 1 ∧ 0 ≤ x * L - q ∧ x * H - p < x * L - q}
        = Set.Ico r s := by
      ext x
      constructor
      · rintro ⟨_, hl, h⟩
        exact ⟨(low x).mp hl, (below x).mp h⟩
      · rintro ⟨hx, hxs⟩
        exact ⟨⟨hr.le.trans hx, (hxs.trans hs).le⟩, (low x).mpr hx, (below x).mpr hxs⟩
    have null : volume {x : ℝ | x ∈ Set.Icc 0 1 ∧ 0 ≤ x * L - q ∧ x * L - q = x * H - p}
        = 0 := measure_mono_null (fun x hx => Set.mem_singleton_iff.mpr (tie x hx.2.2.symm))
          (measure_singleton s)
    unfold demand
    rw [buyers, null, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hrs.le)]
    simp
  change p * demand H p L q = _ ∧ q * demand L q H p = _
  rw [dh, dl, hp, hq]
  unfold s r
  rw [one_sub_div hd.ne', ← sub_div]
  constructor <;> rw [div_mul_div_comm, ← sq (4 * H - L)] <;> ring

private lemma equalProfit (x : ℝ) : periodProfit x x = 0 := by
  simp [periodProfit, revenue, eqPrice]

theorem solution (P : Params) (hS : P.Standing) :
    payoff P true true = 0 ∧
    payoff P false true =
      4 * P.B * (P.V + P.B) ^ 2 / (3 * P.V + 4 * P.B) ^ 2
        + P.θ * (-P.δ * (4 * P.B * (P.V + P.B) ^ 2 / (3 * P.V + 4 * P.B) ^ 2) - P.ρ
          + (P.V + P.B) * (1 - P.γ) * P.γ / (3 + P.γ) ^ 2) := by
  obtain ⟨hV, hB, _, _, _, hg, hg1, _⟩ := hS
  have hH := add_pos hV hB
  have hL := mul_pos hH (sub_pos.mpr hg1)
  have hLH : (P.V + P.B) * (1 - P.γ) < P.V + P.B :=
    mul_lt_of_lt_one_right hH (sub_lt_self _ hg)
  have first : periodProfit (P.V + P.B) P.V =
      4 * P.B * (P.V + P.B) ^ 2 / (3 * P.V + 4 * P.B) ^ 2 := by
    rw [(profits hV (lt_add_of_pos_right P.V hB)).1,
      show 4 * (P.V + P.B) - P.V = 3 * P.V + 4 * P.B by ring]
    ring
  have recalled : periodProfit ((P.V + P.B) * (1 - P.γ)) (P.V + P.B) =
      (P.V + P.B) * (1 - P.γ) * P.γ / (3 + P.γ) ^ 2 := by
    rw [(profits hL hLH).2,
      show 4 * (P.V + P.B) - (P.V + P.B) * (1 - P.γ) = (P.V + P.B) * (3 + P.γ) by ring]
    field_simp
    ring
  simp [payoff, qual1, qual2, failProb, equalProfit, first, recalled]
  ring
