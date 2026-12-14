-- Prove2me | solution 1 for PlatformEntry.Regimes.lemma3_c
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:57.588192+00:00
-- url     : https://prove2.me/submissions/912a7d06-f044-4a43-b97f-8485689252e4

import Mathlib
import Definitions.hex_1c.hex_ab.Def_PlatformEntry_Regimes_Model

open PlatformEntry.Regimes

-- First and second divided differences of -q X⁴ + r X³ + s X² - t X + c.
private def slope4 (q r s t x y : ℝ) : ℝ :=
  -q * (x + y) * (x ^ 2 + y ^ 2) + r * (x ^ 2 + x*y + y ^ 2) + s * (x + y) - t

private def bend4 (q r s x y z : ℝ) : ℝ :=
  s + r * (x + y + z) - q * (x ^ 2 + y ^ 2 + z ^ 2 + x*y + y*z + z*x)

private lemma slope4_sub (q r s t x y z : ℝ) :
    slope4 q r s t y z - slope4 q r s t x y = (z - x) * bend4 q r s x y z := by
  unfold slope4 bend4
  ring

-- A negative second difference stays negative on replacing a node by 1.
private lemma bend4_shift {q r s x y z : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hx1 : x ≤ 1)
    (h : bend4 q r s x y z < 0) : bend4 q r s y z 1 < 0 := by
  unfold bend4 at *
  have hr : r < q * (x + y + z) := by
    by_contra! hle
    linarith only [h, hs, mul_le_mul_of_nonneg_right hle (show 0 ≤ x + y + z by positivity),
      show 0 ≤ q * (x*y + y*z + z*x) by positivity]
  linarith only [h, mul_nonneg (sub_nonneg.mpr hx1)
    (add_nonneg hq (sub_nonneg.mpr hr.le))]

private lemma p11_middle {δ f x y z : ℝ} (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hf : 0 ≤ f) (hf1 : f < 1) (hx : 0 ≤ x) (hz : z ≤ 1) (hxy : x ≤ y) (hyz : y ≤ z)
    (hpx : P11 δ f x ≤ 0) (hpz : P11 δ f z ≤ 0) : P11 δ f y ≤ 0 := by
  let q := (1 + f) ^ 2
  let r := 2 * (1 + f) * (1 + δ * f)
  let s := -2 * δ * f + 4 * (1 + f) - 2 * δ ^ 2 * (-1 + f ^ 2)
  let t := 4 * (2 + δ + δ ^ 2 + 2 * δ * f)
  have hq : 0 ≤ q := sq_nonneg _
  have hf2 : 0 ≤ 1 - f ^ 2 := by nlinarith
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith only [hf, mul_nonneg (sub_nonneg.mpr hd1) hf, mul_nonneg (sq_nonneg δ) hf2]
  have endpoint : 0 ≤ bend4 q r s 1 1 1 ∨ 0 ≤ slope4 q r s t 1 1 := by
    rcases le_total (1/2 : ℝ) δ with h | h
    · left
      dsimp [bend4, q, r, s]
      linarith only [show 0 ≤ (1 - f) * (4 + 3*f) by positivity,
        mul_nonneg (sub_nonneg.mpr hd1) hf, mul_nonneg (sq_nonneg δ) hf2,
        show 0 ≤ (1 + f) * f * (δ - 1/2) by positivity]
    · right
      dsimp [slope4, q, r, s, t]
      have h3 : 0 ≤ 3 - 2*f := by linarith
      linarith only [mul_nonneg hf h3,
        show 0 ≤ (1/2 - δ) * (4 + 6*f*(1-f) + 4*(1/2 + δ)*f^2) by positivity]
  have diff (a b : ℝ) : P11 δ f b - P11 δ f a = (b - a) * slope4 q r s t a b := by
    unfold P11 slope4
    dsimp [q, r, s, t]
    ring
  by_contra! hpy
  have hleft : 0 < slope4 q r s t x y := by
    have h := sub_pos.mpr (hpx.trans_lt hpy)
    rw [diff] at h
    exact pos_of_mul_pos_right h (sub_nonneg.mpr hxy)
  have hright : slope4 q r s t y z < 0 := by
    have h := sub_neg.mpr (hpz.trans_lt hpy)
    rw [diff] at h
    by_contra! hn
    exact h.not_ge (mul_nonneg (sub_nonneg.mpr hyz) hn)
  have h0 : bend4 q r s x y z < 0 := by
    have h := sub_neg.mpr (hright.trans hleft)
    rw [slope4_sub] at h
    by_contra! hn
    exact h.not_ge (mul_nonneg (sub_nonneg.mpr (hxy.trans hyz)) hn)
  have hy := hx.trans hxy
  have hz0 := hy.trans hyz
  have hy1 := hyz.trans hz
  have h1 := bend4_shift hq hs hx hy hz0 (hxy.trans hy1) h0
  have h2 := bend4_shift hq hs hy hz0 zero_le_one hy1 h1
  have h3 := bend4_shift hq hs hz0 zero_le_one zero_le_one hz h2
  rcases endpoint with h | h
  · exact h3.not_ge h
  · have hstep : slope4 q r s t z 1 - slope4 q r s t y z ≤ 0 := by
      rw [slope4_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy1) h1.le
    have hend : slope4 q r s t 1 1 - slope4 q r s t z 1 ≤ 0 := by
      rw [slope4_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz) h2.le
    linarith only [h, hstep, hend, hright]

theorem solution :
    ∀ δ f : ℝ, 0 ≤ δ → δ ≤ 1 → 0 ≤ f → f < 1 →
      ∃ β₁ β₂ : ℝ, β₁ ≤ β₂ ∧
        ∀ β : ℝ, 0 ≤ β → β ≤ 1 → (0 < P11 δ f β ↔ β < β₁ ∨ β₂ < β) := by
  intro δ f hd hd1 hf hf1
  let B := Set.Icc (0 : ℝ) 1 ∩ {x : ℝ | P11 δ f x ≤ 0}
  by_cases hB : B.Nonempty
  · have hc : Continuous (P11 δ f) := by unfold P11; fun_prop
    have hcompact : IsCompact B := isCompact_Icc.inter_right (isClosed_le hc continuous_const)
    obtain ⟨a, ha⟩ := hcompact.exists_isLeast hB
    obtain ⟨b, hb⟩ := hcompact.exists_isGreatest hB
    refine ⟨a, b, ha.2 hb.1, ?_⟩
    intro y hy hy1
    constructor
    · intro hp
      by_contra! h
      exact hp.not_ge (p11_middle hd hd1 hf hf1 ha.1.1.1 hb.1.1.2 h.1 h.2 ha.1.2 hb.1.2)
    · intro hout
      by_contra! hn
      have hym : y ∈ B := ⟨⟨hy, hy1⟩, hn⟩
      exact hout.elim (not_lt.mpr (ha.2 hym)) (not_lt.mpr (hb.2 hym))
  · refine ⟨2, 2, le_rfl, ?_⟩
    intro y hy hy1
    exact iff_of_true (lt_of_not_ge fun h => hB ⟨y, ⟨hy, hy1⟩, h⟩) (Or.inl (by linarith))
