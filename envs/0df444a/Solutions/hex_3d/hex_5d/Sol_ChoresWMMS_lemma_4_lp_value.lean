-- Prove2me | solution 1 for ChoresWMMS.lemma_4_lp_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:10:34.232611+00:00
-- url     : https://prove2.me/submissions/3b3d6ebc-62cb-4f2e-9995-5c6a6c99efe4

import Definitions.hex_68.hex_23.Def_ChoresWMMS_TwoAgent

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS
namespace L4LP

open Finset

theorem phi_iff (α : ℝ) (hα : 1 ≤ α) : α < (Real.sqrt 5 + 1) / 2 ↔ α ^ 2 < α + 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor
  · intro h; nlinarith
  · intro h; by_contra h'; push Not at h'; nlinarith

theorem s2_iff (α : ℝ) (hα : 1 ≤ α) : α < Real.sqrt 2 + 1 ↔ α ^ 2 < 2 * α + 1 := by
  have h5 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h50 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor
  · intro h; nlinarith
  · intro h; by_contra h'; push Not at h'; nlinarith

theorem s3_iff (α : ℝ) (hα : 1 ≤ α) : α < Real.sqrt 3 + 1 ↔ α ^ 2 < 2 * α + 2 := by
  have h5 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h50 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor
  · intro h; nlinarith
  · intro h; by_contra h'; push Not at h'; nlinarith

theorem formula_poly (α : ℝ) (hα : 1 ≤ α) : twoAgentFormula α =
    if α ^ 2 < α + 1 then 1 / 2 + α / 2
    else if α ^ 2 < 2 * α + 1 then 1 + 1 / (2 * α)
    else if α ^ 2 < 2 * α + 2 then α / 2
    else 1 + 1 / α := by
  unfold twoAgentFormula
  simp only [phi_iff α hα, s2_iff α hα, s3_iff α hα]

/-- The five candidate allocations, as conditions on the atomic values. -/
def Good (f u z x00 x01 x10 x11 y00 y01 y10 y11 : ℝ) : Prop :=
  (x00 + x01 ≤ f * u ∧ y10 + y11 ≤ f * z) ∨ (x00 + x10 ≤ f * u ∧ y01 + y11 ≤ f * z) ∨
  (x10 + x11 ≤ f * u ∧ y00 + y01 ≤ f * z) ∨ (x00 + x01 + x11 ≤ f * u ∧ y10 ≤ f * z) ∨
  (x01 + x10 + x11 ≤ f * u ∧ y00 ≤ f * z)

section core
variable (α u z x00 x01 x10 x11 y00 y01 y10 y11 : ℝ) (hα : 1 ≤ α) (hu : 0 ≤ u) (hz : 0 ≤ z)
  (h00 : 0 ≤ x00) (h01 : 0 ≤ x01) (h10 : 0 ≤ x10) (h11 : 0 ≤ x11)
  (g00 : 0 ≤ y00) (g01 : 0 ≤ y01) (g10 : 0 ≤ y10) (g11 : 0 ≤ y11)
  (hB0 : x00 + x01 ≤ u) (hB1 : α * (x10 + x11) ≤ u)
  (hC0 : y00 + y10 ≤ α * z) (hC1 : y01 + y11 ≤ z)
include hα hu hz h00 h01 h10 h11 g00 g01 g10 g11 hB0 hB1 hC0 hC1

theorem core_r1 (f : ℝ) (hf : f = 1 / 2 + α / 2) :
    Good f u z x00 x01 x10 x11 y00 y01 y10 y11 := by
  have hf1 : 1 ≤ f := by rw [hf]; linarith
  have hxB0 : x00 + x01 ≤ f * u := hB0.trans (by nlinarith)
  have hxB1 : x10 + x11 ≤ f * u := by nlinarith
  by_cases hy : y10 + y11 ≤ f * z
  · exact Or.inl ⟨hxB0, hy⟩
  · right; right; left
    refine ⟨hxB1, ?_⟩
    push Not at hy
    rw [hf] at hy ⊢
    nlinarith

theorem core_r4 (f : ℝ) (hf : f * α = α + 1) :
    Good f u z x00 x01 x10 x11 y00 y01 y10 y11 := by
  have hα0 : 0 < α := by linarith
  have hf1 : 1 ≤ f := by nlinarith
  right; left
  constructor
  · -- α (x00 + x10) ≤ α u + u = f α u
    have : α * (x00 + x10) ≤ α * (f * u) := by nlinarith
    exact le_of_mul_le_mul_left this hα0
  · nlinarith

theorem core_r2 (f : ℝ) (hf : f * α = α + 1 / 2) (hr : α ^ 2 < 2 * α + 1) :
    Good f u z x00 x01 x10 x11 y00 y01 y10 y11 := by
  have hα0 : 0 < α := by linarith
  have hf1 : 1 ≤ f := by nlinarith
  by_cases h2 : x00 + x10 ≤ f * u
  · exact Or.inr (Or.inl ⟨h2, by nlinarith⟩)
  push Not at h2
  -- α x10 > u/2 and α x00 > α u - u/2
  have hA : α * (x00 + x10) > α * (f * u) := by nlinarith
  have hx10 : 2 * (α * x10) > u := by nlinarith
  have hx00 : 2 * (α * x00) > 2 * α * u - u := by nlinarith
  by_cases h7 : y10 ≤ f * z
  · right; right; right; left
    refine ⟨?_, h7⟩
    have : α * (x00 + x01 + x11) ≤ α * (f * u) := by nlinarith
    exact le_of_mul_le_mul_left this hα0
  by_cases h8 : y00 ≤ f * z
  · right; right; right; right
    refine ⟨?_, h8⟩
    have : α * (x01 + x10 + x11) ≤ α * (f * u) := by nlinarith
    exact le_of_mul_le_mul_left this hα0
  exfalso
  push Not at h7 h8
  have : α * (y00 + y10) > α * (2 * f * z) := by nlinarith
  have hz0 : 0 < z := by
    rcases hz.lt_or_eq with h | h
    · exact h
    · subst h; nlinarith
  nlinarith

theorem core_r3 (f : ℝ) (hf : 2 * f = α) (hr : ¬ α ^ 2 < 2 * α + 1) :
    Good f u z x00 x01 x10 x11 y00 y01 y10 y11 := by
  have hα0 : 0 < α := by linarith
  push Not at hr
  have hα2 : 2 ≤ α := by nlinarith
  have hf1 : 1 ≤ f := by linarith
  by_cases h2 : x00 + x10 ≤ f * u
  · exact Or.inr (Or.inl ⟨h2, by nlinarith⟩)
  push Not at h2
  have hy : y00 ≤ f * z ∨ y10 ≤ f * z := by
    by_contra hc; push Not at hc; nlinarith
  have hfu : α * (f * u) = α ^ 2 * u / 2 := by rw [← hf]; ring
  have s1 : α * x00 + α * x10 > α * (f * u) := by nlinarith
  rcases hy with h8 | h7
  · right; right; right; right
    refine ⟨?_, h8⟩
    have key : (α + 2) * u ≤ α ^ 2 * u := by nlinarith
    have s2 : α * x01 ≤ α * u - α * x00 := by nlinarith
    have s3 : α * x10 ≤ u := by nlinarith
    have : α * (x01 + x10 + x11) ≤ α * (f * u) := by nlinarith
    exact le_of_mul_le_mul_left this hα0
  · right; right; right; left
    refine ⟨?_, h7⟩
    have key : (2 * α + 1) * u ≤ α ^ 2 * u := by nlinarith
    have s2 : α * x00 ≤ α * u - α * x01 := by nlinarith
    have : α * (x00 + x01 + x11) ≤ α * (f * u) := by nlinarith
    exact le_of_mul_le_mul_left this hα0

theorem core_all : Good (twoAgentFormula α) u z x00 x01 x10 x11 y00 y01 y10 y11 := by
  have hα0 : 0 < α := by linarith
  have hfp := formula_poly α hα
  split_ifs at hfp with c1 c2 c3
  · exact core_r1 α u z x00 x01 x10 x11 y00 y01 y10 y11 hα hu hz h00 h01 h10 h11 g00 g01 g10 g11
      hB0 hB1 hC0 hC1 _ hfp
  · exact core_r2 α u z x00 x01 x10 x11 y00 y01 y10 y11 hα hu hz h00 h01 h10 h11 g00 g01 g10 g11
      hB0 hB1 hC0 hC1 _ (by rw [hfp]; field_simp; try ring) c2
  · exact core_r3 α u z x00 x01 x10 x11 y00 y01 y10 y11 hα hu hz h00 h01 h10 h11 g00 g01 g10 g11
      hB0 hB1 hC0 hC1 _ (by rw [hfp]; ring) c2
  · exact core_r4 α u z x00 x01 x10 x11 y00 y01 y10 y11 hα hu hz h00 h01 h10 h11 g00 g01 g10 g11
      hB0 hB1 hC0 hC1 _ (by rw [hfp]; field_simp)

end core


end L4LP
end ChoresWMMS

open ChoresWMMS ChoresWMMS.L4LP in
theorem solution (x : ℝ) (hx : 1 ≤ x) :
    IsGreatest {t : ℝ | ∃ a b c d : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧
        0 ≤ d ∧ d ≤ 1 ∧
        t ≤ (1 - b) * x + c ∧
        t ≤ a + d / x ∧
        t ≤ max (a + (1 - d) / x) (1 - c + (1 - b) * x) ∧
        t ≤ max (1 - a + d / x) (b * x + c) ∧
        t ≤ max ((1 - a) + (1 - d) / x) x ∧
        t ≤ b * x + 1 - c ∧
        t ≤ max (1 + (1 - d) / x) ((1 - b) * x) ∧
        t ≤ max (1 - a + 1 / x) (b * x)}
      (twoAgentFormula x) := by
  have hx0 : 0 < x := by linarith
  have hxne : x ≠ 0 := hx0.ne'
  have hfp := formula_poly x hx
  -- helper to clear a division by x
  have clr : ∀ t p q : ℝ, t ≤ p + q / x → t * x ≤ p * x + q := by
    intro t p q h
    have := mul_le_mul_of_nonneg_right h hx0.le
    rwa [add_mul, div_mul_cancel₀ _ hxne] at this
  constructor
  · by_cases hs : x ^ 2 < 2 * x + 1
    · -- point from instance I_1
      refine ⟨1, (x + 1) / (2 * x), 1, 1 / 2, by norm_num, le_rfl, by positivity, ?_, by norm_num,
        le_rfl, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [div_le_one (by positivity)]; linarith
      all_goals
        first
        | (rw [hfp]; split_ifs <;> (field_simp; nlinarith))
        | (apply le_max_of_le_left; rw [hfp]; split_ifs <;> (field_simp; nlinarith))
        | (apply le_max_of_le_right; rw [hfp]; split_ifs <;> (field_simp; nlinarith))
    · -- point from instance I_2
      refine ⟨1, 1 / 2, 0, 1, by norm_num, le_rfl, by norm_num, by norm_num, le_rfl, by norm_num,
        by norm_num, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        first
        | (rw [hfp]; split_ifs <;> (field_simp; nlinarith))
        | (apply le_max_of_le_left; rw [hfp]; split_ifs <;> (field_simp; nlinarith))
        | (apply le_max_of_le_right; rw [hfp]; split_ifs <;> (field_simp; nlinarith))
  · rintro t ⟨a, b, c, d, ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1, L1, L2, L3, L4, L5, L6, L7, L8⟩
    by_contra hlt
    push Not at hlt
    have hG := core_all x x 1 (a * x) ((1 - a) * x) d (1 - d) (b * x) (1 - c) ((1 - b) * x) c
      hx hx0.le zero_le_one (by positivity) (by nlinarith) hd0 (by linarith) (by positivity)
      (by linarith) (by nlinarith) hc0 (by nlinarith) (by nlinarith) (by nlinarith) (by linarith)
    set f := twoAgentFormula x
    rcases hG with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · nlinarith
    · have := clr t a d L2; nlinarith
    · nlinarith
    · rcases le_max_iff.mp L7 with h | h
      · have := clr t 1 (1 - d) h; nlinarith
      · nlinarith
    · rcases le_max_iff.mp L8 with h | h
      · have := clr t (1 - a) 1 (by linarith); nlinarith
      · nlinarith
