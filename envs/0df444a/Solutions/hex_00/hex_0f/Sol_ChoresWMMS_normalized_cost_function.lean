-- Prove2me | solution 1 for ChoresWMMS.normalized_cost_function
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:49:23.788298+00:00
-- url     : https://prove2.me/submissions/3c45681a-342e-4e11-9936-4ee703bfe7a8

import Theorems.hex_86.hex_2b.Thm_ChoresWMMS_wmms_le_iff_bin_packing

open Finset ChoresWMMS

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) (hN : I.Normalized) (hμ : ∀ i, 0 < WMMS I i) :
    (∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ bundle B j, I.w i * I.v i h / WMMS I i ≤ I.w j) ∧
    (∀ i, ∑ h, I.w i * I.v i h / WMMS I i ≤ 1) ∧
    (∀ i h, I.w i * I.v i h / WMMS I i ≤ univ.sup' univ_nonempty I.w) ∧
    (∀ (C : ℝ) (A : M → N), (∀ i, ∑ h ∈ bundle A i, I.w i * I.v i h / WMMS I i ≤ C * I.w i) →
      IsApproxWMMS I C A) := by
  have hpos := hI.1
  -- row packing
  have hrow : ∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ bundle B j, I.w i * I.v i h / WMMS I i ≤ I.w j := by
    intro i
    have hle : WMMS I i ≤ I.w i * (WMMS I i / I.w i) := by
      rw [mul_div_cancel₀ _ (ne_of_gt (hpos i))]
    obtain ⟨B, hB⟩ := (wmms_le_iff_bin_packing I hpos i _).1 hle
    refine ⟨B, fun j => ?_⟩
    have h1 : ∑ h ∈ bundle B j, I.w i * I.v i h / WMMS I i =
        I.w i / WMMS I i * I.cost i (bundle B j) := by
      unfold Instance.cost; rw [mul_sum]; apply sum_congr rfl; intro h _; ring
    rw [h1]
    have h2 := hB j
    have h3 : 0 ≤ I.w i / WMMS I i := div_nonneg (le_of_lt (hpos i)) (le_of_lt (hμ i))
    calc I.w i / WMMS I i * I.cost i (bundle B j)
        ≤ I.w i / WMMS I i * (WMMS I i / I.w i * I.w j) := mul_le_mul_of_nonneg_left h2 h3
      _ = I.w j := by field_simp [ne_of_gt (hpos i), ne_of_gt (hμ i)]
  refine ⟨hrow, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨B, hB⟩ := hrow i
    calc ∑ h, I.w i * I.v i h / WMMS I i
        = ∑ j, ∑ h ∈ bundle B j, I.w i * I.v i h / WMMS I i := by
          unfold bundle
          rw [← Finset.sum_fiberwise (univ : Finset M) B]
      _ ≤ ∑ j, I.w j := sum_le_sum fun j _ => hB j
      _ = 1 := hN
  · intro i h
    obtain ⟨B, hB⟩ := hrow i
    have hnn : ∀ e, 0 ≤ I.w i * I.v i e / WMMS I i := fun e =>
      div_nonneg (mul_nonneg (le_of_lt (hpos i)) (hI.2 i e)) (le_of_lt (hμ i))
    calc I.w i * I.v i h / WMMS I i ≤ ∑ e ∈ bundle B (B h), I.w i * I.v i e / WMMS I i :=
          single_le_sum (f := fun e => I.w i * I.v i e / WMMS I i) (fun e _ => hnn e)
            (by unfold bundle; simp)
      _ ≤ I.w (B h) := hB (B h)
      _ ≤ univ.sup' univ_nonempty I.w := le_sup' I.w (mem_univ _)
  · intro C A hA i
    have h1 : I.cost i (bundle A i) =
        WMMS I i / I.w i * ∑ h ∈ bundle A i, I.w i * I.v i h / WMMS I i := by
      unfold Instance.cost; rw [mul_sum]; apply sum_congr rfl; intro h _
      field_simp [ne_of_gt (hpos i), ne_of_gt (hμ i)]
    rw [h1]
    have h3 : 0 ≤ WMMS I i / I.w i := div_nonneg (le_of_lt (hμ i)) (le_of_lt (hpos i))
    calc WMMS I i / I.w i * ∑ h ∈ bundle A i, I.w i * I.v i h / WMMS I i
        ≤ WMMS I i / I.w i * (C * I.w i) := mul_le_mul_of_nonneg_left (hA i) h3
      _ = C * WMMS I i := by field_simp [ne_of_gt (hpos i)]
