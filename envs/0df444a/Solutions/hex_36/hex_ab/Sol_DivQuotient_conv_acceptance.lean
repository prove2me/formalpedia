-- Prove2me | solution 1 for DivQuotient.conv_acceptance
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T03:17:10.726316+00:00
-- url     : https://prove2.me/submissions/36663609-c32f-45d6-a4c7-9e129f915420

import Mathlib
import Definitions.hex_2e.hex_00.Def_DivQuotient_RiskMeasure

open MeasureTheory Filter
open DivQuotient

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsCoherent φ) (hnl : ¬ IsLinear φ) :
    convexHull ℝ (Set.range fun X : Lp ℝ ⊤ P => X - Lp.const ⊤ P (φ X)) = {X | φ X ≤ 0} ∧
      ∃ Y₀ : Lp ℝ ⊤ P, 0 < φ Y₀ + φ (-Y₀) ∧
        ∀ Z : Lp ℝ ⊤ P, φ Z ≤ 0 → ∀ᶠ θ : ℝ in atTop,
          ∃ l ∈ Set.Ico (0 : ℝ) (1 / 2), ∃ X : Lp ℝ ⊤ P,
            Z = (1 - 2 * l) • (X - Lp.const ⊤ P (φ X)) +
                l • (θ • Y₀ - Lp.const ⊤ P (φ (θ • Y₀))) +
                l • (θ • (Lp.const ⊤ P 1 - Y₀) - Lp.const ⊤ P (φ (θ • (Lp.const ⊤ P 1 - Y₀)))) := by
  classical
  let E := Lp ℝ ⊤ P
  let C : ℝ →ₗ[ℝ] E := Lp.constₗ ⊤ P ℝ
  let F (X : E) := X - C (φ X)
  have hz : φ 0 = 0 := by
    have h := hφ.1.2.2 2 0 (by norm_num)
    rw [smul_zero] at h
    linarith
  have ph (s : ℝ) (X : E) (hs : 0 ≤ s) : φ (s • X) = s * φ X := by
    rcases hs.eq_or_lt with h|h
    · subst s; simp [hz]
    · exact hφ.1.2.2 _ _ h
  have sub (X Y : E) := hφ.2 X Y
  have hedge : ∃ Y : E, 0 < φ Y + φ (-Y) := by
    by_contra! h
    have odd (X : E) : φ (-X) = -φ X := by
      have h1 := sub X (-X)
      rw [add_neg_cancel, hz] at h1
      linarith [h X]
    have add (X Y : E) : φ (X+Y) = φ X + φ Y := by
      apply le_antisymm (sub X Y)
      have hh := sub (X+Y) (-Y)
      rw [add_neg_cancel_right, odd] at hh
      linarith
    have allph (s : ℝ) (X : E) : φ (s • X) = s * φ X := by
      by_cases hs : 0 ≤ s
      · exact ph _ _ hs
      have h := ph (-s) X (by linarith)
      rw [neg_smul, odd] at h
      linarith
    exact hnl (fun X Y a b => by rw [add, allph, allph])
  obtain ⟨Y, hY⟩ := hedge
  let g := φ Y + φ (-Y)
  have hgp : 0 < g := hY
  have Fscale (s : ℝ) (Z : E) (hs : 0 ≤ s) : F (s • Z) = s • F Z := by
    simp only [F, ph s Z hs, smul_sub]
    rfl
  have hpair : F Y + F (C 1 - Y) = - C g := by
    have hb : φ (C 1 - Y) = φ (-Y) + 1 := by
      rw [sub_eq_neg_add]
      exact hφ.1.2.1 _ _
    simp only [F, hb, map_add, g]
    abel
  have rep (Z : E) (hz' : φ Z ≤ 0) : ∀ᶠ θ : ℝ in atTop,
      ∃ l ∈ Set.Ico (0 : ℝ) (1/2), ∃ X : E,
        Z = (1 - 2*l) • F X + l • F (θ • Y) + l • F (θ • (C 1 - Y)) := by
    filter_upwards [eventually_gt_atTop (max 0 (-2 * φ Z / g))] with θ hθ
    have hθp := lt_of_le_of_lt (le_max_left _ _) hθ
    have hsize := (div_lt_iff₀ hgp).mp (lt_of_le_of_lt (le_max_right _ _) hθ)
    let l := -φ Z / (θ*g)
    have hden := mul_pos hθp hgp
    have h0 : 0 ≤ l := div_nonneg (neg_nonneg.mpr hz') hden.le
    have hlt : l < 1/2 := (div_lt_iff₀ hden).mpr (by linarith)
    let a := 1 - 2*l
    have ha : 0 < a := by dsimp [a]; linarith
    have hh : l*θ*g = -φ Z := by dsimp [l]; field_simp
    refine ⟨l, ⟨h0, hlt⟩, a⁻¹ • Z, ?_⟩
    change Z = a • F (a⁻¹ • Z) + _ + _
    rw [Fscale _ _ (inv_pos.mpr ha).le, smul_smul, mul_inv_cancel₀ ha.ne', one_smul,
      Fscale θ _ hθp.le, Fscale θ _ hθp.le, add_assoc, ← smul_add, ← smul_add, hpair,
      smul_neg, smul_neg, smul_smul]
    change Z = Z - C (φ Z) + -((l*θ) • C g)
    rw [← C.map_smul, smul_eq_mul, hh, map_neg, neg_neg, sub_add_cancel]
  refine ⟨?_, ⟨Y, hY, rep⟩⟩
  change convexHull ℝ (Set.range F) = _
  apply Set.Subset.antisymm
  · apply convexHull_min
    · rintro _ ⟨X, rfl⟩
      have hh := hφ.1.2.1 X (-φ X)
      change φ (X - Lp.const ⊤ P (φ X)) ≤ 0
      rw [map_neg] at hh
      rw [sub_eq_add_neg, hh]; linarith
    · intro X hx Y hy a b ha hb _
      change φ (a • X + b • Y) ≤ 0
      apply (sub _ _).trans
      rw [ph _ _ ha, ph _ _ hb]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)
  · intro Z hz'
    obtain ⟨θ, l, hl, X, he⟩ := (rep Z hz').exists
    let H := convexHull ℝ (Set.range F)
    have mem (W : E) : F W ∈ H := subset_convexHull ℝ _ ⟨W, rfl⟩
    have cv := convex_convexHull ℝ (Set.range F)
    have mid := cv (mem (θ • Y)) (mem (θ • (C 1-Y))) (show 0 ≤ (1/2 : ℝ) by norm_num)
      (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
    have comb := cv (mem X) mid (show 0 ≤ 1-2*l by linarith [hl.2])
      (show 0 ≤ 2*l by linarith [hl.1]) (by ring)
    rw [smul_add, smul_smul, smul_smul, show 2*l*(1/2) = l by ring, ← add_assoc, ← he] at comb
    exact comb
