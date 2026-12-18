-- Prove2me | solution 1 for ScreeningTollsDamages.Gen.rep
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:02:02.489723+00:00
-- url     : https://prove2.me/submissions/96633212-8b3b-45a3-be0d-a8ea7382ce69

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech

open MeasureTheory ScreeningTollsDamages ScreeningTollsDamages.Mechanism

namespace INFRep

theorem util_cases (M : Mechanism) (p q : ℝ × ℝ) :
    (M.good q = some Good.A ∧ M.util p q = M.qual q * p.1 - M.toll q) ∨
    (M.good q = some Good.B ∧ M.util p q = M.qual q * p.2 - M.toll q) ∨
    (M.good q = none ∧ M.util p q = 0) := by
  rcases h : M.good q with _ | g
  · simp [Mechanism.util, h]
  · cases g <;> simp [Mechanism.util, h, value]

variable {L : ℝ} {M : Mechanism}

theorem memA (hL : 0 ≤ L) {a : ℝ} (ha : a ∈ Set.Icc 0 L) : ((a, 0) : ℝ × ℝ) ∈ typeSquare L :=
  ⟨ha, ⟨le_refl 0, hL⟩⟩

theorem memB (hL : 0 ≤ L) {b : ℝ} (hb : b ∈ Set.Icc 0 L) : ((0, b) : ℝ × ℝ) ∈ typeSquare L :=
  ⟨⟨le_refl 0, hL⟩, hb⟩

/-- subgradient of UA -/
theorem subA (hL : 0 ≤ L) (hW : M.WellFormed (typeSquare L))
    (hIC : M.IsIC (typeSquare L)) (hIR : M.IsIR (typeSquare L)) {a : ℝ} (ha : a ∈ Set.Icc 0 L) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ a' ∈ Set.Icc 0 L,
      M.util (a, 0) (a, 0) + s * (a' - a) ≤ M.util (a', 0) (a', 0) := by
  have hq := memA hL ha
  obtain ⟨hc, hx0, hx1⟩ := hW.1 _ hq
  rcases util_cases M (a, 0) (a, 0) with ⟨hg, hu⟩ | ⟨hg, hu⟩ | ⟨hg, hu⟩
  · refine ⟨M.qual (a, 0), hx0, hx1, fun a' ha' => ?_⟩
    have h1 := hIC _ (memA hL ha') _ hq
    rcases util_cases M (a', 0) (a, 0) with ⟨_, hu'⟩ | ⟨hg', _⟩ | ⟨hg', _⟩
    · rw [hu] at *; rw [hu'] at h1; simp at h1 ⊢; nlinarith
    · rw [hg] at hg'; cases hg'
    · rw [hg] at hg'; cases hg'
  · refine ⟨0, le_refl _, zero_le_one, fun a' ha' => ?_⟩
    have := hIR _ (memA hL ha'); have := hIR _ hq
    simp at hu; rw [hu] at *; simp; linarith
  · refine ⟨0, le_refl _, zero_le_one, fun a' ha' => ?_⟩
    have := hIR _ (memA hL ha'); rw [hu]; simpa using this

theorem subB (hL : 0 ≤ L) (hW : M.WellFormed (typeSquare L))
    (hIC : M.IsIC (typeSquare L)) (hIR : M.IsIR (typeSquare L)) {b : ℝ} (hb : b ∈ Set.Icc 0 L) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ b' ∈ Set.Icc 0 L,
      M.util (0, b) (0, b) + s * (b' - b) ≤ M.util (0, b') (0, b') := by
  have hq := memB hL hb
  obtain ⟨hc, hx0, hx1⟩ := hW.1 _ hq
  rcases util_cases M (0, b) (0, b) with ⟨hg, hu⟩ | ⟨hg, hu⟩ | ⟨hg, hu⟩
  · refine ⟨0, le_refl _, zero_le_one, fun b' hb' => ?_⟩
    have := hIR _ (memB hL hb'); have := hIR _ hq
    simp at hu; rw [hu] at *; simp; linarith
  · refine ⟨M.qual (0, b), hx0, hx1, fun b' hb' => ?_⟩
    have h1 := hIC _ (memB hL hb') _ hq
    rcases util_cases M (0, b') (0, b) with ⟨hg', _⟩ | ⟨_, hu'⟩ | ⟨hg', _⟩
    · rw [hg] at hg'; cases hg'
    · rw [hu] at *; rw [hu'] at h1; simp at h1 ⊢; nlinarith
    · rw [hg] at hg'; cases hg'
  · refine ⟨0, le_refl _, zero_le_one, fun b' hb' => ?_⟩
    have := hIR _ (memB hL hb'); rw [hu]; simpa using this

theorem convex_of_sub {f : ℝ → ℝ}
    (hs : ∀ x ∈ Set.Icc 0 L, ∃ s : ℝ, ∀ y ∈ Set.Icc 0 L, f x + s * (y - x) ≤ f y) :
    ConvexOn ℝ (Set.Icc 0 L) f := by
  refine ⟨convex_Icc 0 L, fun x hx y hy a b ha hb hab => ?_⟩
  have hz : a • x + b • y ∈ Set.Icc 0 L := convex_Icc 0 L hx hy ha hb hab
  obtain ⟨s, hs⟩ := hs _ hz
  have h1 := hs x hx
  have h2 := hs y hy
  simp only [smul_eq_mul] at *
  have e : a * (x - (a * x + b * y)) + b * (y - (a * x + b * y)) = 0 := by
    have : b = 1 - a := by linarith
    subst this; ring
  have := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have key : a * (f (a * x + b * y) + s * (x - (a * x + b * y))) +
      b * (f (a * x + b * y) + s * (y - (a * x + b * y))) =
      (a + b) * f (a * x + b * y) + s * (a * (x - (a * x + b * y)) + b * (y - (a * x + b * y))) := by
    ring
  rw [key, e, hab] at this
  linarith

theorem mono_lip_of_sub {f : ℝ → ℝ}
    (hs : ∀ x ∈ Set.Icc 0 L, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ y ∈ Set.Icc 0 L, f x + s * (y - x) ≤ f y) :
    ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, x ≤ y → f x ≤ f y ∧ f y - f x ≤ y - x := by
  intro x hx y hy hxy
  obtain ⟨s, hs0, _, hsx⟩ := hs x hx
  obtain ⟨t, _, ht1, hty⟩ := hs y hy
  have h1 := hsx y hy
  have h2 := hty x hx
  constructor
  · nlinarith
  · nlinarith

end INFRep

open INFRep in
theorem solution {L : ℝ} (hL : 0 ≤ L) (M : Mechanism) (hW : M.WellFormed (typeSquare L))
    (hIC : M.IsIC (typeSquare L)) (hIR : M.IsIR (typeSquare L)) :
    (∀ p ∈ typeSquare L, M.util p p = max (M.util (p.1, 0) (p.1, 0)) (M.util (0, p.2) (0, p.2))) ∧
    M.util (0, 0) (0, 0) = 0 ∧
    ConvexOn ℝ (Set.Icc 0 L) (fun a => M.util (a, 0) (a, 0)) ∧
    ConvexOn ℝ (Set.Icc 0 L) (fun b => M.util (0, b) (0, b)) ∧
    (∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, x ≤ y →
      M.util (x, 0) (x, 0) ≤ M.util (y, 0) (y, 0) ∧ M.util (y, 0) (y, 0) - M.util (x, 0) (x, 0) ≤ y - x) ∧
    (∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, x ≤ y →
      M.util (0, x) (0, x) ≤ M.util (0, y) (0, y) ∧ M.util (0, y) (0, y) - M.util (0, x) (0, x) ≤ y - x) ∧
    (∀ p ∈ typeSquare L, M.util (0, p.2) (0, p.2) < M.util (p.1, 0) (p.1, 0) → M.good p = some Good.A) ∧
    (∀ p ∈ typeSquare L, M.util (p.1, 0) (p.1, 0) < M.util (0, p.2) (0, p.2) → M.good p = some Good.B) ∧
    (∀ p ∈ typeSquare L, 0 < M.util p p → M.good p ≠ none) := by
  -- lower bounds
  have geA : ∀ p ∈ typeSquare L, M.util (p.1, 0) (p.1, 0) ≤ M.util p p := by
    intro p hp
    have hq := memA hL hp.1
    have h1 := hIC p hp _ hq
    have hIRp := hIR p hp
    have hIRq := hIR _ hq
    obtain ⟨hc, _, _⟩ := hW.1 _ hq
    rcases util_cases M (p.1, 0) (p.1, 0) with ⟨hg, hu⟩ | ⟨hg, hu⟩ | ⟨hg, hu⟩
    · rcases util_cases M p (p.1, 0) with ⟨_, hu'⟩ | ⟨hg', _⟩ | ⟨hg', _⟩
      · rw [hu, ← hu']; exact h1
      · rw [hg] at hg'; cases hg'
      · rw [hg] at hg'; cases hg'
    · simp at hu; linarith
    · rw [hu]; exact hIRp
  have geB : ∀ p ∈ typeSquare L, M.util (0, p.2) (0, p.2) ≤ M.util p p := by
    intro p hp
    have hq := memB hL hp.2
    have h1 := hIC p hp _ hq
    have hIRp := hIR p hp
    obtain ⟨hc, _, _⟩ := hW.1 _ hq
    rcases util_cases M (0, p.2) (0, p.2) with ⟨hg, hu⟩ | ⟨hg, hu⟩ | ⟨hg, hu⟩
    · simp at hu; linarith
    · rcases util_cases M p (0, p.2) with ⟨hg', _⟩ | ⟨_, hu'⟩ | ⟨hg', _⟩
      · rw [hg] at hg'; cases hg'
      · rw [hu, ← hu']; exact h1
      · rw [hg] at hg'; cases hg'
    · rw [hu]; exact hIRp
  -- upper bounds by own option
  have leOwn : ∀ p ∈ typeSquare L,
      (M.good p = some Good.A → M.util p p ≤ M.util (p.1, 0) (p.1, 0)) ∧
      (M.good p = some Good.B → M.util p p ≤ M.util (0, p.2) (0, p.2)) ∧
      (M.good p = none → M.util p p = 0) := by
    intro p hp
    refine ⟨fun hg => ?_, fun hg => ?_, fun hg => by simp [Mechanism.util, hg]⟩
    · have h1 := hIC _ (memA hL hp.1) p hp
      have e : M.util (p.1, 0) p = M.util p p := by simp [Mechanism.util, hg, value]
      rw [← e]; exact h1
    · have h1 := hIC _ (memB hL hp.2) p hp
      have e : M.util (0, p.2) p = M.util p p := by simp [Mechanism.util, hg, value]
      rw [← e]; exact h1
  have hmax : ∀ p ∈ typeSquare L,
      M.util p p = max (M.util (p.1, 0) (p.1, 0)) (M.util (0, p.2) (0, p.2)) := by
    intro p hp
    refine le_antisymm ?_ (max_le (geA p hp) (geB p hp))
    obtain ⟨h1, h2, h3⟩ := leOwn p hp
    rcases h : M.good p with _ | g
    · rw [h3 h]; exact le_trans (hIR _ (memA hL hp.1)) (le_max_left _ _)
    · cases g
      · exact le_trans (h1 h) (le_max_left _ _)
      · exact le_trans (h2 h) (le_max_right _ _)
  have h0mem : ((0 : ℝ), (0 : ℝ)) ∈ typeSquare L := memA hL ⟨le_refl 0, hL⟩
  have hu00 : M.util (0, 0) (0, 0) = 0 := by
    refine le_antisymm ?_ (hIR _ h0mem)
    obtain ⟨hc, _, _⟩ := hW.1 _ h0mem
    rcases util_cases M (0, 0) (0, 0) with ⟨_, hu⟩ | ⟨_, hu⟩ | ⟨_, hu⟩ <;> (try simp at hu) <;> linarith
  have sA' : ∀ x ∈ Set.Icc 0 L, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ y ∈ Set.Icc 0 L,
      (fun a => M.util (a, 0) (a, 0)) x + s * (y - x) ≤ (fun a => M.util (a, 0) (a, 0)) y :=
    fun x hx => subA hL hW hIC hIR hx
  have sB' : ∀ x ∈ Set.Icc 0 L, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ y ∈ Set.Icc 0 L,
      (fun b => M.util (0, b) (0, b)) x + s * (y - x) ≤ (fun b => M.util (0, b) (0, b)) y :=
    fun x hx => subB hL hW hIC hIR hx
  refine ⟨hmax, hu00, convex_of_sub (fun x hx => ?_), convex_of_sub (fun x hx => ?_),
    mono_lip_of_sub sA', mono_lip_of_sub sB', ?_, ?_, ?_⟩
  · obtain ⟨s, _, _, h⟩ := sA' x hx; exact ⟨s, h⟩
  · obtain ⟨s, _, _, h⟩ := sB' x hx; exact ⟨s, h⟩
  · intro p hp hlt
    have hpos : 0 ≤ M.util (0, p.2) (0, p.2) := hIR _ (memB hL hp.2)
    obtain ⟨_, h2, h3⟩ := leOwn p hp
    have hm := hmax p hp
    rw [max_eq_left hlt.le] at hm
    rcases h : M.good p with _ | g
    · have := h3 h; linarith
    · cases g
      · rfl
      · have := h2 h; linarith
  · intro p hp hlt
    have hpos : 0 ≤ M.util (p.1, 0) (p.1, 0) := hIR _ (memA hL hp.1)
    obtain ⟨h1, _, h3⟩ := leOwn p hp
    have hm := hmax p hp
    rw [max_eq_right hlt.le] at hm
    rcases h : M.good p with _ | g
    · have := h3 h; linarith
    · cases g
      · have := h1 h; linarith
      · rfl
  · intro p hp hpos h
    have := (leOwn p hp).2.2 h; linarith
