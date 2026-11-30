-- Prove2me | solution 1 for Gleason.linear_of_add_on_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:33:59.999908+00:00
-- url     : https://prove2.me/submissions/f4dded07-6014-4dac-83b9-aba2fc3748f3

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Theorems.hex_eb.hex_53.Thm_Gleason_additive_bounded_linear


set_option autoImplicit false
@[expose] public section
public section
open Gleason
namespace Gleason
theorem _root_.solution {g : ℝ → ℝ} (hg0 : g 0 = 0)
    (hadd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → g (a + b) = g a + g b)
    {K : ℝ} (hK : ∀ a, a ∈ Set.Icc (0 : ℝ) 1 → |g a| ≤ K) :
    ∀ a, a ∈ Set.Icc (0 : ℝ) 1 → g a = a * g 1 := by
  -- the extension to `ℝ`
  set G : ℝ → ℝ := fun x => g (Int.fract x) + (⌊x⌋ : ℝ) * g 1 with hG
  have hGadd : ∀ x y : ℝ, G (x + y) = G x + G y := by
    intro x y
    have hu0 := Int.fract_nonneg x
    have hu1 := Int.fract_lt_one x
    have hv0 := Int.fract_nonneg y
    have hv1 := Int.fract_lt_one y
    have hx : x = ⌊x⌋ + Int.fract x := (Int.floor_add_fract x).symm
    have hy : y = ⌊y⌋ + Int.fract y := (Int.floor_add_fract y).symm
    rcases lt_or_ge (Int.fract x + Int.fract y) 1 with hlt | hge
    · have hfl : ⌊x + y⌋ = ⌊x⌋ + ⌊y⌋ := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hfr : Int.fract (x + y) = Int.fract x + Int.fract y := by
        rw [Int.fract, hfl]
        push_cast
        linarith
      simp only [hG, hfr, hfl]
      rw [hadd _ _ hu0 hv0 hlt.le]
      push_cast
      ring
    · have hfl : ⌊x + y⌋ = ⌊x⌋ + ⌊y⌋ + 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hfr : Int.fract (x + y) = Int.fract x + Int.fract y - 1 := by
        rw [Int.fract, hfl]
        push_cast
        linarith
      -- `g u + g v = g (u + v − 1) + g 1`
      have h1 : g (Int.fract x) = g (Int.fract x + Int.fract y - 1) + g (1 - Int.fract y) := by
        have := hadd (Int.fract x + Int.fract y - 1) (1 - Int.fract y) (by linarith) (by linarith)
          (by linarith)
        rwa [show Int.fract x + Int.fract y - 1 + (1 - Int.fract y) = Int.fract x by ring] at this
      have h2 : g 1 = g (1 - Int.fract y) + g (Int.fract y) := by
        have := hadd (1 - Int.fract y) (Int.fract y) (by linarith) hv0 (by linarith)
        rwa [show 1 - Int.fract y + Int.fract y = 1 by ring] at this
      simp only [hG, hfr, hfl]
      push_cast
      linarith
  have hGbound : ∀ x : ℝ, |x| ≤ 1 → |G x| ≤ K + 2 * |g 1| := by
    intro x hx
    have hfl1 : (⌊x⌋ : ℝ) ≤ 2 := by
      have := Int.floor_le x
      have := (abs_le.mp hx).2
      linarith
    have hfl2 : -2 ≤ (⌊x⌋ : ℝ) := by
      have := Int.lt_floor_add_one x
      have := (abs_le.mp hx).1
      linarith
    have hfr := hK (Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have habs : |(⌊x⌋ : ℝ) * g 1| ≤ 2 * |g 1| := by
      rw [abs_mul]
      have : |(⌊x⌋ : ℝ)| ≤ 2 := abs_le.mpr ⟨hfl2, hfl1⟩
      nlinarith [abs_nonneg (g 1), abs_nonneg (⌊x⌋ : ℝ)]
    calc |G x| = |g (Int.fract x) + (⌊x⌋ : ℝ) * g 1| := rfl
      _ ≤ |g (Int.fract x)| + |(⌊x⌋ : ℝ) * g 1| := abs_add_le _ _
      _ ≤ K + 2 * |g 1| := add_le_add hfr habs
  have hlin := additive_bounded_linear G hGadd hGbound
  have hG1 : G 1 = g 1 := by
    simp only [hG, Int.fract_one, Int.floor_one, Int.cast_one, one_mul, hg0, zero_add]
  intro a ha
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · ring
  · have hGa : G a = g a := by
      simp only [hG, Int.fract_eq_self.mpr ⟨ha.1, ha1⟩, Int.floor_eq_zero_iff.mpr ⟨ha.1, ha1⟩,
        Int.cast_zero, zero_mul, add_zero]
    rw [← hGa, hlin a, hG1]
end Gleason
