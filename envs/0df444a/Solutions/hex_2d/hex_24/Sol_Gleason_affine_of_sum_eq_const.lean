-- Prove2me | solution 1 for Gleason.affine_of_sum_eq_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:02:08.881181+00:00
-- url     : https://prove2.me/submissions/be4b86ce-8dda-4049-aa6d-9204367e5d1a

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Theorems.hex_35.hex_b1.Thm_Gleason_linear_of_add_on_Icc

set_option autoImplicit false
@[expose] public section
public section
open Gleason
namespace Gleason
theorem _root_.solution {f : ℝ → ℝ} {w K : ℝ}
    (hK : ∀ a, a ∈ Set.Icc (0 : ℝ) 1 → |f a| ≤ K)
    (h : ∀ a b c : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → c ∈ Set.Icc (0 : ℝ) 1 →
      a + b + c = 1 → f a + f b + f c = w) :
    ∀ a, a ∈ Set.Icc (0 : ℝ) 1 → f a = (w - 3 * f 0) * a + f 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set g : ℝ → ℝ := fun a => f a - f 0 with hg
  have hg0 : g 0 = 0 := by simp [hg]
  have hadd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → g (a + b) = g a + g b := by
    intro a b ha hb hab
    have e1 := h a b (1 - a - b) ⟨ha, by linarith⟩ ⟨hb, by linarith⟩ ⟨by linarith, by linarith⟩
      (by ring)
    have e2 := h (a + b) 0 (1 - a - b) ⟨by linarith, hab⟩ h0 ⟨by linarith, by linarith⟩ (by ring)
    simp only [hg]
    linarith
  have hKg : ∀ a, a ∈ Set.Icc (0 : ℝ) 1 → |g a| ≤ K + |f 0| := by
    intro a ha
    calc |g a| = |f a - f 0| := rfl
      _ ≤ |f a| + |f 0| := abs_sub _ _
      _ ≤ K + |f 0| := add_le_add (hK a ha) le_rfl
  have hlin := linear_of_add_on_Icc hg0 hadd hKg
  have hg1 : g 1 = w - 3 * f 0 := by
    have := h 1 0 0 h1 h0 h0 (by ring)
    simp only [hg]
    linarith
  intro a ha
  have := hlin a ha
  simp only [hg] at this hg1
  rw [hg1] at this
  linarith
end Gleason
