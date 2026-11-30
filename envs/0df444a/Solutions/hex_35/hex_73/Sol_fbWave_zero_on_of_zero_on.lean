-- Prove2me | solution 1 for fbWave_zero_on_of_zero_on
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:13.576507+00:00
-- url     : https://prove2.me/submissions/9f46b169-9c2b-4e24-b8ef-bf838a4828a6

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b5.hex_3b.Thm_fbWave_eqOn_zero_step

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} (hk : k ≠ 0) {V : Set ℂ} (hV : IsOpen V) :
    ∀ (N : ℕ) (m : ℤ), m.natAbs = N → (∀ z ∈ V, fbWave k m z = 0) →
      ∀ z ∈ V, fbWave k 0 z = 0 := by
  intro N
  induction N with
  | zero =>
    intro m hm h
    have : m = 0 := Int.natAbs_eq_zero.1 hm
    subst this; exact h
  | succ N ih =>
    intro m hm h
    obtain ⟨h1, h2⟩ := fbWave_eqOn_zero_step hk hV h
    rcases lt_or_gt_of_ne (show m ≠ 0 by omega) with hneg | hpos
    · exact ih (m + 1) (by omega) h2
    · exact ih (m - 1) (by omega) h1
