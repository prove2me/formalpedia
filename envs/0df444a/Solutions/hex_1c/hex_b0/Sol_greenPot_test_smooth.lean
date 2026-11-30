-- Prove2me | solution 1 for greenPot_test_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:24.265166+00:00
-- url     : https://prove2.me/submissions/1d7316d1-b19c-429a-831a-3d4c8cb8bdd8

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_2e.hex_ed.Thm_greenPot_smooth_of_smooth
public import Theorems.hex_1c.hex_0a.Thm_test_bddSupp


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {q : ℂ → ℝ} (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) :
    ∃ R > 1, ContDiffOn ℝ (⊤ : ℕ∞) (greenPot q) (ball 0 R) := by
  obtain ⟨M, ρ₀, h0, h1, hb⟩ := test_bddSupp hq
  exact greenPot_smooth_of_smooth hq.1 hq.2.1 h0 h1 hb.supp
