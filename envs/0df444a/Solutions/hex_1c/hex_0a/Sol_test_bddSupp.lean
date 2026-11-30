-- Prove2me | solution 1 for test_bddSupp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:26.557193+00:00
-- url     : https://prove2.me/submissions/d40f1615-e940-4ebe-8c27-726e514c1ad1

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_1e.hex_f8.Thm_test_supp

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {q : ℂ → ℝ}
theorem _root_.solution (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) :
    ∃ M ρ₀, 0 ≤ ρ₀ ∧ ρ₀ < 1 ∧ BddSupp q M ρ₀ := by
  obtain ⟨ρ₀, h0, h1, hs⟩ := test_supp hq
  obtain ⟨M, hM⟩ := hq.1.continuous.bounded_above_of_compact_support hq.2.1
  exact ⟨M, ρ₀, h0, h1, hq.1.continuous.aestronglyMeasurable, fun x => by simpa using hM x, hs⟩
