-- Prove2me | solution 1 for test_supp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:41.407998+00:00
-- url     : https://prove2.me/submissions/c84bf1d6-88b0-414f-a179-53624ca37a8a

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {q : ℂ → ℝ}
theorem _root_.solution (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) :
    ∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ρ₀ < 1 ∧ ∀ x, ρ₀ < ‖x‖ → q x = 0 := by
  obtain ⟨-, hc, hsub⟩ := hq
  obtain ⟨r, hr, hsr⟩ := exists_lt_subset_ball (isClosed_tsupport q) hsub
  refine ⟨max r 0, le_max_right _ _, max_lt hr one_pos, fun x hx => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hm => ?_
  have := mem_ball_zero_iff.1 (hsr hm)
  linarith [le_max_left r 0]
