-- Prove2me | solution 1 for spectralTail_holL_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:00.4544+00:00
-- url     : https://prove2.me/submissions/b1f558d0-523b-4251-866f-be053fd6843c

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_4d.hex_99.Thm_spectralTail_holL_ge

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1))
    (hinj : InjOn G (ball 0 1)) (hk : 0 < k) (m : ℕ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < spectralTail m (holL G k r) := by
  obtain ⟨c, hc, η, hη, h⟩ := spectralTail_holL_ge k hG hinj hk m hr
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 hc)
    (h r (Ioo_subset_Ico_self hr) (by simpa using hη) k (by simpa using hη))
