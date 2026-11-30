-- Prove2me | solution 1 for Annulus.piece_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:45.03065+00:00
-- url     : https://prove2.me/submissions/1261e426-cccd-44c1-8189-92c32da2a661

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (Q : Plank) {w : ℝ} (hw : 0 < w) {x : Plane}
    (hx : ∀ j : ℕ, inner ℝ x Q.n ≠ Q.mid - nPieces Q w * w / 2 + j * w) {j j' : ℕ}
    (hj : x ∈ (piece Q hw j).carrier) (hj' : x ∈ (piece Q hw j').carrier) : j = j' := by
  simp only [Plank.carrier, piece, mem_setOf_eq] at hj hj'
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
    have : inner ℝ x Q.n = Q.mid - nPieces Q w * w / 2 + (j + 1 : ℕ) * w := by
      push_cast; nlinarith
    exact hx _ this
  · have h' : (j' : ℝ) + 1 ≤ j := by exact_mod_cast h
    have : inner ℝ x Q.n = Q.mid - nPieces Q w * w / 2 + (j' + 1 : ℕ) * w := by
      push_cast; nlinarith
    exact hx _ this
end Annulus
