-- Prove2me | solution 1 for Gleason.flip_r
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:50:19.126199+00:00
-- url     : https://prove2.me/submissions/18e37379-387c-4c55-b014-5c250fdf8e02

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_a5.hex_26.Thm_Gleason_rot_rot_r
public import Theorems.hex_8f.hex_bb.Thm_Gleason_norm_rot


set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r) {h : EuclideanSpace ℝ (Fin 3) → ℝ}
  (heven : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (-s) = h s)
  (hrotp : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (rot p s) = -h s)
  (hrotr : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (rot r s) = -h s)
include F heven hrotp hrotr
omit hrotp
namespace Gleason
theorem _root_.solution (s : EuclideanSpace ℝ (Fin 3)) (hs : ‖s‖ = 1) : h (reflect r s) = h s := by
  have h1 : reflect r s = -(rot r (rot r s)) := by rw [reflect, rot_rot_r F]; abel
  rw [h1, heven _ (norm_rot F.hr (norm_rot F.hr hs)), hrotr _ (norm_rot F.hr hs), hrotr s hs,
    neg_neg]
end Gleason
