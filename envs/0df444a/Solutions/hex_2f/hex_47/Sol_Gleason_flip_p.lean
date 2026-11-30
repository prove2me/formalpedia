-- Prove2me | solution 1 for Gleason.flip_p
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:46:14.275652+00:00
-- url     : https://prove2.me/submissions/30923076-a60f-4373-a9ae-d3d153adceb9

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_41.hex_47.Thm_Gleason_rot_rot_p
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
omit hrotr
namespace Gleason
theorem _root_.solution (s : EuclideanSpace ℝ (Fin 3)) (hs : ‖s‖ = 1) : h (reflect p s) = h s := by
  have h1 : reflect p s = -(rot p (rot p s)) := by rw [reflect, rot_rot_p F]; abel
  rw [h1, heven _ (norm_rot F.hp (norm_rot F.hp hs)), hrotp _ (norm_rot F.hp hs), hrotp s hs,
    neg_neg]
end Gleason
