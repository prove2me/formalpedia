-- Prove2me | solution 1 for Gleason.quadFrame_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:06.274336+00:00
-- url     : https://prove2.me/submissions/141cfe94-a48a-43cf-a5e4-d863640150ac

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r) {M α m W : ℝ}
include F
omit F
namespace Gleason
theorem _root_.solution (hM : 0 ≤ M) (hα : 0 ≤ α) (hm : 0 ≤ m) (s : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ quadFrame M α m p q r s := by
  unfold quadFrame; positivity
end Gleason
