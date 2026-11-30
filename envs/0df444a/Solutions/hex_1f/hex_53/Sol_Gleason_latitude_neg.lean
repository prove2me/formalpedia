-- Prove2me | solution 1 for Gleason.latitude_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:40:05.937065+00:00
-- url     : https://prove2.me/submissions/59976ee6-9f65-4b99-80ac-901fed0d78c8

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p s : EuclideanSpace ℝ (Fin 3)}
namespace Gleason
theorem _root_.solution (p s : EuclideanSpace ℝ (Fin 3)) : latitude p (-s) = latitude p s := by
  rw [latitude, latitude, inner_neg_right, neg_sq]
end Gleason
