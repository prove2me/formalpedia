-- Prove2me | solution 1 for Gleason.pole_mem_northern
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:40:28.762629+00:00
-- url     : https://prove2.me/submissions/92e166a1-f575-4ba5-9bb7-11cd684dc745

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
theorem _root_.solution (hp : ‖p‖ = 1) : p ∈ northern p :=
  ⟨hp, by rw [real_inner_self_eq_norm_sq, hp]; norm_num⟩
end Gleason
