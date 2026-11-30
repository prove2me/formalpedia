-- Prove2me | solution 1 for Gleason.mem_equator_of_latitude_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:40:38.305808+00:00
-- url     : https://prove2.me/submissions/ffe0b467-705e-4f2e-b124-17caafb99134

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
theorem _root_.solution (hs : s ∈ northern p) (hl : latitude p s = 0) :
    s ∈ equator p :=
  ⟨hs.1, pow_eq_zero_iff two_ne_zero |>.mp hl⟩
end Gleason
