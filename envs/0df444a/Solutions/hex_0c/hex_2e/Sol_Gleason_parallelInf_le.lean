-- Prove2me | solution 1 for Gleason.parallelInf_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:42:12.401306+00:00
-- url     : https://prove2.me/submissions/b410576f-da56-4ba7-801f-9770af12aa1b

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Theorems.hex_e8.hex_fd.Thm_Gleason_mem_parallelValues
public import Theorems.hex_a1.hex_63.Thm_Gleason_bddBelow_parallelValues

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → ℝ} {l : ℝ}
namespace Gleason
theorem _root_.solution (h0 : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → 0 ≤ f u)
    {s : EuclideanSpace ℝ (Fin 3)} (hs : s ∈ northern p) :
    parallelInf p f (latitude p s) ≤ f s :=
  csInf_le (bddBelow_parallelValues h0) (mem_parallelValues hs)
end Gleason
