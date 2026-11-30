-- Prove2me | solution 1 for Gleason.parallelInf_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:46:14.767235+00:00
-- url     : https://prove2.me/submissions/14ba9d57-ea4d-4281-8992-a618f9f12145

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Theorems.hex_c7.hex_2a.Thm_Gleason_parallelValues_nonempty

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → ℝ} {l : ℝ}
namespace Gleason
theorem _root_.solution (hp : ‖p‖ = 1)
    (h0 : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → 0 ≤ f u) (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ parallelInf p f l := by
  refine le_csInf (parallelValues_nonempty hp hl) ?_
  rintro _ ⟨s, ⟨hs, -⟩, rfl⟩
  exact h0 s hs.1
end Gleason
