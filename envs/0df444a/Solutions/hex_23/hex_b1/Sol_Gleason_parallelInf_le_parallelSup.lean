-- Prove2me | solution 1 for Gleason.parallelInf_le_parallelSup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:48:56.535038+00:00
-- url     : https://prove2.me/submissions/24cd9f01-c8b8-4de1-962c-d82ac892932f

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Theorems.hex_c7.hex_2a.Thm_Gleason_parallelValues_nonempty
public import Theorems.hex_7d.hex_8b.Thm_Gleason_bddAbove_parallelValues
public import Theorems.hex_a1.hex_63.Thm_Gleason_bddBelow_parallelValues

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → ℝ} {l : ℝ}
namespace Gleason
theorem _root_.solution (hp : ‖p‖ = 1)
    (h0 : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → 0 ≤ f u)
    (h1 : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ 1) (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    parallelInf p f l ≤ parallelSup p f l := by
  obtain ⟨x, hx⟩ := parallelValues_nonempty (f := f) hp hl
  exact (csInf_le (bddBelow_parallelValues h0) hx).trans (le_csSup (bddAbove_parallelValues h1) hx)
end Gleason
