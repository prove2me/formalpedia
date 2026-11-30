-- Prove2me | solution 1 for Gleason.IsFrameFunction.descent_lt_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:23.219739+00:00
-- url     : https://prove2.me/submissions/14f1168b-d0d3-40ad-87e3-1c77460902d7

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Theorems.hex_72.hex_0d.Thm_Gleason_norm_coldest
public import Theorems.hex_1a.hex_b9.Thm_Gleason_inner_pole_cross_coldest
public import Theorems.hex_c8.hex_bb.Thm_Gleason_IsFrameFunction_equator_lt_add
public import Theorems.hex_36.hex_9c.Thm_Gleason_IsFrameFunction_four_point
public import Theorems.hex_d2.hex_d7.Thm_Gleason_inner_coldest_self
public import Theorems.hex_a2.hex_63.Thm_Gleason_inner_cross_left
public import Theorems.hex_33.hex_02.Thm_Gleason_inner_cross_right
public import Theorems.hex_21.hex_31.Thm_Gleason_norm_cross_of_orthonormal


set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W m : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
namespace Gleason.IsFrameFunction
theorem _root_.solution (hf : IsFrameFunction ℝ f W) (hp : ‖p‖ = 1) {M ξ : ℝ}
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M) (hpξ : M - ξ < f p)
    (hE : ∀ e ∈ equator p, f e = m)
    {s s' : EuclideanSpace ℝ (Fin 3)} (hs : s ∈ northern p) (hsp : s ≠ p)
    (hs' : s' ∈ descent p s) : f s' - ξ < f s := by
  have hc1 : ‖coldest p s‖ = 1 := norm_coldest hp hs hsp
  have hsc : ⟪s, coldest p s⟫_ℝ = 0 := inner_coldest_self p hs.1
  have hs'c : ⟪s', coldest p s⟫_ℝ = 0 := hs'.2
  have hs'1 : ‖s'‖ = 1 := hs'.1.1
  have ht : ‖cross s (coldest p s)‖ = 1 := norm_cross_of_orthonormal hs.1 hc1 hsc
  have ht' : ‖cross s' (coldest p s)‖ = 1 := norm_cross_of_orthonormal hs'1 hc1 hs'c
  have h4 := hf.four_point hc1 hs.1 ht hs'1 ht' hsc
    (by rw [real_inner_comm]; exact inner_cross_right s _) hs'c
    (by rw [real_inner_comm]; exact inner_cross_right s' _) (inner_cross_left s _)
    (inner_cross_left s' _)
  have htE : f (cross s (coldest p s)) = m := hE _ ⟨ht, inner_pole_cross_coldest p s⟩
  have ht'm : m - ξ < f (cross s' (coldest p s)) := hf.equator_lt_add hp hM hpξ hE ht'
  linarith
end Gleason.IsFrameFunction
