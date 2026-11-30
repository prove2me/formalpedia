-- Prove2me | solution 1 for Gleason.sub_inner_smul_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:41:09.499483+00:00
-- url     : https://prove2.me/submissions/f51f24e1-17d2-45bc-a0b7-155481470e9b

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
theorem _root_.solution (hp : ‖p‖ = 1) (hs : s ∈ northern p) (hsp : s ≠ p) :
    p - ⟪p, s⟫_ℝ • s ≠ 0 := by
  intro h
  have hps : p = ⟪p, s⟫_ℝ • s := sub_eq_zero.mp h
  have h1 : ‖p‖ = ‖⟪p, s⟫_ℝ • s‖ := by conv_lhs => rw [hps]
  rw [hp, norm_smul, hs.1, mul_one, Real.norm_eq_abs, abs_of_nonneg hs.2] at h1
  rw [← h1, one_smul] at hps
  exact hsp hps.symm
end Gleason
