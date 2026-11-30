-- Prove2me | solution 1 for Gleason.cross_eq_neg_cross
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:19:52.507492+00:00
-- url     : https://prove2.me/submissions/364a2e01-afbb-449f-81e3-e316d49415f2

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_22.hex_99.Thm_Gleason_ext_coe

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution (x y : EuclideanSpace ℝ (Fin 3)) : cross x y = -cross y x := by
  apply ext_coe
  rw [WithLp.ofLp_neg, coe_cross, coe_cross, cross_anticomm]
end Gleason
