-- Prove2me | solution 1 for Gleason.ext_coe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:15:32.390584+00:00
-- url     : https://prove2.me/submissions/7636ddff-2c5e-4077-bc30-d2719b225b3f

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution {x y : EuclideanSpace ℝ (Fin 3)} (h : ⇑x = ⇑y) : x = y :=
  PiLp.ext fun i => congrFun h i
end Gleason
