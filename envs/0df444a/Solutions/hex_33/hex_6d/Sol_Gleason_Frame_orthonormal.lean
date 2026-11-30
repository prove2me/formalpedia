-- Prove2me | solution 1 for Gleason.Frame.orthonormal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:12:36.516958+00:00
-- url     : https://prove2.me/submissions/35908de4-df4c-4354-bf11-b4e24945e948

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_6a.hex_59.Thm_Gleason_Frame_hq1
public import Theorems.hex_fc.hex_46.Thm_Gleason_orthonormal_triple_iff


set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.Frame
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r)
include F
namespace Gleason.Frame
theorem _root_.solution : Orthonormal ℝ ![p, q, r] :=
  orthonormal_triple_iff.mpr ⟨F.hp, F.hq1, F.hr, F.hpq, F.hpr, F.hqr⟩
end Gleason.Frame
