-- Prove2me | solution 1 for Besicovitch.sStar_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:21:12.900837+00:00
-- url     : https://prove2.me/submissions/63283810-094c-4d97-ba30-d58687a5c0a5

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Theorems.hex_8c.hex_77.Thm_Besicovitch_half_lt_sStar

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution : 0 < sStar :=
  (by norm_num : (0 : ℝ) < 1 / 2).trans half_lt_sStar
end Besicovitch
