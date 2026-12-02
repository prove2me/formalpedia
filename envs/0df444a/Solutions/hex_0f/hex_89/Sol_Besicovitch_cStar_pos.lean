-- Prove2me | solution 1 for Besicovitch.cStar_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:03.446558+00:00
-- url     : https://prove2.me/submissions/c1f35e94-f8b9-4c02-9985-830b367a8fda

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Theorems.hex_fe.hex_97.Thm_Besicovitch_one_lt_cStar_and_cStar_lt_two

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution : 0 < cStar := zero_lt_one.trans one_lt_cStar_and_cStar_lt_two.1
end Besicovitch
