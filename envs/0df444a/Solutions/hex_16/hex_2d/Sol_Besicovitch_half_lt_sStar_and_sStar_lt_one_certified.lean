-- Prove2me | solution 1 for Besicovitch.half_lt_sStar_and_sStar_lt_one_certified
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:14:51.025097+00:00
-- url     : https://prove2.me/submissions/9d2f140d-e98a-4dfa-be02-049d9b3301dd

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Theorems.hex_0e.hex_16.Thm_Besicovitch_exists_isEndpointPair
public import Theorems.hex_c2.hex_5d.Thm_Besicovitch_half_lt_sStar_and_sStar_lt_one


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution : 1 / 2 < sStar ∧ sStar < 1 :=
  half_lt_sStar_and_sStar_lt_one exists_isEndpointPair
end Besicovitch
