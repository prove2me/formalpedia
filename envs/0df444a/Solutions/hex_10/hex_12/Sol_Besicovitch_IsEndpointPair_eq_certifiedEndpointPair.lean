-- Prove2me | solution 1 for Besicovitch.IsEndpointPair.eq_certifiedEndpointPair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:12:35.262061+00:00
-- url     : https://prove2.me/submissions/aff52291-925e-43ca-9254-d2f51e288b68

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Theorems.hex_7d.hex_88.Thm_Besicovitch_IsEndpointPolynomialPair_eq_certifiedEndpointPair
public import Theorems.hex_ce.hex_98.Thm_Besicovitch_IsEndpointPair_isEndpointPolynomialPair


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
namespace IsEndpointPair
theorem _root_.solution {c B : ℝ} (h : IsEndpointPair c B) :
    (c, B) = certifiedEndpointPair :=
  h.isEndpointPolynomialPair.eq_certifiedEndpointPair
end IsEndpointPair
end Besicovitch
