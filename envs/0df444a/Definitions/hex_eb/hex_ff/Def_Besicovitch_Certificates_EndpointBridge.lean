-- Prove2me | Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
-- name    : Besicovitch_Certificates_EndpointBridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:11:09.840933+00:00
-- url     : https://prove2.me/theorems/ebff44e3-98e7-5630-8090-756b606bf71a
-- title:
--   Endpoint Bridge
-- statement:
--   Definitions and structural lemmas for Endpoint Bridge, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointBridge.lean

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Theorems.hex_e3.hex_41.Thm_Besicovitch_existsUnique_isEndpointPolynomialPair

set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
namespace Besicovitch
def certifiedEndpointPair : ℝ × ℝ :=
  Classical.choose existsUnique_isEndpointPolynomialPair.exists
end Besicovitch


