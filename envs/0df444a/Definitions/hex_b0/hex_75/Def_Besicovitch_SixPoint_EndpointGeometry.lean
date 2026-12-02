-- Prove2me | Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
-- name    : Besicovitch_SixPoint_EndpointGeometry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T10:52:41.798567+00:00
-- url     : https://prove2.me/theorems/b075d1db-c48a-5e20-bdc3-3811aa50e87d
-- title:
--   Endpoint Geometry
-- statement:
--   Definitions and structural lemmas for Endpoint Geometry, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointGeometry.lean

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
namespace SixPointConfiguration
def rootDisplacement (configuration : SixPointConfiguration E) : E :=
  configuration .blue .root - configuration .red .root
def redDisplacement (configuration : SixPointConfiguration E) (label : SixPointLabel) :
    E :=
  configuration .red label - configuration .red .root
def bluePullback (configuration : SixPointConfiguration E) (label : SixPointLabel) :
    E :=
  configuration .blue .root - configuration .blue label
end SixPointConfiguration
end Besicovitch


