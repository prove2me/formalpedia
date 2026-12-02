-- Prove2me | Definitions.hex_61.hex_de.Def_Besicovitch_SixPoint_Normalization
-- name    : Besicovitch_SixPoint_Normalization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T10:51:06.000166+00:00
-- url     : https://prove2.me/theorems/61de1b5f-13d5-5cb1-9e15-4cc924c028d0
-- title:
--   Normalization
-- statement:
--   Definitions and structural lemmas for Normalization, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Normalization.lean

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace SixPointConfiguration
def normalize (configuration : SixPointConfiguration E)
    (origin : E) (scale : ℝ) :
    SixPointConfiguration E :=
  fun color label ↦ scale⁻¹ • (configuration color label - origin)
end SixPointConfiguration
end Besicovitch


