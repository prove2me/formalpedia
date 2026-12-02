-- Prove2me | Definitions.hex_b3.hex_42.Def_Besicovitch_SixPoint_Realization
-- name    : Besicovitch_SixPoint_Realization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T10:51:43.673481+00:00
-- url     : https://prove2.me/theorems/b3428b66-9b12-5145-8c06-be844a7c8b0f
-- title:
--   Realization
-- statement:
--   Definitions and structural lemmas for Realization, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Realization.lean

module
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open scoped BigOperators
namespace Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
namespace SixPointPacking
variable {normalized physical : SixPointConfiguration E}
def ballUnionAt (packing : SixPointPacking normalized) (physical : SixPointConfiguration E)
    (scale : ℝ) : Set E :=
  finiteBallUnion packing.support
    (fun i ↦ physical i.1.1 i.1.2) (fun i ↦ scale * packing.radius i)
end SixPointPacking
end Besicovitch


