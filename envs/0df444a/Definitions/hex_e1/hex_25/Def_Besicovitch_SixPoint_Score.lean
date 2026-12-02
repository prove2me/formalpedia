-- Prove2me | Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score
-- name    : Besicovitch_SixPoint_Score
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T10:51:37.567083+00:00
-- url     : https://prove2.me/theorems/e125f48f-4910-5c72-bbb7-d87a3849c780
-- title:
--   Score
-- statement:
--   Definitions and structural lemmas for Score, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Score.lean

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
namespace Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
namespace SixPointPacking
variable {configuration configuration' : SixPointConfiguration E}
def transport (packing : SixPointPacking configuration)
    (hdistance : ∀ i j : packing.support, i ≠ j → i.1.1 = j.1.1 →
      dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) ≤
        dist (configuration' i.1.1 i.1.2) (configuration' j.1.1 j.1.2)) :
    SixPointPacking configuration' where
  support := packing.support
  meets_color := packing.meets_color
  radius := packing.radius
  same_color_disjoint i j hij hcolor :=
    (packing.same_color_disjoint i j hij hcolor).trans (hdistance i j hij hcolor)
end SixPointPacking
end Besicovitch


