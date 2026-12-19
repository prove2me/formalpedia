-- Prove2me | Definitions.hex_3a.hex_1e.Def_P05_TriangleIncidenceGapModel
-- name    : P05_TriangleIncidenceGapModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-19T04:04:05.912579+00:00
-- url     : https://prove2.me/theorems/3a1ee6ee-e72f-50cf-9233-15cacf5230df
-- title:
--   Integer counting assumptions for a triangle-incidence gap
-- statement:
--   For naturals s,r,e and a list ds of vertex degrees, the model imposes e + 3*r = 21, 2*e <= 3*(s-r), r <= s, ds.sum = 2*e, every degree in ds at least 4, nonempty remaining edges imply at least 5 vertices, and e = 0 implies s = r. The Statement concludes s = 7 or s >= 11.
-- source:
--   P13 workbench A/P05-triangle-incidence-gap-20261208T141300Z/Proof.lean and README.md; original P05 event P05-20261208T140900Z. Only the arithmetic and graph-counting layer is proved, not the extremal orthogonal-array bridge or a construction; no OWF/PRG claim.

import Std

namespace P05TriangleIncidence

def Statement : Prop :=
  ∀ (s r e : Nat) (ds : List Nat),
    e + 3 * r = 21 →
    2 * e ≤ 3 * (s - r) →
    r ≤ s →
    ds.sum = 2 * e →
    (∀ d ∈ ds, 4 ≤ d) →
    (e ≠ 0 → 5 ≤ ds.length) →
    (e = 0 → s = r) →
    s = 7 ∨ 11 ≤ s

end P05TriangleIncidence


