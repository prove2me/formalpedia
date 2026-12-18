-- Prove2me | Definitions.hex_77.hex_bb.Def_P08_ReachabilityClosure
-- name    : P08_ReachabilityClosure
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T08:20:39.644056+00:00
-- url     : https://prove2.me/theorems/77bb256b-14ec-5b4a-832c-c3c3ee771555
-- title:
--   Reflexive directed paths and reachability from a set
-- statement:
--   For an arbitrary binary relation, a path is either reflexive or extended by one relation edge. The reachability closure of a set consists of endpoints of paths from that set.
-- source:
--   P08 residual-closure component. Standard reachability closure; no claim of mathematical originality.

import Mathlib.Data.Set.Defs

namespace FixedCutProjection

variable {V : Type*}

inductive Path (R : V → V → Prop) : V → V → Prop where
  | refl (x : V) : Path R x x
  | cons {x y z : V} : Path R x y → R y z → Path R x z

def reachFrom (R : V → V → Prop) (S : Set V) : Set V :=
  {y | ∃ x, x ∈ S ∧ Path R x y}

end FixedCutProjection


