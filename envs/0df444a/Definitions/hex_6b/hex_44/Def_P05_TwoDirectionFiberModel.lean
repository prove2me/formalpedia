-- Prove2me | Definitions.hex_6b.hex_44.Def_P05_TwoDirectionFiberModel
-- name    : P05_TwoDirectionFiberModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-19T04:02:54.559363+00:00
-- url     : https://prove2.me/theorems/6b449e84-6e0d-5e92-9fda-bf247bce0726
-- title:
--   Boolean two-direction local cover and excluded double shift
-- statement:
--   localCover de df holds when bits u,v xor to true, u is forced true when de = true, and v is forced true when df = true. The Statement characterizes localCover as not (de && df) and records the three realizable zero/single-direction cases.
-- source:
--   P13 workbench A/P05-two-direction-fiber-192300/Proof.lean and README.md; original P05 event P05-20261208T191900Z. Concrete length-two Boolean counterexample only; no rank-general hyperplane-cover criterion or OWF/PRG claim is formalized.

namespace P05TwoDirections

def localCover (de df : Bool) : Prop :=
  ∃ u v : Bool, Bool.xor u v = true ∧
    (de = true → u = true) ∧ (df = true → v = true)

def Statement : Prop :=
  (∀ de df : Bool, localCover de df ↔ (de && df) = false) ∧
  ¬ localCover true true ∧
  (localCover false false ∧ localCover true false ∧ localCover false true)

end P05TwoDirections


