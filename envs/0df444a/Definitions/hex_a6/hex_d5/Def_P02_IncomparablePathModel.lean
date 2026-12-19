-- Prove2me | Definitions.hex_a6.hex_d5.Def_P02_IncomparablePathModel
-- name    : P02_IncomparablePathModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:31:42.078235+00:00
-- url     : https://prove2.me/theorems/a6d5f64f-14e9-5732-a9b0-eda26eb774f5
-- title:
--   Paths of adjacent incomparable points in a relation
-- statement:
--   For a relation R, points x and y are incomparable if neither R(x,y) nor R(y,x) holds. A path in C starts at a point satisfying C and extends one edge at a time to a point satisfying C that is incomparable with its immediate predecessor. A path may have zero edges.
-- source:
--   Historical P13 workbench A/P02-incomparable-block-orientation-205300/Proof.lean, P02Blocks.noFlip and P02Blocks.pathOrientation (SHA-256 d08c0c02fd0c01c15c5bd7b339794668cc4bf683c9d147b7c25890b4c4ad3337). Scope from README.md.

import Std

namespace P02Blocks

variable {Q : Type}

def incomparable (R : Q → Q → Prop) (x y : Q) :=
  ¬ R x y ∧ ¬ R y x

inductive IncPath (R : Q → Q → Prop) (C : Q → Prop) : Q → Q → Prop
  | refl {x} (hx : C x) : IncPath R C x x
  | step {x y z} (path : IncPath R C x y) (hz : C z)
      (edge : incomparable R y z) : IncPath R C x z

def Statement : Prop :=
  ∀ {Q : Type} (R : Q → Q → Prop), (∀ x y z, R x y → R y z → R x z) →
    (∀ x z v, incomparable R x z → (R x v ∨ R v x) → (R z v ∨ R v z) →
      (R x v ↔ R z v)) ∧
    (∀ (C : Q → Prop) (v : Q), (∀ x, C x → R x v ∨ R v x) →
      ∀ {x y}, IncPath R C x y → (R x v ↔ R y v))

end P02Blocks


