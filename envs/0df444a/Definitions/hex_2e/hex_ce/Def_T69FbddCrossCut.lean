-- Prove2me | Definitions.hex_2e.hex_ce.Def_T69FbddCrossCut
-- name    : T69FbddCrossCut
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:00:13.887438+00:00
-- url     : https://prove2.me/theorems/2ece5f3f-790e-5dda-8109-afdf92083d3c
-- title:
--   Directed paths and cross-cut certificates on a complete state graph
-- statement:
--   `Path edge x y` is the reflexive finite edge-path relation. `CrossCutCertificate` records root/target membership on opposite sides of the cut, topological monotonicity, local forward and backward closure, and exclusion only of a front-to-back edge that actually crosses the cut. The edge relation is the original complete state graph, not a compressed quotient.
-- source:
--   TradeCatLabs imported FBDD research progress, Git revision 0f99ff2d152809bffabf2e6ee787db73f78a15b7, source blob 720a73805f21aef0499c7c3c49f400ffcf16ffeb.

namespace FBDDUnreachability

/- `PathTo edge target x` encodes a finite directed path from `x` to the fixed
   target. Keeping the target as an inductive parameter makes path induction
   preserve the destination. -/
inductive PathTo {V : Type} (edge : V → V → Prop) (target : V) : V → Prop
  | nil : PathTo edge target target
  | cons {x y : V} : edge x y → PathTo edge target y → PathTo edge target x

def Path {V : Type} (edge : V → V → Prop) (x y : V) : Prop :=
  PathTo edge y x

/- A cut certificate on the complete state graph. `after` marks the suffix of
   the topological cut; `front` is forward closed inside the prefix and
   `back` is backward closed inside the suffix. The crossing exclusion applies
   only to edges that actually cross the cut from `front` to `back`. A
   compressed state representation must separately verify this boundary
   compatibility on the original graph. -/
structure CrossCutCertificate {V : Type} (edge : V → V → Prop)
    (after front back : V → Prop) (root target : V) : Prop where
  rootInFront : front root
  rootBeforeCut : ¬ after root
  targetInBack : back target
  targetAfterCut : after target
  topologicalCut : ∀ ⦃x y⦄, edge x y → after x → after y
  frontClosed : ∀ ⦃x y⦄, front x → edge x y → ¬ after y → front y
  backClosed : ∀ ⦃x y⦄, back y → edge x y → after x → back x
  noFrontToBackCrossing : ∀ ⦃x y⦄, front x → ¬ after x → back y →
    after y → edge x y → False

end FBDDUnreachability


