-- Prove2me | Definitions.hex_2c.hex_ab.Def_MOP_ConvexUnionGap
-- name    : MOP_ConvexUnionGap
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:36:53.556968+00:00
-- url     : https://prove2.me/theorems/2cabe7ce-c0a9-52fa-9596-17786cdce283

import Definitions.hex_bd.hex_83.Def_MOP_SimplicialLift

noncomputable section

namespace MindUploadOpen.ConvexUnionGap

open MindUploadOpen.ConvexCodes

def commonIntersection {n d : ℕ} (U : Fin n → Set (Space d))
    (s : Finset (Fin n)) : Set (Space d) :=
  if s = ∅ then convexHull ℝ (⋃ i, U i)
  else {x | ∀ i ∈ s, x ∈ U i}

def nerveOf {n d : ℕ} (U : Fin n → Set (Space d)) : Code n :=
  {s | (commonIntersection U s).Nonempty}

def Representable (n d : ℕ) (K : Code n) : Prop :=
  ∃ U : Fin n → Set (Space d),
    (∀ i, Convex ℝ (U i)) ∧ nerveOf U = K

def UnionRepresentable (n d : ℕ) (K : Code n) : Prop :=
  ∃ U : Fin n → Set (Space d),
    (∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) ∧
    Convex ℝ (⋃ i, U i) ∧ nerveOf U = K

def ClosedUnionRepresentable (n d : ℕ) (K : Code n) : Prop :=
  ∃ U : Fin n → Set (Space d),
    (∀ i, IsClosed (U i) ∧ Convex ℝ (U i)) ∧
    IsClosed (⋃ i, U i) ∧ Convex ℝ (⋃ i, U i) ∧ nerveOf U = K

end MindUploadOpen.ConvexUnionGap


