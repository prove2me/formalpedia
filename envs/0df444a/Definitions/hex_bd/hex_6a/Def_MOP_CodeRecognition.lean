-- Prove2me | Definitions.hex_bd.hex_6a.Def_MOP_CodeRecognition
-- name    : MOP_CodeRecognition
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:39:03.160737+00:00
-- url     : https://prove2.me/theorems/bd6a3ac7-8daf-54ed-83db-e5b466e9be32

import Mathlib
import Definitions.hex_4f.hex_34.Def_MOP_ConvexCodes
import Mathlib.Computability.RE
import Mathlib.Data.Nat.Bitwise

namespace MindUploadOpen.CodeRecognition

/-- A finite neural code on `n` neurons is encoded by a list of codewords.
    The bit in position `i` of a codeword records whether neuron `i` is
    active in the corresponding region. -/
structure Code where
  neuronCount : Nat
  codewords : List Nat

namespace Code

/-- Membership of the codeword encoded by `word` in a finite neural code. -/
def Mem (C : Code) (word : Nat) : Prop :=
  word ∈ C.codewords

/-- Bitwise membership: neuron `i` is active in codeword `word` when the
    `i`-th bit of `word` is set. -/
def bitMem (word i : Nat) : Prop :=
  Nat.testBit word i = true

/-- A code is `d`-dimensional open convex when its codewords are exactly the
    nonempty regions determined by an open convex set in `ℝ^d` for each
    neuron. -/
def IsOpenConvexInDim (C : Code) (d : Nat) : Prop :=
  ∃ U : Fin C.neuronCount → Set (EuclideanSpace ℝ (Fin d)),
    (∀ i, IsOpen (U i)) ∧
    (∀ i, Convex ℝ (U i)) ∧
    ∀ word : Nat,
      Mem C word ↔
        ∃ x : EuclideanSpace ℝ (Fin d),
          ∀ i : Fin C.neuronCount,
            bitMem word i.val ↔ x ∈ U i

/-- A code is open convex when it has an open convex realization in some
    finite dimension. -/
def IsOpenConvex (C : Code) : Prop :=
  ∃ d : Nat, IsOpenConvexInDim C d

/-- A code is planar open convex when it has an open convex realization in
    the plane. -/
def IsPlanarOpenConvex (C : Code) : Prop :=
  IsOpenConvexInDim C 2

/-- A code has an open polytope realization when, in some dimension, each
    neuron corresponds to the interior of a polytope and the codewords are
    exactly the nonempty regions. -/
def HasOpenPolytopeRealization (C : Code) : Prop :=
  ∃ d : Nat,
    ∃ U : Fin C.neuronCount → Set (EuclideanSpace ℝ (Fin d)),
      (∀ i, ∃ s : Finset (EuclideanSpace ℝ (Fin d)), U i = interior (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin d))))) ∧
      ∀ word : Nat,
        Mem C word ↔
          ∃ x : EuclideanSpace ℝ (Fin d),
            ∀ i : Fin C.neuronCount,
              bitMem word i.val ↔ x ∈ U i

end Code

/-- The decision problem for open convex neural codes, presented as a
    predicate on codes: does this code have an open convex realization? -/
def OpenConvexRecognition : Code → Prop :=
  Code.IsOpenConvex

/-- The planar decision problem for open convex neural codes. -/
def PlanarOpenConvexRecognition : Code → Prop :=
  Code.IsPlanarOpenConvex

/-- The recognition predicate for codes with an open polytope realization. -/
def OpenPolytopeRecognition : Code → Prop :=
  Code.HasOpenPolytopeRealization

end MindUploadOpen.CodeRecognition


