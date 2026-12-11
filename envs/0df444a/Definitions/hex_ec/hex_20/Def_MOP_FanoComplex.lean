-- Prove2me | Definitions.hex_ec.hex_20.Def_MOP_FanoComplex
-- name    : MOP_FanoComplex
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T16:27:00.82057+00:00
-- url     : https://prove2.me/theorems/ec206a61-9b10-5517-826d-295dd01a6ccf

import Definitions.hex_61.hex_92.Def_MOP_SparseDimensions

noncomputable section

namespace MindUploadOpen.FanoNerve

open MindUploadOpen.ConvexCodes

def triples : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5},
    {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}

def fanoCode : Code 7 :=
  {s | s ∈ triples ∨ s.card ≤ 1}

def fanoComplex : Code 7 :=
  {s | ∃ t ∈ triples, s ⊆ t}

def RepresentsNerve (d : ℕ) : Prop :=
  ∃ U : Fin 7 → Set (Space d),
    (∀ i, Convex ℝ (U i)) ∧
    ∀ s : Finset (Fin 7),
      (∃ x : Space d, ∀ i ∈ s, x ∈ U i) ↔ s ∈ fanoComplex

def ClosedConvexIn (n d : ℕ) (C : Code n) : Prop :=
  MindUploadOpen.SparseDimensions.ClosedConvexIn n d C

def OpenConvexIn (n d : ℕ) (C : Code n) : Prop :=
  MindUploadOpen.ConvexCodes.OpenConvexIn n d C

end MindUploadOpen.FanoNerve

namespace MindUploadOpen.CodeRecognition

def ClosedConvexIn (n d : ℕ) (C : MindUploadOpen.ConvexCodes.Code n) : Prop :=
  MindUploadOpen.SparseDimensions.ClosedConvexIn n d C

end MindUploadOpen.CodeRecognition


