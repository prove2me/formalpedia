-- Prove2me | Definitions.hex_d0.hex_13.Def_MUT_ReplacementWords
-- name    : MUT_ReplacementWords
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:54:43.855541+00:00
-- url     : https://prove2.me/theorems/d0139efc-a7fd-5cac-96c6-07f0c804d5fb
-- title:
--   Replacement words and witnessed adjacent exchanges
-- statement:
--   Replacement words evaluate by right folding the replacement maps. An adjacent exchange retains a prefix and suffix and exchanges two neighboring indices.
-- source:
--   MUT-C16-L2, https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.vhhkqh9qi58k#heading=h.v37zbm55qlbx

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section

namespace MindUploadingTheory

def replacementEval {X I : Type} (R : I → X → X) (word : List I) (x : X) : X :=
  word.foldr (fun i y => R i y) x

def replacementSwap {I : Type} (word next : List I) (i j : I) : Prop :=
  ∃ pre post : List I,
    word = pre ++ (i :: j :: post) ∧
    next = pre ++ (j :: i :: post)

end MindUploadingTheory


