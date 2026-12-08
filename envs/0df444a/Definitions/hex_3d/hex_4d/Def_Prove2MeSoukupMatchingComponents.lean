-- Prove2me | Definitions.hex_3d.hex_4d.Def_Prove2MeSoukupMatchingComponents
-- name    : Prove2MeSoukupMatchingComponents
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:31:04.546559+00:00
-- url     : https://prove2.me/theorems/3d4d2c59-cc18-511b-8a6a-01f8d7a9da92
-- title:
--   The exact connected components of the two-pair matching-step graph — definitions
-- statement:
--   Pairs use two distinct endpoints on one shore. The auxiliary relation is symmetric and allows either matching of a pair to an opposite-shore pair. Ordering the stored endpoints has no effect on these tests or the component result for matchable pairs. The component comparison considers both endpoint bijections in the original bipartite relation.
-- source:
--   Soukup, Problem 1.4, ZFC matching-component lemma, https://arxiv.org/html/2610.08027v1#S1

import Mathlib

namespace Prove2MeSoukupMatchingComponents

abbrev Pair (X : Type*) := {p : X × X | p.1 ≠ p.2}
abbrev SameShore (L U : Type*) := Pair L ⊕ Pair U

def OriginalAdj {L U : Type*} (R : L → U → Prop) (a b : L ⊕ U) : Prop :=
  match a,b with
  | .inl x,.inr y => R x y
  | .inr y,.inl x => R x y
  | _,_ => False

def FitsMatching {L U : Type*} (R : L → U → Prop) (a : Pair L) (b : Pair U) : Prop :=
  (R a.val.1 b.val.1 ∧ R a.val.2 b.val.2) ∨ (R a.val.1 b.val.2 ∧ R a.val.2 b.val.1)

def Step {L U : Type*} (R : L → U → Prop) (a b : SameShore L U) : Prop :=
  match a,b with
  | .inl x,.inr y => FitsMatching R x y
  | .inr y,.inl x => FitsMatching R x y
  | _,_ => False

def Matchable {L U : Type*} (R : L → U → Prop) (a : SameShore L U) : Prop :=
  ∃ b, Step R a b

def ends {L U : Type*} (a : SameShore L U) : (L ⊕ U) × (L ⊕ U) :=
  match a with
  | .inl x => (.inl x.val.1,.inl x.val.2)
  | .inr y => (.inr y.val.1,.inr y.val.2)

def SameLabels {L U : Type*} (R : L → U → Prop) (a b : SameShore L U) : Prop :=
  let C := Relation.ReflTransGen (OriginalAdj R)
  let x := ends a
  let y := ends b
  (C x.1 y.1 ∧ C x.2 y.2) ∨ (C x.1 y.2 ∧ C x.2 y.1)

end Prove2MeSoukupMatchingComponents


