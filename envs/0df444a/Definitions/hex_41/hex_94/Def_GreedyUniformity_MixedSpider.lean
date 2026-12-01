-- Prove2me | Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
-- name    : GreedyUniformity_MixedSpider
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T18:55:10.4621+00:00
-- url     : https://prove2.me/theorems/4194f3f3-2f90-5e4d-9f1f-7e16395394c2
-- title:
--   Mixed Spider
-- statement:
--   Definitions and structural lemmas for Mixed Spider, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace GreedyUniformity
inductive MixedSpiderVertex (k l : ℕ)
  | center
  | inner (i : Fin k)
  | outer (i : Fin k)
  | leaf (r : Fin l)
  deriving DecidableEq, Fintype
def mixedSpiderRel {k l : ℕ} :
    MixedSpiderVertex k l → MixedSpiderVertex k l → Prop
  | .center, .inner _ => True
  | .inner i, .outer j => i = j
  | .center, .leaf _ => True
  | _, _ => False
def mixedSpider (k l : ℕ) : SimpleGraph (MixedSpiderVertex k l) :=
  SimpleGraph.fromRel mixedSpiderRel
def mixedSpiderVertexEquiv (k l : ℕ) :
    MixedSpiderVertex k l ≃ Unit ⊕ (Fin k ⊕ (Fin k ⊕ Fin l)) where
  toFun
    | .center => Sum.inl ()
    | .inner i => Sum.inr (Sum.inl i)
    | .outer i => Sum.inr (Sum.inr (Sum.inl i))
    | .leaf r => Sum.inr (Sum.inr (Sum.inr r))
  invFun
    | Sum.inl _ => .center
    | Sum.inr (Sum.inl i) => .inner i
    | Sum.inr (Sum.inr (Sum.inl i)) => .outer i
    | Sum.inr (Sum.inr (Sum.inr r)) => .leaf r
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with x | x
    · cases x
      rfl
    · rcases x with x | x
      · rfl
      · rcases x with x | x <;> rfl
end GreedyUniformity


