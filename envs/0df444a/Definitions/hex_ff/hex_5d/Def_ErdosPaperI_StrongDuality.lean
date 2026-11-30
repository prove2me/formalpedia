-- Prove2me | Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
-- name    : ErdosPaperI_StrongDuality
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:29:08.99722+00:00
-- url     : https://prove2.me/theorems/ff5d0370-fcf5-43f9-957e-d85439132c12
-- title:
--   Strong Duality
-- statement:
--   Definitions and structural lemmas for Strong Duality, from Juan Pablo Traverso Gianini (jtraverso/erdos81-fractional-split-profiles; see pinned Apache-2.0 LICENSE and source headers)'s pinned Fractional triangle packings in split graphs (Erdos Problem 81, Paper I) and finite LP duality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/StrongDuality.lean

module
public import Definitions.hex_26.hex_4c.Def_ErdosPaperI_RationalLP
public import Definitions.hex_90.hex_36.Def_ErdosPaperI_RationalFarkas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Algebra.BigOperators.Field
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators
namespace FiniteLP.Rat
universe u v
variable {Item : Type u} {Resource : Type v}
abbrev DualityVar (Item : Type u) (Resource : Type v) := Item ⊕ Resource
abbrev DualityCons (Item : Type u) (Resource : Type v) :=
  Item ⊕ Resource ⊕ Resource ⊕ Item ⊕ PUnit.{max u v + 1}
def dualityMatrix [DecidableEq Item] [DecidableEq Resource]
    (incidence : Item → Resource → ℚ) (gain : Item → ℚ) :
    DualityCons Item Resource → DualityVar Item Resource → ℚ :=
  Sum.elim
    (fun i0 => Sum.elim (fun i => if i0 = i then (-1 : ℚ) else 0) (fun _ => 0))
    (Sum.elim
      (fun e0 => Sum.elim (fun i => incidence i e0) (fun _ => 0))
      (Sum.elim
        (fun e0 => Sum.elim (fun _ => 0) (fun e => if e0 = e then (-1 : ℚ) else 0))
        (Sum.elim
          (fun i0 => Sum.elim (fun _ => 0) (fun e => -incidence i0 e))
          (fun _ => Sum.elim (fun i => -gain i) (fun _ => 1)))))
def dualityRhs (gain : Item → ℚ) : DualityCons Item Resource → ℚ :=
  Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 1)
      (Sum.elim (fun _ => 0)
        (Sum.elim (fun i0 => -gain i0) (fun _ => 0))))
section Duality
variable [Fintype Item] [Fintype Resource] [DecidableEq Item] [DecidableEq Resource]
end Duality
end FiniteLP.Rat


