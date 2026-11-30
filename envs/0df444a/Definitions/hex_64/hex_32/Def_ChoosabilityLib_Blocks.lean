-- Prove2me | Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
-- name    : ChoosabilityLib_Blocks
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T23:17:13.443036+00:00
-- url     : https://prove2.me/theorems/64323597-0d4b-4f1f-a09c-27b509e6fe89
-- title:
--   Blocks
-- statement:
--   Definitions and structural lemmas for Blocks, from Juan Pablo Traverso Gianini (jtraverso/brooks; see pinned Apache-2.0 LICENSE and source headers)'s pinned Erdos-Rubin-Taylor degree-choosability, block-cut trees, and Brooks' theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset SimpleGraph
namespace GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
def IsNonseparable (S : Set V) : Prop :=
  (G.induce S).Connected ∧ ∀ x ∈ S, 3 ≤ S.ncard → (G.induce (S \ {x})).Connected
def IsBlock (S : Set V) : Prop :=
  IsNonseparable G S ∧ ∀ T : Set V, S ⊆ T → IsNonseparable G T → T = S
def IsCutVertex (v : V) : Prop :=
  ∃ a b : ↥({v}ᶜ : Set V), G.Reachable a b ∧ ¬ (G.induce ({v}ᶜ : Set V)).Reachable a b
def blockCutGraph : SimpleGraph ({B : Set V // IsBlock G B} ⊕ {v : V // IsCutVertex G v}) :=
  SimpleGraph.fromRel fun x y =>
    match x, y with
    | Sum.inl B, Sum.inr v => v.1 ∈ B.1
    | _, _ => False
open ErdosRubinTaylor
section aux
variable {G}
end aux
section blockCut
end blockCut
end GraphBlocks


