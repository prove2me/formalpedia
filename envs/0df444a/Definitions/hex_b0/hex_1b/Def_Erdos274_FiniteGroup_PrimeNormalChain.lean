-- Prove2me | Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
-- name    : Erdos274_FiniteGroup_PrimeNormalChain
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:42:18.40482+00:00
-- url     : https://prove2.me/theorems/b01bb001-2d60-59be-bfbb-05bc09d435bb
-- title:
--   Prime Normal Chain
-- statement:
--   Definitions and structural lemmas for Prime Normal Chain, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimeNormalChain.lean

module
public import Mathlib.GroupTheory.IndexNormal
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Subgroup
universe u v
inductive PrimeNormalChain {G : Type u} [Group G] : Subgroup G → Prop
  | bot : PrimeNormalChain ⊥
  | step {H K : Subgroup G} (hKH : K ≤ H)
      (hnormal : (K.subgroupOf H).Normal) (hprime : (K.relIndex H).Prime)
      (tail : PrimeNormalChain K) : PrimeNormalChain H
namespace PrimeNormalChain
end PrimeNormalChain
end Subgroup


