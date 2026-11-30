-- Prove2me | Definitions.hex_69.hex_7a.Def_LeanPool_MatchingLogic_EntryPoints
-- name    : LeanPool_MatchingLogic_EntryPoints
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-22T07:17:45.396337+00:00
-- url     : https://prove2.me/theorems/697ae4ea-2bf8-43d9-adac-fa8c808f6623
-- title:
--   Entry Points
-- statement:
--   Definitions and structural lemmas for Entry Points, from Aurélien Eveil; Anthropic; OpenAI; LeanPool contributors's pinned Global completeness of one-sorted definedness-free matching logic development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/MatchingLogic/EntryPoints.lean

module
public import Definitions.hex_17.hex_93.Def_LeanPool_MatchingLogic_ProofSystem
public import Definitions.hex_78.hex_27.Def_LeanPool_MatchingLogic_Completeness
public import Definitions.hex_b2.hex_3f.Def_LeanPool_MatchingLogic_Soundness
public import Mathlib.Tactic.Finiteness.Attr
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace MatchingLogic
variable {S : Signature} {Var : Type} [DecidableEq Var]
end MatchingLogic


