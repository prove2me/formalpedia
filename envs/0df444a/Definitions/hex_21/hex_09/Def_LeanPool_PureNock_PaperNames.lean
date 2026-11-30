-- Prove2me | Definitions.hex_21.hex_09.Def_LeanPool_PureNock_PaperNames
-- name    : LeanPool_PureNock_PaperNames
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-22T12:29:56.611659+00:00
-- url     : https://prove2.me/theorems/21090517-3103-4438-8ddc-f122de6783a2
-- title:
--   Paper Names
-- statement:
--   Definitions and structural lemmas for Paper Names, from Pure Nock formalization contributors; LeanPool contributors's pinned Pure Nock semantics, trace certificates, and polynomial fingerprints development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PureNock/PaperNames.lean

module
public import Batteries.Tactic.Alias
public import Definitions.hex_ef.hex_f7.Def_LeanPool_PureNock_PureComplete
public import Definitions.hex_e2.hex_1a.Def_LeanPool_PureNock_PureCompleteHint
public import Definitions.hex_c0.hex_d4.Def_LeanPool_PureNock_NounValidation
public import Definitions.hex_fd.hex_ff.Def_LeanPool_PureNock_Dyck
public import Theorems.hex_a4.hex_81.Thm_Nock_BTree_dyck_iff_encode
public import Theorems.hex_e0.hex_10.Thm_Nock_Noun_Validation
public import Theorems.hex_67.hex_17.Thm_Nock_Noun_decomp
public import Theorems.hex_54.hex_2e.Thm_Nock_Noun_pbt_size
public import Theorems.hex_75.hex_40.Thm_Nock_Noun_pbt_size_of_size
public import Theorems.hex_07.hex_ef.Thm_Nock_Verb_deterministic_Trace
public import Theorems.hex_96.hex_19.Thm_Nock_Verb_deterministic_Trace_strict
public import Theorems.hex_dd.hex_6f.Thm_Nock_Verb_domain
public import Theorems.hex_d4.hex_0d.Thm_Nock_Verb_equiv_continuations
public import Theorems.hex_c0.hex_64.Thm_Nock_Verb_finite_of_valid_or_invalid
public import Theorems.hex_cd.hex_3d.Thm_P2M_Nock_Verb_equiv_continuations__1f39d28d1128

set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace NockPure
alias «Def:Proper_BT» := Nock.BTree
alias «Def:tree_nodes» := Nock.Noun.internal
alias «Lem:pbt_size» := Nock.Noun.pbt_size_of_size
alias «Lem:optimal_dyck» := Nock.BTree.dyck_iff_encode
alias «Def:noun» := Nock.Noun
alias «Def:verb» := Nock.Verb
alias «Algorithm:Opcode_Updates_verb» := Nock.Verb.redex
alias «Def:NockProgram» := Nock.Verb.IsNockProgram
alias «Def:eval_trace» := Nock.Verb.Consistent
alias «Def:Nock» := Nock.Verb.FiniteΛ
alias «Corr:valid_invalid_finite» := Nock.Verb.finite_of_valid_or_invalid
alias «Lem:domain» := Nock.Verb.domain
alias «lemma:equiv_continuations» := Nock.Verb.equiv_continuationsΛ
alias «Thm:deterministic_Trace» := Nock.Verb.deterministic_Trace_strict
alias «Lem:decomp» := Nock.Noun.decomp
alias «Algorithm:Valid_Noun» := Nock.checkValidNoun
alias «Thm:Noun_Validation» := Nock.Noun_Validation
alias «Algorithm:Noun_Operators» := Nock.Verb.reduce
alias «Algorithm:Unroll_Operator» := Nock.Verb.reduce
alias «Algorithm:Transition_Function» := Nock.Verb.NockCheck
end NockPure


