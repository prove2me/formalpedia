-- Prove2me | Definitions.hex_25.hex_54.Def_P10AnfMinWeight
-- name    : P10AnfMinWeight
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T10:23:26.819563+00:00
-- url     : https://prove2.me/theorems/2554f179-0a7b-56c6-83bc-f9d6d2c73ba9
-- title:
--   Boolean ANF minimum-weight witness — model
-- statement:
--   A Boolean multilinear polynomial over F₂ is represented by the finite family of monomials with nonzero coefficients. Evaluation, the support and weight of an input, and the indicator of a monomial are defined explicitly. The underlying FBDD and Boolean-polynomial types are reused from the public P10SparseResult definition.
-- source:
--   P10 research on minimum-weight disagreement witnesses for read-once branching programs; Boolean-ANF structural lemma.

import Definitions.hex_84.hex_e4.Def_P10SparseResult

@[expose] public section

namespace P10AnfMinWeight
open Finset

def monomialEval {n : ℕ} (x : SparseBDD.X n) (T : SparseBDD.Term n) : SparseBDD.F :=
  ∏ i ∈ T, if x i then 1 else 0

def anfEval {n : ℕ} (A : SparseBDD.Support n) (x : SparseBDD.X n) : SparseBDD.F :=
  ∑ T ∈ A, monomialEval x T

def ones {n : ℕ} (x : SparseBDD.X n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = true)

def weight {n : ℕ} (x : SparseBDD.X n) : ℕ := (ones x).card

def indicator {n : ℕ} (S : SparseBDD.Term n) : SparseBDD.X n :=
  fun i => decide (i ∈ S)

end P10AnfMinWeight


