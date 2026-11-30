-- Prove2me | Definitions.hex_c3.hex_02.Def_BN_CP_Pair
-- name    : BN_CP_Pair
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:59:23.37854+00:00
-- url     : https://prove2.me/theorems/c302d9e9-b4b8-5636-bf95-19e82038aad2
-- title:
--   Pair
-- statement:
--   Definitions and structural lemmas for Pair, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
set_option autoImplicit true
open Matrix
namespace BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
def pairLeft (p : n → ℝ) (i j : n) : n → ℝ :=
  fun k => if k = i then p i + p j else if k = j then 0 else p k
def pairRight (p : n → ℝ) (i j : n) : n → ℝ :=
  fun k => if k = i then 0 else if k = j then p i + p j else p k
variable [LinearOrder n]
def offDiagLt : Finset (n × n) :=
  Finset.univ.offDiag.filter (fun p => p.1 < p.2)
def weightedLaplacian (ℓ : n → n → ℝ) : Matrix n n ℝ :=
  ∑ p ∈ offDiagLt, ℓ p.1 p.2 • vecMulVec (e p.1 - e p.2) (e p.1 - e p.2)
end BN


