-- Prove2me | Definitions.hex_d7.hex_52.Def_SYK_Model_Definitions
-- name    : SYK_Model_Definitions
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:56:18.297685+00:00
-- url     : https://prove2.me/theorems/d7522794-104e-5861-b0c3-676df0dfbcb9
-- title:
--   Definitions
-- statement:
--   Definitions and structural lemmas for Definitions, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Definitions.lean

module
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
namespace SYK
structure Params where
  /-- The number of Majorana operators. -/
  N : ℕ
  /-- The interaction order. -/
  q : ℕ
  /-- The interaction order is even. -/
  q_even : Even q
  /-- The interaction order is positive. -/
  q_pos : 0 < q
  /-- An interaction involves at most all `N` operators. -/
  q_le_N : q ≤ N
abbrev InteractionIndex (N q : ℕ) := {s : Finset (Fin N) // s.card = q}
@[expose] def orderedIndices {N q : ℕ} (s : InteractionIndex N q) : List (Fin N) :=
  s.1.sort (· ≤ ·)
end SYK


