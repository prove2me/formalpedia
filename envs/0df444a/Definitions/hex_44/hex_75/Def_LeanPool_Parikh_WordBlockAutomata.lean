-- Prove2me | Definitions.hex_44.hex_75.Def_LeanPool_Parikh_WordBlockAutomata
-- name    : LeanPool_Parikh_WordBlockAutomata
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-22T09:47:26.338347+00:00
-- url     : https://prove2.me/theorems/44754f74-f368-4d01-acfd-a8c5ba9faa63
-- title:
--   Word Block Automata
-- statement:
--   Definitions and structural lemmas for Word Block Automata, from Umang Mathur; LeanPool contributors's pinned Parikh's theorem and a certified semilinear grammar compiler development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/Parikh/WordBlockAutomata.lean

module
public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Set.Finite.Basic
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open scoped Computability
namespace Parikh
variable {T : Type*}
end Parikh


