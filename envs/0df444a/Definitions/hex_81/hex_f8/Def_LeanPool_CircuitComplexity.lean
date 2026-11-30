-- Prove2me | Definitions.hex_81.hex_f8.Def_LeanPool_CircuitComplexity
-- name    : LeanPool_CircuitComplexity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-22T10:15:32.337743+00:00
-- url     : https://prove2.me/theorems/81f8b987-1a5c-47fa-b42e-6ea02454ab67
-- title:
--   Circuit Complexity
-- statement:
--   Definitions and structural lemmas for Circuit Complexity, from Samuel Schlesinger; LeanPool contributors's pinned Circuit Complexity in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/CircuitComplexity.lean

module
public import Definitions.hex_71.hex_9b.Def_LeanPool_CircuitComplexity_Basic
public import Definitions.hex_4f.hex_05.Def_LeanPool_CircuitComplexity_NF
public import Definitions.hex_d4.hex_74.Def_LeanPool_CircuitComplexity_AON
public import Definitions.hex_f8.hex_da.Def_LeanPool_CircuitComplexity_XOR
public import Definitions.hex_8b.hex_f6.Def_LeanPool_CircuitComplexity_EssentialInput
public import Definitions.hex_f0.hex_46.Def_LeanPool_CircuitComplexity_Shannon
public import Definitions.hex_27.hex_21.Def_LeanPool_CircuitComplexity_LowerBound
public import Definitions.hex_5b.hex_d9.Def_LeanPool_CircuitComplexity_Schnorr
public import Definitions.hex_dc.hex_74.Def_LeanPool_CircuitComplexity_AC0
public import Definitions.hex_ac.hex_0e.Def_LeanPool_CircuitComplexity_Nondeterminism
public import Definitions.hex_db.hex_c7.Def_LeanPool_CircuitComplexity_Valiant
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity.Finset
set_option autoImplicit true
@[expose] public section
@[expose] public section


