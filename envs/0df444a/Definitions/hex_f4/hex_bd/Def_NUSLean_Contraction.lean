-- Prove2me | Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
-- name    : NUSLean_Contraction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T22:15:31.023156+00:00
-- url     : https://prove2.me/theorems/f4bd8d1e-b39e-431d-9f05-0cfb45005fd0
-- title:
--   Contraction
-- statement:
--   Definitions and structural lemmas for Contraction, from Xinjie He (xinjiegit/ben_27_formalization; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Near-quadratic lower bound for sets in F_p with no unique sum development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Contraction.lean

import Mathlib
set_option autoImplicit false
namespace NUS
open SimpleGraph
noncomputable def efst {α : Type*} (e : Sym2 α) : α := (Quot.out e).1
noncomputable def esnd {α : Type*} (e : Sym2 α) : α := (Quot.out e).2
def pgraph {α : Type*} (p : α → Option α) : SimpleGraph α :=
  SimpleGraph.fromRel fun x y => p x = some y
end NUS


