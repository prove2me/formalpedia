-- Prove2me | Definitions.hex_f7.hex_92.Def_NUSLean_Defs
-- name    : NUSLean_Defs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T22:09:59.93554+00:00
-- url     : https://prove2.me/theorems/f79250e5-a59a-5323-a203-4fc3cd776e8a
-- title:
--   Defs
-- statement:
--   Definitions and structural lemmas for Defs, from Xinjie He (xinjiegit/ben_27_formalization; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Near-quadratic lower bound for sets in F_p with no unique sum development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Defs.lean

import Mathlib
set_option autoImplicit false
namespace NUS
open Finset
variable {G : Type*} [AddCommGroup G]
def IsPairFrom (A : Finset G) (t : Multiset G) : Prop :=
  Multiset.card t = 2 ∧ ∀ x ∈ t, x ∈ A
def HasNoUniqueSum (A : Finset G) : Prop :=
  ∀ t : Multiset G, IsPairFrom A t →
    ∃ t' : Multiset G, IsPairFrom A t' ∧ t' ≠ t ∧ t'.sum = t.sum
noncomputable def m (p : ℕ) : ℕ :=
  sInf {k | ∃ A : Finset (ZMod p), A.card = k ∧ 2 ≤ k ∧ HasNoUniqueSum A}
end NUS


