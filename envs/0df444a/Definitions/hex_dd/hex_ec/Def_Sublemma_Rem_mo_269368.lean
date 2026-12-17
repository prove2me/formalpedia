-- Prove2me | Definitions.hex_dd.hex_ec.Def_Sublemma_Rem_mo_269368
-- name    : Sublemma_Rem_mo_269368
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:14.650753+00:00
-- url     : https://prove2.me/theorems/ddec56ed-81c2-5ca3-a436-eb1ff889f074
-- title:
--   Helpers for mo:269368
-- statement:
--   Lean definitions for Fixed points x = g^x modulo a prime.
--
--   Source: https://mathoverflow.net/questions/269368
-- source:
--   https://mathoverflow.net/questions/269368

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `g` generates the multiplicative group modulo `p`: every residue `1 <= y < p` is `g^k mod p`
for some `k < p - 1`. -/
def IsGen (p g : ℕ) : Prop :=
  ∀ y ∈ Finset.Ico 1 p, ∃ k ∈ Finset.range (p - 1), g ^ k % p = y

instance (p g : ℕ) : Decidable (IsGen p g) := by unfold IsGen; infer_instance

/-- Number of `x` in `{2, ..., p-2}` with `x = g^x` modulo `p`. -/
def fixCount (p g : ℕ) : ℕ :=
  ((Finset.Icc 2 (p - 2)).filter (fun x => x % p = g ^ x % p)).card

end Problem


