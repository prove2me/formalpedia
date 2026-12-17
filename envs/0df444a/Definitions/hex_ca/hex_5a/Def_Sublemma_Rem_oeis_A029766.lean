-- Prove2me | Definitions.hex_ca.hex_5a.Def_Sublemma_Rem_oeis_A029766
-- name    : Sublemma_Rem_oeis_A029766
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:03.994257+00:00
-- url     : https://prove2.me/theorems/ca5ad1c1-b952-5628-9b1c-d7c132eebc57
-- title:
--   Helpers for oeis:A029766
-- statement:
--   Lean definitions for Sublemma.OEIS.oeis_a029766.
--
--   Source: https://oeis.org/A029766
-- source:
--   https://oeis.org/A029766

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Labelled rooted trees as simple graphs on a fixed vertex set. The
degree constraint is the one in the A029766 entry. -/
def UnaryBinary (n : ℕ) :=
  { t : SimpleGraph (Fin n) × Fin n //
    t.1.IsTree ∧ ∀ v : Fin n, Nat.card (t.1.neighborSet v) ≤ 3 }

/-- A033485; A040039 repeats each of its terms twice. -/
def binaryPartitions (n : ℕ) : ℕ :=
  if h : n ≤ 1 then 1
  else binaryPartitions (n-1) + binaryPartitions (n/2)
termination_by n
decreasing_by
  all_goals first | omega | exact Nat.div_lt_self (by omega) (by decide)

def a040039 (n : ℕ) : ℕ := binaryPartitions (n/2+1)

end Problem


