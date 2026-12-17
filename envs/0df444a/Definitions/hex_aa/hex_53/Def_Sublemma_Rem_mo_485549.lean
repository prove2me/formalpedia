-- Prove2me | Definitions.hex_aa.hex_53.Def_Sublemma_Rem_mo_485549
-- name    : Sublemma_Rem_mo_485549
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:54:57.911405+00:00
-- url     : https://prove2.me/theorems/aa536430-a153-5396-97aa-9cc04d7ebfdd
-- title:
--   Helpers for mo:485549
-- statement:
--   Lean definitions for The number 0.7 07 077 0777 ... is not normal in base 10^n.
--
--   Source: https://mathoverflow.net/questions/485549
-- source:
--   https://mathoverflow.net/questions/485549

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Decimal digit number `j` (from `0`) of `0.7 07 077 0777 ...`. -/
def dig (j : ℕ) : ℕ :=
  if ∃ k : Fin (j + 2), 2 ≤ (k : ℕ) ∧ j = (k : ℕ) * ((k : ℕ) - 1) / 2 then 0 else 7

/-- The number `0.7 07 077 0777 ...`. -/
noncomputable def x : ℝ := ∑' j : ℕ, (dig j : ℝ) / 10 ^ (j + 1)

/-- Base `b` digit number `i` (from `0`, after the point) of a nonnegative real `y`. -/
noncomputable def digit (b : ℕ) (y : ℝ) (i : ℕ) : ℕ := (⌊y * (b : ℝ) ^ (i + 1)⌋).toNat % b

/-- Normality in base `b`: every word of `k` digits occurs with frequency `b ^ (-k)`. -/
def IsNormalIn (b : ℕ) (y : ℝ) : Prop :=
  ∀ (k : ℕ) (w : Fin k → ℕ), (∀ t, w t < b) →
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter fun i => ∀ t : Fin k, digit b y (i + t) = w t).card
        : ℝ) / N)
      Filter.atTop (nhds (1 / (b : ℝ) ^ k))

end Problem


