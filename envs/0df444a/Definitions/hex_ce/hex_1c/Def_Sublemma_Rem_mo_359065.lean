-- Prove2me | Definitions.hex_ce.hex_1c.Def_Sublemma_Rem_mo_359065
-- name    : Sublemma_Rem_mo_359065
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:09.596232+00:00
-- url     : https://prove2.me/theorems/ce1ce04a-354b-56c3-b269-1c318e001c0a
-- title:
--   Helpers for mo:359065
-- statement:
--   Lean definitions for Sublemma.MO.mo_359065.
--
--   Source: https://mathoverflow.net/questions/359065
-- source:
--   https://mathoverflow.net/questions/359065

import Mathlib

set_option autoImplicit false

namespace Problem

open Filter
open scoped Topology BigOperators

noncomputable def weight (n t k : ℕ) (q ε : ℝ) : ℝ :=
  if k ≤ t then (n.choose k : ℝ) * (t.descFactorial k : ℝ) *
    ((1-q)/q)^k * ((n : ℝ)*(q+ε))^(t-k) else 0

noncomputable def mean (n t : ℕ) (q ε : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (n+1), (k : ℝ) * weight n t k q ε) /
  (∑ k ∈ Finset.range (n+1), weight n t k q ε)

end Problem


