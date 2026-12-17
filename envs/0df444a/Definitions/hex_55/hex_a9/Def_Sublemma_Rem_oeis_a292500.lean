-- Prove2me | Definitions.hex_55.hex_a9.Def_Sublemma_Rem_oeis_a292500
-- name    : Sublemma_Rem_oeis_a292500
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:21:50.851531+00:00
-- url     : https://prove2.me/theorems/55a965f9-522c-5f06-9483-3b63546cb3c0
-- title:
--   Helpers for oeis:a292500
-- statement:
--   Lean definitions for Coefficient growth of the exponential generating expression in A292500.
--
--   Source: https://oeis.org/A292500
-- source:
--   https://oeis.org/A292500

import Mathlib

set_option autoImplicit false

namespace Problem

open Filter Topology

def weight {n : ℕ} (c : Composition n) : ℕ :=
  (c.blocks.map (fun k => 2*k-1)).prod^c.length

noncomputable def logCoeff (n : ℕ) : ℝ :=
  ∑ c : Composition n, (weight c:ℝ)/(c.length:ℝ)

noncomputable def term (n : ℕ) : ℝ :=
  ∑ c : Composition n, (c.blocks.map logCoeff).prod/(c.length.factorial:ℝ)

end Problem


