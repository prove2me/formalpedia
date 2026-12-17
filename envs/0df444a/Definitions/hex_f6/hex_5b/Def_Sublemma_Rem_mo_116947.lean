-- Prove2me | Definitions.hex_f6.hex_5b.Def_Sublemma_Rem_mo_116947
-- name    : Sublemma_Rem_mo_116947
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:33.559485+00:00
-- url     : https://prove2.me/theorems/f65b6f80-6c20-5492-902a-48936e4bde5a
-- title:
--   Helpers for mo:116947
-- statement:
--   Lean definitions for The center-of-mass operation on finite divisors of the real line.
--
--   Source: https://mathoverflow.net/questions/116947
-- source:
--   https://mathoverflow.net/questions/116947

import Mathlib

set_option autoImplicit false

namespace Problem

def massOf (D : ℝ →₀ ℕ) : ℕ := D.sum fun _ k => k

noncomputable def momentOf (D : ℝ →₀ ℕ) : ℝ := D.sum fun x k => (k : ℝ)*x

noncomputable def center (D : ℝ →₀ ℕ) : ℝ := (massOf D : ℝ)⁻¹ * momentOf D

noncomputable def compress (D : ℝ →₀ ℕ) : ℝ →₀ ℕ := Finsupp.single (center D) (massOf D)

end Problem


