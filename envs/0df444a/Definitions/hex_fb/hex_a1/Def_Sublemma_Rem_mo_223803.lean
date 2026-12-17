-- Prove2me | Definitions.hex_fb.hex_a1.Def_Sublemma_Rem_mo_223803
-- name    : Sublemma_Rem_mo_223803
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:53.391638+00:00
-- url     : https://prove2.me/theorems/fba1d575-85de-5a6d-864d-b70d800210f5
-- title:
--   Helpers for mo:223803
-- statement:
--   Lean definitions for Mirimanoff's relation between `f_{p-1}` and `f_{p-2}` modulo `p`.
--
--   Source: https://mathoverflow.net/questions/223803
-- source:
--   https://mathoverflow.net/questions/223803

import Mathlib

set_option autoImplicit false

namespace Problem

open Polynomial

/-- The `i`-th Mirimanoff polynomial `f_i(Y) = ∑_{k=1}^{p-1} k^(i-1) Y^k` over `ZMod p`,
evaluated at the polynomial `Y`. -/
noncomputable def mir (p i : ℕ) (Y : (ZMod p)[X]) : (ZMod p)[X] :=
  ∑ k ∈ Finset.Icc 1 (p - 1), C ((k : ZMod p) ^ (i - 1)) * Y ^ k

/-- The congruence `f_{p-1}(X)^2 = -2 X^p f_{p-2}(X) - 2 (1 - X^p) f_{p-2}(1 - X)` mod `p`. -/
abbrev MirRel (p : ℕ) : Prop :=
  mir p (p - 1) X ^ 2 =
    -2 * X ^ p * mir p (p - 2) X - 2 * (1 - X ^ p) * mir p (p - 2) (1 - X)

end Problem


