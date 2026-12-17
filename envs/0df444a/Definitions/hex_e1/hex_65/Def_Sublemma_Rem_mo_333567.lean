-- Prove2me | Definitions.hex_e1.hex_65.Def_Sublemma_Rem_mo_333567
-- name    : Sublemma_Rem_mo_333567
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:05.593549+00:00
-- url     : https://prove2.me/theorems/e165a854-5904-5850-882a-304357573336
-- title:
--   Helpers for mo:333567
-- statement:
--   Lean definitions for A geometric median of three points in the sup norm.
--
--   Source: https://mathoverflow.net/questions/333567.
-- source:
--   https://mathoverflow.net/questions/333567.

import Mathlib

set_option autoImplicit false

namespace Problem

noncomputable def boxCenter {m d : ℕ} (v : Fin (m+1) → Fin d → ℝ)
    (r : Fin (m+1) → ℝ) (j : Fin d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => v i j - r i)

noncomputable def radius {d : ℕ} (a b c : Fin d → ℝ) : ℝ :=
  (dist a b + dist a c - dist b c) / 2

noncomputable def center3 {d : ℕ} (a b c : Fin d → ℝ) : Fin d → ℝ :=
  boxCenter ![a,b,c] ![radius a b c, radius b c a, radius c a b]

noncomputable def cost3 {d : ℕ} (a b c x : Fin d → ℝ) : ℝ :=
  dist x a + dist x b + dist x c

end Problem


