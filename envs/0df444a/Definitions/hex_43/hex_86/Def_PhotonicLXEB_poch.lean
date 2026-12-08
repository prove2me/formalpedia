-- Prove2me | Definitions.hex_43.hex_86.Def_PhotonicLXEB_poch
-- name    : PhotonicLXEB_poch
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:06.035489+00:00
-- url     : https://prove2.me/theorems/4386b6c6-de01-5ed8-935d-e6c2c2fdd519
-- title:
--   Rising Pochhammer symbol $(a)_b$
-- statement:
--   $(a)_0=1$ and $(a)_b=a(a+1)\cdots(a+b-1)$ for $b\ge1$, $b\in\mathbb N_0$ (Eq. (16)), for real $a$ (the paper uses $(m\pm1)/2$, $m/2$, $d/2$, $d/2+N$, $m+n$).
--
--   **Formalization Note** `poch a b` is Mathlib's `ascPochhammer ℝ b` evaluated at `a`.
-- source:
--   arXiv:2604.15258v2, Eq. (16), p. 6

import Mathlib

namespace PhotonicLXEB

/-!
# The rising Pochhammer symbol (Eq. (16))

Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2, Eq. (16), p. 6:
`(a)_b = 1` for `b = 0` and `(a)_b = a(a + 1)⋯(a + b − 1)` for `b ≥ 1`, `b ∈ ℕ₀`.
The base `a` is real (the paper uses `(m ± 1)/2`, `m/2`, `d/2`, `d/2 + N`, `m + n`); `poch a b` is
Mathlib's rising factorial polynomial `ascPochhammer ℝ b` evaluated at `a`.
-/

/-- The rising Pochhammer symbol `(a)_b = a(a + 1)⋯(a + b − 1)`, `(a)_0 = 1` (Eq. (16)). -/
noncomputable def poch (a : ℝ) (b : ℕ) : ℝ := (ascPochhammer ℝ b).eval a

end PhotonicLXEB


