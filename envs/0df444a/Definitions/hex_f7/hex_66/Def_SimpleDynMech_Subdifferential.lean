-- Prove2me | Definitions.hex_f7.hex_66.Def_SimpleDynMech_Subdifferential
-- name    : SimpleDynMech_Subdifferential
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:43:56.23431+00:00
-- url     : https://prove2.me/theorems/f766aae7-21a9-5b83-ba3b-d3873d06ad53
-- title:
--   Subdifferential of a function on [0,1]
-- statement:
--   For $g:[0,1]\to\mathbb R$ and $v\in[0,1]$, $\partial g(v)=\{s:\ g(v)+s(w-v)\le g(w)\ \text{for all } w\in[0,1]\}$, the subdifferential relative to the interval $[0,1]$.
-- source:
--   Correa, Cristi and Vargas Koch, The Simplicity of Optimal Dynamic Mechanisms, arXiv:2410.11738v1, Lemma 1, p. 12

import Mathlib

namespace SimpleDynMech

/-!
# Subdifferential of a function on `[0,1]`

Correa, Cristi and Vargas Koch, *The Simplicity of Optimal Dynamic Mechanisms*,
arXiv:2410.11738v1, Lemma 1 (p. 12), where `∂U_t(v)` is the subdifferential of the convex utility
`U_t` on `[0,1]`.

**Formalization Note.** `subdiffIcc g v = {s | ∀ w ∈ [0,1], g(v) + s (w − v) ≤ g(w)}`: the
subdifferential of `g` relative to the interval `[0,1]` (the domain of `U_t`). At an interior
point of differentiability of a convex `g` it is `{g'(v)}`; at the endpoints it is a half-line. -/

open Set

/-- The subdifferential at `v` of a function `g` regarded on the interval `[0,1]`. -/
def subdiffIcc (g : ℝ → ℝ) (v : ℝ) : Set ℝ :=
  {s | ∀ w ∈ Icc (0 : ℝ) 1, g v + s * (w - v) ≤ g w}

end SimpleDynMech


