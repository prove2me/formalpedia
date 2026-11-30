-- Prove2me | Definitions.hex_e0.hex_b4.Def_LL_Decomp587h_IsBuchstab
-- name    : LL_Decomp587h_IsBuchstab
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-18T01:07:53.192876+00:00
-- url     : https://prove2.me/theorems/e0b4b64f-8765-42d5-9cbe-ef7607d58d49
-- title:
--   Buchstab's function
-- statement:
--   For $\omega:\mathbb R\to\mathbb R$, the proposition that $\omega$ is continuous on $[1,\infty)$, that $\omega(u)=1/u$ for all $1\le u\le2$, and that for every $u>2$ the function $v\mapsto v\,\omega(v)$ has derivative $\omega(u-1)$ at $u$.

import Mathlib

open Real Set MeasureTheory
open scoped Classical

namespace LL_Decomp587h

def IsBuchstab (ω : ℝ → ℝ) : Prop :=
  ContinuousOn ω (Ici 1) ∧ (∀ u : ℝ, 1 ≤ u → u ≤ 2 → ω u = 1 / u) ∧
    (∀ u : ℝ, 2 < u → HasDerivAt (fun v => v * ω v) (ω (u - 1)) u)

end LL_Decomp587h


