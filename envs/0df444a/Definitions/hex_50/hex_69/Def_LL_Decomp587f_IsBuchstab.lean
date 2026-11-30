-- Prove2me | Definitions.hex_50.hex_69.Def_LL_Decomp587f_IsBuchstab
-- name    : LL_Decomp587f_IsBuchstab
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-18T01:01:07.625645+00:00
-- url     : https://prove2.me/theorems/506983e5-c34b-4a5f-b10a-9ee076a552cf
-- title:
--   Buchstab's function
-- statement:
--   For $\omega:\mathbb R\to\mathbb R$, the proposition that $\omega$ is continuous on $[1,\infty)$, that $\omega(u)=1/u$ for all $1\le u\le2$, and that for every $u>2$ the function $v\mapsto v\,\omega(v)$ has derivative $\omega(u-1)$ at $u$.

import Mathlib

open Real Set MeasureTheory
open scoped Classical

namespace LL_Decomp587f

def IsBuchstab (ω : ℝ → ℝ) : Prop :=
  ContinuousOn ω (Ici 1) ∧ (∀ u : ℝ, 1 ≤ u → u ≤ 2 → ω u = 1 / u) ∧
    (∀ u : ℝ, 2 < u → HasDerivAt (fun v => v * ω v) (ω (u - 1)) u)

end LL_Decomp587f


