-- Prove2me | Definitions.hex_7f.hex_0e.Def_LL_DecompJ205_Rg
-- name    : LL_DecompJ205_Rg
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T22:40:54.811146+00:00
-- url     : https://prove2.me/theorems/7f0eb36c-e131-500c-bcdf-877b9b8ad9af
-- title:
--   The weighted Goldbach count $R(m)$
-- statement:
--   For a natural number $m$, $R(m)=\sum\log p\,\log(m-p)$ over $0\le p<m$ with $p$ and $m-p$ both prime.

import Mathlib

namespace LL_DecompJ205

noncomputable section

open Real Chebyshev Finset Filter Topology

noncomputable def Rg (m : ℕ) : ℝ :=
  ∑ p ∈ range m, if p.Prime ∧ (m - p).Prime then Real.log p * Real.log ((m - p : ℕ) : ℝ) else 0

end

end LL_DecompJ205


