-- Prove2me | Definitions.hex_e1.hex_1a.Def_LL_SemiprimeEnergy628_relativeSquareEnergy
-- name    : LL_SemiprimeEnergy628_relativeSquareEnergy
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-12T21:04:29.98674+00:00
-- url     : https://prove2.me/theorems/e11a773f-0ce0-5823-af7c-ae4df25ebbde
-- title:
--   Mean square over windows $t<m^2\le t+\delta t$
-- statement:
--   For reals $Y,\delta$ and $c$ from naturals to complex numbers, the integral over $t\in[Y/4,Y]$ of the squared modulus of the sum of $c(m)$ over $\sqrt Y/2\le m<\sqrt Y$ with $t<m^2\le t+\delta t$.

import Mathlib
import Definitions.hex_ce.hex_5e.Def_LL_SemiprimeEnergy628_squareWindow

namespace LL_SemiprimeEnergy628

noncomputable section

open Real MeasureTheory
open scoped BigOperators
open scoped Classical

noncomputable def relativeSquareEnergy (Y δ : ℝ) (c : ℕ → ℂ) : ℝ :=
  ∫ t in Y / 4..Y, ‖∑ m ∈ (squareWindow Y).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), c m‖ ^ 2

end

end LL_SemiprimeEnergy628


