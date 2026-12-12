-- Prove2me | Definitions.hex_ce.hex_5e.Def_LL_SemiprimeEnergy628_squareWindow
-- name    : LL_SemiprimeEnergy628_squareWindow
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-12T21:03:24.99379+00:00
-- url     : https://prove2.me/theorems/ce5e25d9-f3d7-5b14-a329-eea9104a6b7a
-- title:
--   Integers $m$ with $\sqrt Y/2\le m<\sqrt Y$
-- statement:
--   The finite set of natural numbers $m$ with $\sqrt Y/2\le m<\sqrt Y$.

import Mathlib

namespace LL_SemiprimeEnergy628

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def squareWindow (Y : ℝ) : Finset ℕ :=
  (Finset.range (⌊Real.sqrt Y⌋₊ + 1)).filter
    (fun m : ℕ => Real.sqrt Y / 2 ≤ (m : ℝ) ∧ (m : ℝ) < Real.sqrt Y)

end

end LL_SemiprimeEnergy628


