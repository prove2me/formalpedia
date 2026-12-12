-- Prove2me | Definitions.hex_89.hex_60.Def_LL_SemiprimeEnergy628_semiprimes
-- name    : LL_SemiprimeEnergy628_semiprimes
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-12T21:02:53.431575+00:00
-- url     : https://prove2.me/theorems/8960d0a7-0baf-5947-afe0-a70f9469d9e8
-- title:
--   Semiprimes $pr$ in $[\sqrt Y/2,\sqrt Y)$
-- statement:
--   The finite set of naturals $m\le\lfloor\sqrt Y\rfloor$ with $\sqrt Y/2\le m<\sqrt Y$ and $m=pr$ for a prime $p$ in the prime window and a prime $r\ge p$.

import Mathlib
import Definitions.hex_79.hex_3c.Def_LL_SemiprimeEnergy628_Y
import Definitions.hex_ea.hex_82.Def_LL_SemiprimeEnergy628_primeWindow

namespace LL_SemiprimeEnergy628

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def semiprimes (X B ε : ℝ) : Finset ℕ :=
  (Finset.range (⌊Real.sqrt (Y X ε)⌋₊ + 1)).filter
    (fun q => Real.sqrt (Y X ε) / 2 ≤ (q : ℝ) ∧ (q : ℝ) < Real.sqrt (Y X ε) ∧
      ∃ p ∈ primeWindow X B ε, ∃ r : ℕ, r.Prime ∧ p ≤ r ∧ q = p * r)

end

end LL_SemiprimeEnergy628


