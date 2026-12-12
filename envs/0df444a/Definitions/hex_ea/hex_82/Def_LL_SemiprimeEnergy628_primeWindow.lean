-- Prove2me | Definitions.hex_ea.hex_82.Def_LL_SemiprimeEnergy628_primeWindow
-- name    : LL_SemiprimeEnergy628_primeWindow
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-12T21:02:27.070858+00:00
-- url     : https://prove2.me/theorems/ea828de4-29f5-5312-aac6-a3562c647e98
-- title:
--   Primes $p$ with $z_0\le p<Y^{1/4}$
-- statement:
--   The finite set of primes $p\le\lfloor Y^{1/4}\rfloor$ with $z_0\le p<Y^{1/4}$.

import Mathlib
import Definitions.hex_79.hex_3c.Def_LL_SemiprimeEnergy628_Y
import Definitions.hex_d0.hex_93.Def_LL_SemiprimeEnergy628_z0

namespace LL_SemiprimeEnergy628

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def primeWindow (X B ε : ℝ) : Finset ℕ :=
  (Finset.range (⌊Y X ε ^ (1 / 4 : ℝ)⌋₊ + 1)).filter
    (fun p => p.Prime ∧ z0 X B ε ≤ (p : ℝ) ∧ (p : ℝ) < Y X ε ^ (1 / 4 : ℝ))

end

end LL_SemiprimeEnergy628


