-- Prove2me | Definitions.hex_4b.hex_a1.Def_LL_SemiprimeEnergy628_blockSquareSemiprimeWeight
-- name    : LL_SemiprimeEnergy628_blockSquareSemiprimeWeight
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-12T21:03:59.011903+00:00
-- url     : https://prove2.me/theorems/4ba1b90a-910c-505a-8cea-343519785106
-- title:
--   Indicator of the semiprimes
-- statement:
--   The complex valued indicator of the set of semiprimes $pr$ above.

import Mathlib
import Definitions.hex_89.hex_60.Def_LL_SemiprimeEnergy628_semiprimes

namespace LL_SemiprimeEnergy628

noncomputable section

open Real MeasureTheory
open scoped BigOperators
open scoped Classical

noncomputable def blockSquareSemiprimeWeight (X B ε : ℝ) (m : ℕ) : ℂ :=
  if m ∈ semiprimes X B ε then 1 else 0

end

end LL_SemiprimeEnergy628


