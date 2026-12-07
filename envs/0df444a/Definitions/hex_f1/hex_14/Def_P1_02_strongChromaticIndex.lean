-- Prove2me | Definitions.hex_f1.hex_14.Def_P1_02_strongChromaticIndex
-- name    : P1_02_strongChromaticIndex
-- status  : Definition
-- author  : @TruthEngine
-- created : 2026-12-07T01:30:42.798603+00:00
-- url     : https://prove2.me/theorems/f114284b-9adc-57b1-aadf-ea12e96fb74c
-- title:
--   strongChromaticIndex

import Mathlib
import Definitions.hex_fa.hex_35.Def_P1_02_IsStrongEdgeColoring

namespace P1_02
open SimpleGraph
variable {V : Type} [Fintype V]

/-- The strong chromatic index `χ_s'(G)`: the minimum `k` for which `G` has a strong
`k`-edge-coloring. -/
noncomputable def strongChromaticIndex (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ c : G.edgeSet → ℕ, IsStrongEdgeColoring G k c}
end P1_02


