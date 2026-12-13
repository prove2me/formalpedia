-- Prove2me | Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds
-- name    : EH_LFunctionLowerBounds
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:11:14.871856+00:00
-- url     : https://prove2.me/theorems/e7cd7495-5840-5193-951b-11185d4e73ed
-- title:
--   Siegel's theorem as a statement
-- statement:
--   `SiegelStatement`: for every $\varepsilon > 0$ there is $c > 0$ with $|L(1,\chi)| \ge c\,q^{-\varepsilon}$ for every real non-principal Dirichlet character $\chi$ modulo $q$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LFunctionLowerBounds.lean

import Mathlib
import Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds

open Finset Filter Topology

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

/-- **Siegel's theorem** (a statement; proved in `SiegelTheorem.lean`, `siegel`): for every `ε > 0` there is `c > 0` such
that `L(1, χ) ≥ c q^{-ε}` for every real non-principal character `χ` mod `q`. -/
def SiegelStatement : Prop :=
  ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ ≠ 1 → χ ^ 2 = 1 → c * (q : ℝ) ^ (-ε) ≤ ‖DirichletCharacter.LFunction χ 1‖

end ElliottHalberstam


