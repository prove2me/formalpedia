-- Prove2me | Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction
-- name    : EH_SiegelWalfiszReduction
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:27:32.575384+00:00
-- url     : https://prove2.me/theorems/d464d028-90fe-59de-97ff-ef05d64d98ef
-- title:
--   Siegel–Walfisz for character sums
-- statement:
--   Defines the statement (`SiegelWalfiszCharStatement`): for every $A > 0$ there is $C > 0$ such that for all $x > 2$, all $q \ge 1$ with $q \le (\log x)^A$ and every non-principal Dirichlet character $\chi$ modulo $q$,
--   $$\Big|\sum_{n \le x}\Lambda(n)\chi(n)\Big| \le \frac{Cx}{(\log x)^A}.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelWalfiszReduction.lean

import Mathlib
import Definitions.hex_d7.hex_b6.Def_EH_LargeModuli
import Definitions.hex_02.hex_0f.Def_EH_Conductor
import Definitions.hex_b5.hex_bc.Def_EH_SiegelWalfisz
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation

open Finset ArithmeticFunction

namespace ElliottHalberstam

/-- The Siegel–Walfisz theorem for character sums (a statement; proved in `SiegelWalfiszChar.lean` and `SiegelTheorem.lean`). -/
def SiegelWalfiszCharStatement : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ q : ℕ, 1 ≤ q →
    (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖psiChar x χ‖ ≤ C * x / Real.log x ^ A

end ElliottHalberstam


