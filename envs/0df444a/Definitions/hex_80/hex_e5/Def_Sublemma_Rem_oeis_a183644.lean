-- Prove2me | Definitions.hex_80.hex_e5.Def_Sublemma_Rem_oeis_a183644
-- name    : Sublemma_Rem_oeis_a183644
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:41.521483+00:00
-- url     : https://prove2.me/theorems/80e53ced-70b9-5f08-a792-86c87bc4518e
-- title:
--   Helpers for oeis:a183644
-- statement:
--   Lean definitions for A183644: Number of (n+1) X 2 0..4 arrays with every 2 X 2 subblock summing to 8.
--
--   Source: https://oeis.org/A183644
-- source:
--   https://oeis.org/A183644

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The subblock formed by rows u, v sums to 8. -/
def BlockOK (u v : Fin 2 → Fin 5) : Prop := (u 0 : ℕ) + u 1 + v 0 + v 1 = 8

/-- a(n): the number of such (n+1) X 2 arrays. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {x : Fin (n + 1) → Fin 2 → Fin 5 // ∀ i : Fin n, BlockOK (x i.castSucc) (x i.succ)}

/-- The g.f. of the entry. -/
noncomputable def G : PowerSeries ℚ :=
  (PowerSeries.X * (85 - 950 * PowerSeries.X + 3683 * PowerSeries.X ^ 2 - 5770 * PowerSeries.X ^ 3 +
      3000 * PowerSeries.X ^ 4)) *
    ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * (1 - 3 * PowerSeries.X) * (1 - 4 * PowerSeries.X) *
      (1 - 5 * PowerSeries.X))⁻¹

end Problem


