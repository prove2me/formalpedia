-- Prove2me | Definitions.hex_4b.hex_fd.Def_Sublemma_Rem_oeis_a183634
-- name    : Sublemma_Rem_oeis_a183634
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:40.607606+00:00
-- url     : https://prove2.me/theorems/4bfdc083-6f1d-5bdc-aef7-29f3cf430d90
-- title:
--   Helpers for oeis:a183634
-- statement:
--   Lean definitions for A183634: Number of (n+1) X 2 0..3 arrays with every 2 x 2 subblock summing to 6.
--
--   Source: https://oeis.org/A183634
-- source:
--   https://oeis.org/A183634

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The subblock formed by rows u, v sums to 6. -/
def BlockOK (u v : Fin 2 → Fin 4) : Prop := (u 0 : ℕ) + u 1 + v 0 + v 1 = 6

/-- a(n): the number of such (n+1) X 2 arrays. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {x : Fin (n + 1) → Fin 2 → Fin 4 // ∀ i : Fin n, BlockOK (x i.castSucc) (x i.succ)}

/-- The g.f. 4*x*(11 - 76*x + 158*x^2 - 96*x^3) / ((1 - x)*(1 - 2*x)*(1 - 3*x)*(1 - 4*x)). -/
noncomputable def G : PowerSeries ℚ :=
  (4 * PowerSeries.X * (11 - 76 * PowerSeries.X + 158 * PowerSeries.X ^ 2 - 96 * PowerSeries.X ^ 3)) *
    ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * (1 - 3 * PowerSeries.X) * (1 - 4 * PowerSeries.X))⁻¹

end Problem


