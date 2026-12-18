-- Prove2me | Definitions.hex_5d.hex_35.Def_DoubleDiagonal_GlobalTreatmentEffect
-- name    : DoubleDiagonal_GlobalTreatmentEffect
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:20:01.870885+00:00
-- url     : https://prove2.me/theorems/5d3537c0-d800-5dcd-8611-adbcd4d8ddc0
-- title:
--   Global treatment effect (Definition 1)
-- statement:
--   Definition 1: for control propensities $P$, treatment propensities $\tilde P$ and states $s^*_{control}$, $s^*_{treatment}$, the global treatment effect is $GTE=Q_{treatment}-Q_{control}$, the booking rate (5) of the market with $\tilde P$ at $s^*_{treatment}$ minus that of the market with $P$ at $s^*_{control}$. The states are arguments; results using it assume they are the respective steady states.
-- source:
--   arXiv:2610.41294v1, Definition 1, p. 5 (PDF 5)

import Mathlib
import Definitions.hex_1e.hex_b7.Def_DoubleDiagonal_Market

/-!
# Global treatment effect (Chawla–Syrgkanis, Definition 1)

arXiv:2610.41294v1, Definition 1, p. 5.
-/

namespace DoubleDiagonal

namespace MeanFieldMarket

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Definition 1 (p. 5): given the steady state `sControl` of the market under the control
propensities `P` and the steady state `sTreatment` of the market under the treatment
propensities `P̃`, the global treatment effect is `GTE = Q_treatment − Q_control`, the
difference of the booking rates (5) at the respective steady states.  The steady states are
arguments; the results that use this quantity assume they are steady states. -/
noncomputable def globalTreatmentEffect (M : MeanFieldMarket ι κ) (Ptilde : ι → κ → ℝ)
    (sControl sTreatment : κ → ℝ) : ℝ :=
  (M.withPropensity Ptilde).bookingRate sTreatment - M.bookingRate sControl

end MeanFieldMarket

end DoubleDiagonal


