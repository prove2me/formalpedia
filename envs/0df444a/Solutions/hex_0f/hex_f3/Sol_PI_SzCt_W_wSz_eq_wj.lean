-- Prove2me | solution 1 for PI.SzCt.W.wSz_eq_wj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:44:09.159643+00:00
-- url     : https://prove2.me/submissions/7026e5f8-5d44-44a8-921d-8d6506ea2c97

import Definitions.hex_01.hex_89.Def_Formalism_PeriodIntegrals_SzCt
import Definitions.hex_cc.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_BlockRowLe
import Theorems.hex_8b.hex_9e.Thm_PI_SzCt_W_wSz_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.G
open scoped BigOperators
open PI PI.SzCt PI.SzCt.W
namespace PI.SzCt.W
theorem _root_.solution (D : D7) (j : ℕ) (τ : D.what₂.Tau) (hj : 1 ≤ j) (hm : j ≤ D.R.m) :
    DV.wSz D j τ = wj D j τ := by
  rw [wSz_eq D j τ hj hm]
  unfold wj
  rw [dif_pos (by omega)]
end PI.SzCt.W
