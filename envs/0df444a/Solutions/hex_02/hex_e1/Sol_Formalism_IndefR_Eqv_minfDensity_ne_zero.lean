-- Prove2me | solution 1 for Formalism.IndefR.Eqv.minfDensity_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:48:12.314145+00:00
-- url     : https://prove2.me/submissions/a8099d7e-08c1-459d-87ee-2019f2757a21

import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_53.hex_31.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_MinfUnique
import Definitions.hex_fe.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MinfLev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions MeasureTheory
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
namespace Formalism.IndefR.Eqv
theorem _root_.solution (N : ℕ) : Formalism.L2.Theta.minfDensity N ≠ 0 := by
  unfold Formalism.L2.Theta.minfDensity
  exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
end Formalism.IndefR.Eqv
