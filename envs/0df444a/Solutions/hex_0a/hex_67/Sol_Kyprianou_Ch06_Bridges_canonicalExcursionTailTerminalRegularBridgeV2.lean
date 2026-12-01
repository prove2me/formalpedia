-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.canonicalExcursionTailTerminalRegularBridgeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T23:55:34.794429+00:00
-- url     : https://prove2.me/submissions/4735a637-ac73-452d-89fe-972f23cf147e

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_cf.hex_e7.Thm_Kyprianou_Ch06_Bridges_terminalExcursionTranslationAtSurvivingContactV2
import Mathlib.Data.NNReal.Defs
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (w : Omega) (T0 s : NNReal)
    (hm : Monotone (fun t : NNReal => L t w))
    (hT : L T0 w = s)
    (hB : ∀ t : NNReal, BddAbove ((fun r : NNReal => X r w) '' Set.Icc 0 t))
    (hXc : X T0 w = runningMaximum X T0 w)
    (hsurv : (s : WithTop NNReal) < totalLocalTimeV2 L w) :
    terminalExcursionV2 X L w =
      terminalExcursionV2 (fun r z => X (T0 + r) z - X T0 z)
        (fun r z => L (T0 + r) z - L T0 z) w := by
  exact Kyprianou.Ch06.Bridges.terminalExcursionTranslationAtSurvivingContactV2 X L w T0 s hm hT hB hXc hsurv
