-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.lambda_numeric_setting_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:07:16.600732+00:00
-- url     : https://prove2.me/submissions/2f9abb66-f2c7-414e-b4e5-1561489355cc

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix Formalism.QuantumDeterminants Formalism.QuantumDeterminants.GBasic
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (k r : ℕ) (C : ℝ) (i : Fin (2 * r + k + 1)) :
    Formalism.MainNotions.CayleySignature.lam48 k r (integerHighParameter k) (evenlySpacedLowParameter k r C) i =
      if i.val < k - 1 then (k : ℝ) - (i.val : ℝ) else -(((i.val - (k - 1) : ℕ) : ℝ) * (gapScaleForNumericSetting k r C : ℝ)) := by
  unfold Formalism.MainNotions.CayleySignature.lam48 integerHighParameter evenlySpacedLowParameter
  split_ifs <;> rfl
end Formalism.MainNotions.S.Inh
