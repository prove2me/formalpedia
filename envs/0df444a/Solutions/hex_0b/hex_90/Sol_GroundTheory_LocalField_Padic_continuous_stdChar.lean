-- Prove2me | solution 1 for GroundTheory.LocalField.Padic.continuous_stdChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:51:29.508057+00:00
-- url     : https://prove2.me/submissions/56c6a7ba-90f9-42b6-a9e6-6ad9fd1a4b1a

import Mathlib
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Definitions.hex_fa.hex_7f.Def_GroundTheory_LocalFields_LocalFourierPadic
import Theorems.hex_87.hex_69.Thm_GroundTheory_LocalField_Padic_isTrivialOn_stdChar_zero
import Theorems.hex_f7.hex_97.Thm_GroundTheory_LocalField_continuous_of_isTrivialOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory
open scoped NNReal ENNReal
open GroundTheory.LocalField.Padic
variable (p : ℕ) [hp : Fact p.Prime]
namespace GroundTheory.LocalField.Padic
theorem _root_.solution : Continuous (stdChar p) :=
  continuous_of_isTrivialOn (isTrivialOn_stdChar_zero p)
end GroundTheory.LocalField.Padic
