-- Prove2me | solution 1 for PI.BeConjNormW.beConjNorm_of_intInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:16:02.470212+00:00
-- url     : https://prove2.me/submissions/fbbf9757-e8f6-493f-ac67-acdee8f48e36

import Mathlib
import Definitions.hex_18.hex_a1.Def_Formalism_PeriodIntegrals_BeConjNorm
import Definitions.hex_39.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugateNormBound_Development
import Definitions.hex_73.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugateNormBound_BeConjNormOfIntInv
import Theorems.hex_00.hex_95.Thm_PI_BeConjNormW_linear_coeff_padic
import Theorems.hex_0e.hex_1f.Thm_PI_BeConjNormW_core_of
import Theorems.hex_9b.hex_9b.Thm_PI_BeConjNormW_beConjNorm_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.BeConjNormW
open PI.PhNormUnits PI.PhNormUnits.UnitaryGroupMassFormula
variable {p : ℕ} [Fact p.Prime]
namespace PI.BeConjNormW
theorem _root_.solution (hI : IntInv) : PI.BeConjNorm.BeConjNorm :=
  beConjNorm_of (core_of hI linear_coeff_padic)
end PI.BeConjNormW
