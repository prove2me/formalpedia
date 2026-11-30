-- Prove2me | solution 1 for CompanionTheory.ThKR.Sieg.Heis.inv_def
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:39:37.693255+00:00
-- url     : https://prove2.me/submissions/632eead8-44a7-49f6-a314-5dc3866ae8e3

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_UnipotentAdelicQuotients_HaarProductClosedCompact
import Definitions.hex_8f.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarProductClosedCompactHolds
import Definitions.hex_c9.hex_fb.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelHaar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory MeasureTheory.Measure Topology Set
open scoped NNReal ENNReal Pointwise
open CompanionTheory CompanionTheory.ThKR CompanionTheory.ThKR.Sieg
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
variable (β : A →+ A →+ B)
namespace CompanionTheory.ThKR.Sieg
namespace Heis
theorem _root_.solution (x : Heis β) : x⁻¹ = (-x.1, -x.2 + β x.1 x.1) := rfl
end Heis
end CompanionTheory.ThKR.Sieg
