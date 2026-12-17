-- Prove2me | solution 1 for GlobalTheory.CxForm.bas_mem_holGe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:35:15.526484+00:00
-- url     : https://prove2.me/submissions/8abd1c8d-c130-4d12-a797-eb165cfe97bf

import Mathlib
import Definitions.hex_ba.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsTorusActionRot
import Definitions.hex_f7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BasSingleMulSelf
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_SS_Model_le_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff
open GlobalTheory GlobalTheory.CxForm
namespace GlobalTheory.CxForm
theorem _root_.solution {n : ℕ} (S : Finset (Fin (n + n))) : bas n S ∈ holGe n (holCount S) :=
  Submodule.subset_span ⟨S, show holCount S ≤ holCount S from le_refl _, rfl⟩
end GlobalTheory.CxForm
