-- Prove2me | solution 1 for GlobalTheory.T.columnWhittakerTransform_keeps_later_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:57:39.830698+00:00
-- url     : https://prove2.me/submissions/fa975328-5a71-47e0-8087-70d13075f5c0

import Mathlib
import Definitions.hex_b6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColumnWhittakerTransformKeepsLaterLaw
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_09.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColumnWhittakerTransformKeepsLaterLawStatement
import Theorems.hex_94.hex_06.Thm_GlobalTheory_CuspGeneric_colT_law_of_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (ψ : AddChar (Ad E) ℂ) (m : ℕ) (f : GA E a → ℂ), Good ψ (m + 1) f → ∀ k, m + 1 < k → ∀ (y : UnipotentBlockColumnIndex a k k → Ad E) (g : GA E a), colT ψ (m + 1) f (blkU y * g) = ψ (dot (eLast a k) y) * colT ψ (m + 1) f g := by
  first | exact @GlobalTheory.CuspGeneric.colT_law_of_good | exact GlobalTheory.CuspGeneric.colT_law_of_good | (intros; apply GlobalTheory.CuspGeneric.colT_law_of_good <;> assumption)
end _root_.GlobalTheory.T
