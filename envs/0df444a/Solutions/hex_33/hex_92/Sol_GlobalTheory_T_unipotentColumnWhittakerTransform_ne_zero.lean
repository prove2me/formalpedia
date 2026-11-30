-- Prove2me | solution 1 for GlobalTheory.T.unipotentColumnWhittakerTransform_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:14:27.905145+00:00
-- url     : https://prove2.me/submissions/bdc88096-086c-44a9-abd3-9dd99dc3f52a

import Mathlib
import Definitions.hex_f0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentColumnWhittakerTransformNeZero
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_b2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentColumnWhittakerTransformNeZeroStatement
import Theorems.hex_4b.hex_bf.Thm_GlobalTheory_CuspGeneric_colT_ne_zero_of_good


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (ψ : AddChar (Ad E) ℂ), StdPsi ψ → ∀ (m : ℕ) (f : GA E a → ℂ), m + 1 < a → Good ψ (m + 1) f → f ≠ 0 → colT ψ (m + 1) f ≠ 0 := by
  first | exact @GlobalTheory.CuspGeneric.colT_ne_zero_of_good | exact GlobalTheory.CuspGeneric.colT_ne_zero_of_good | (intros; apply GlobalTheory.CuspGeneric.colT_ne_zero_of_good <;> assumption)
end _root_.GlobalTheory.T
