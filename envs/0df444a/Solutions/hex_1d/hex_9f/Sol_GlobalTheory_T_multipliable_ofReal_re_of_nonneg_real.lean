-- Prove2me | solution 1 for GlobalTheory.T.multipliable_ofReal_re_of_nonneg_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:58:59.737614+00:00
-- url     : https://prove2.me/submissions/4bb9e1aa-4f10-4d15-8882-0eafef4d4684

import Mathlib
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MultipliableOfRealReOfComplex
import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_1b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MultipliableOfRealReOfComplexStatement
import Theorems.hex_8d.hex_4a.Thm_P2M_GlobalTheory_multipliable_ofReal_re_of_complex__3dbea2ee2ca8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) (c : ι → ℂ), Multipliable c → (∀ i, (c i).im = 0 ∧ 0 ≤ (c i).re) → Multipliable (fun i => ENNReal.ofReal (c i).re) ∧ ∏' i, ENNReal.ofReal (c i).re = ENNReal.ofReal (∏' i, c i).re := by
  first | exact @GlobalTheory.multipliable_ofReal_re_of_complex' | exact GlobalTheory.multipliable_ofReal_re_of_complex' | (intros; apply GlobalTheory.multipliable_ofReal_re_of_complex' <;> assumption)
end _root_.GlobalTheory.T
