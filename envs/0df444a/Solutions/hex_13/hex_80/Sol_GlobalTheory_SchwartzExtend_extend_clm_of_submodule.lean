-- Prove2me | solution 1 for GlobalTheory.SchwartzExtend.extend_clm_of_submodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:22:14.09236+00:00
-- url     : https://prove2.me/submissions/ac4328b3-fb75-42a6-a795-280f638ed1da

import Mathlib
import Definitions.hex_04.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivSchwartzCompClmLe
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzExtensionFromSubspace
import Theorems.hex_2d.hex_61.Thm_GlobalTheory_SchwartzExtend_exists_extend_clm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SchwartzExtend
namespace GlobalTheory.SchwartzExtend
theorem _root_.solution : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (P : Submodule ℝ Y),
    ∃ E : SchwartzMap P ℂ →L[ℂ] SchwartzMap Y ℂ, ∀ (φ : SchwartzMap P ℂ) (p : P), E φ (p : Y) = φ p :=
  fun P => exists_extend_clm P
end GlobalTheory.SchwartzExtend
