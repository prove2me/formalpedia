-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.cut_condition_zero_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:27:37.542052+00:00
-- url     : https://prove2.me/submissions/2666319d-6db8-41a6-a8d6-d0df6fcb9bd6

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA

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
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution : Formalism.MainNotions.S.IsCutS (fun _ : Fin (0 + 1) => ((0 : ℕ) : ℝ)) (fun _ => ((4 : ℕ) : ℝ)) (Set.Icc (-2) (-2)) := by
  refine ⟨0, -2, -2, by norm_num, le_rfl, rfl, by norm_num, by norm_num, ?_⟩
  intro y hy
  have : y = -2 := le_antisymm hy.2 hy.1
  subst this
  norm_num
end Formalism.MainNotions.S.Inh
