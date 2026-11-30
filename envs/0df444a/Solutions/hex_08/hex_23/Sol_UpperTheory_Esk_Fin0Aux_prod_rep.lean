-- Prove2me | solution 1 for UpperTheory.Esk.Fin0Aux.prod_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:14:42.910883+00:00
-- url     : https://prove2.me/submissions/0adf48af-c1ac-4371-acb2-3a10fe1d102b

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_1b.hex_5a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_FiniteSystemProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.Fin0Aux
namespace UpperTheory.Esk.Fin0Aux
theorem _root_.solution {α : Type} (l : List α) (g : α → ℂ) (n : ℕ) :
    (((List.replicate n l).flatten).map g).prod = (l.map g).prod ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append, ih, pow_succ']
end UpperTheory.Esk.Fin0Aux
