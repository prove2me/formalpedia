-- Prove2me | solution 2 for UpperTheory.Esk.Fin0Aux.prod_rep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:48:22.584768+00:00
-- url     : https://prove2.me/submissions/12cfed2d-dc68-4844-9b92-e053c77fd874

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
theorem solution {α : Type} (l : List α) (g : α → ℂ) (n : ℕ) :
    (((List.replicate n l).flatten).map g).prod = (l.map g).prod ^ n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
