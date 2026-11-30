-- Prove2me | solution 1 for UpperTheory.Esk.CommutingOperatorTraces.trace_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:01:12.763965+00:00
-- url     : https://prove2.me/submissions/44c16218-3952-459d-9007-58497c4c5a0a

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_a4.hex_5f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_RSubPowApply
import Theorems.hex_64.hex_1b.Thm_UpperTheory_Esk_CommutingOperatorTraces_R_prod_apply
import Theorems.hex_fe.hex_9f.Thm_UpperTheory_Esk_CommutingOperatorTraces_trace_R_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Esk UpperTheory.Esk.CommutingOperatorTraces
open Module Module.End
variable {J V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace UpperTheory.Esk.CommutingOperatorTraces
theorem _root_.solution (T : J → Module.End ℂ V) (hT : ∀ i j, T i * T j = T j * T i) (s : J → ℂ)
    (W : List J) (h : Set.MapsTo (W.map T).prod (E T s) (E T s)) :
    LinearMap.trace ℂ (E T s) ((W.map T).prod.restrict h) =
      (Module.finrank ℂ (E T s) : ℂ) * (W.map s).prod := by
  have : (W.map T).prod.restrict h = (W.map (R T hT s)).prod := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [R_prod_apply]
    rfl
  rw [this, trace_R_prod]
end UpperTheory.Esk.CommutingOperatorTraces
