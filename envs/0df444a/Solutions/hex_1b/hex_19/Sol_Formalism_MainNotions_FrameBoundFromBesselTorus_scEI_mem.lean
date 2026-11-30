-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.scEI_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:34:03.31004+00:00
-- url     : https://prove2.me/submissions/64a3c275-9b6b-4908-9434-57f206240ac1

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Theorems.hex_c0.hex_0a.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_scEI_realify

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (hκ : 0 < κ) (hτ : 0 < τ) :
    ∀ x ∈ lieE (Nset k r), scEI k r κ τ x ∈ lieE (Nset k r) := by
  intro x hx
  refine span_mem_of_image ?_ hx
  rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
  refine ⟨cjI k r κ τ X, ?_, (scEI_realify X).symm⟩
  rw [← cj_mem_lieOf_iff hκ hτ, cj_cjI hκ hτ]; exact hX
end Formalism.MainNotions.FrameBoundFromBesselTorus
