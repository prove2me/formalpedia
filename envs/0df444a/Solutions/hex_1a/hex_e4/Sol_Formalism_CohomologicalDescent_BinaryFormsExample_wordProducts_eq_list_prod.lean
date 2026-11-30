-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.wordProducts_eq_list_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:34:38.601944+00:00
-- url     : https://prove2.me/submissions/39d308c4-a365-4829-b434-d12bccb49eb0

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution (S : HidaSetting k V P R) {n : ℕ} (g : Fin n → R × P) :
    S.Fw g = ((List.ofFn g).map S.f).prod ∧ S.Ew g = ((List.ofFn g).map S.e).prod := by
  constructor <;> · rw [List.map_ofFn]; rfl
end Formalism.CohomologicalDescent.BinaryFormsExample
