-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.contravariant_flip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:46:49.376972+00:00
-- url     : https://prove2.me/submissions/1b1a3fa8-6d09-4675-9d59-d76d14dcfe77

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample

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
theorem _root_.solution (S : HidaSetting k V P R) (B : LinearMap.BilinForm k V) (h : Contra S B) :
    Contra S (LinearMap.flip B) := by
  intro a b x y
  rw [LinearMap.flip_apply, LinearMap.flip_apply]
  exact (h b a y x).symm
end Formalism.CohomologicalDescent.BinaryFormsExample
