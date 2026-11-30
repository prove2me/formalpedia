-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.alternant_mul_schur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:33:44.688949+00:00
-- url     : https://prove2.me/submissions/6eb387f3-de96-4981-b570-9d6c922daf3b

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Theorems.hex_fe.hex_b0.Thm_GroundTheory_Automorphic_Spherical_alternant_mul_altQuot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open AddMonoidAlgebra Finset
variable {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (l : Fin n → ℤ) :
    alternant (staircase n) * schur l = alternant (l + staircase n) :=
  alternant_mul_altQuot _
end GroundTheory.Automorphic.Spherical
