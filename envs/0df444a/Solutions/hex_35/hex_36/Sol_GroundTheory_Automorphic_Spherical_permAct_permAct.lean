-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.permAct_permAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:32:42.720713+00:00
-- url     : https://prove2.me/submissions/1b78e59c-4643-4292-85c7-2209467c908e

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Theorems.hex_9a.hex_b4.Thm_GroundTheory_Automorphic_Spherical_permAct_mul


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
theorem _root_.solution (σ τ : Equiv.Perm (Fin n)) (p : LaurentRing n) :
    permAct σ (permAct τ p) = permAct (σ * τ) p := by
  rw [permAct_mul]
  rfl
end GroundTheory.Automorphic.Spherical
