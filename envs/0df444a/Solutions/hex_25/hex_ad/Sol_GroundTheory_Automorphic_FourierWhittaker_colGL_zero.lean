-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.colGL_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:14:39.018104+00:00
-- url     : https://prove2.me/submissions/062552ab-d621-4b74-8260-4791ff34c636

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Theorems.hex_9c.hex_00.Thm_GroundTheory_Automorphic_FourierWhittaker_uGL_zero
import Theorems.hex_85.hex_64.Thm_GroundTheory_Automorphic_FourierWhittaker_colX_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {n : ℕ} {R : Type*} [CommRing R]
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (k : ℕ) : colGL (n := n) (R := R) k 0 = 1 := by
  rw [colGL, colX_zero, uGL_zero]
end GroundTheory.Automorphic.FourierWhittaker
