-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.qc_lift_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:29:31.593901+00:00
-- url     : https://prove2.me/submissions/887a31f0-c0cc-4729-bdf6-90ec09971993

import Definitions.hex_02.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DerivativeRepresentation
import Definitions.hex_08.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_InitialMinorLiftFirstEntry
import Theorems.hex_45.hex_7f.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_shapeC_om
import Theorems.hex_9e.hex_a0.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_initMinor_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (A : Type) [CommRing A] (r s : ℕ) (hs : s ≤ r) (hs' : s + 1 ≤ r + 1 + 1) (I : Fin s → Fin r) :
    initMinor A (qcLiftI I) hs' ∈ dualWeyl A (r + 1 + 1) (r + 1 + 1) (shapeC 1 (qcOm r s)) := by
  rw [qc_shapeC_om r s hs]
  exact qc_initMinor_mem A (qcLiftI I) hs'
end Formalism.MainNotions.flipOneThree.Pf
