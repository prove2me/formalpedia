-- Prove2me | solution 2 for Formalism.MainNotions.flipOneThree.Pf.block_substitution_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:11:03.088313+00:00
-- url     : https://prove2.me/submissions/828cf22d-f45e-46de-9f0b-e597406e1f8d

import Definitions.hex_00.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_QaWeightRowInd
import Definitions.hex_d5.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_BlockSubstitutionBlockEmb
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {K : Type} [Field K] {r : ℕ}
theorem solution (a : K) : sub2 K r (C a) = C (C a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
