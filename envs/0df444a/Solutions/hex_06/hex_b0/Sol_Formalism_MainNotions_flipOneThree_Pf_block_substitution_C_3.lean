-- Prove2me | solution 3 for Formalism.MainNotions.flipOneThree.Pf.block_substitution_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:34:09.934482+00:00
-- url     : https://prove2.me/submissions/28694e3e-62d2-492f-b244-682c5099b5e9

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold sub2; first | rfl | ring | abel | norm_num | simp_all | grind)
