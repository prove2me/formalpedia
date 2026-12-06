-- Prove2me | solution 1 for GlobalTheory.T.continuous_involutive_local_transpose_inverse
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:06:10.591434+00:00
-- url     : https://prove2.me/submissions/cf03adde-e952-4e5a-b2ab-d740c8997411

import Mathlib
import Definitions.hex_98.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverse
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_f1.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverseStatement
import Theorems.hex_8f.hex_74.Thm_GlobalTheory_BCT_thL_continuous_involutive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (n : ℕ) (w : Pl E), Continuous (thL n w) ∧ ∀ g : GLw n w, thL n w (thL n w g) = g := by
  first | exact @GlobalTheory.BCT.thL_continuous_involutive | exact GlobalTheory.BCT.thL_continuous_involutive | (intros; apply GlobalTheory.BCT.thL_continuous_involutive <;> assumption)
