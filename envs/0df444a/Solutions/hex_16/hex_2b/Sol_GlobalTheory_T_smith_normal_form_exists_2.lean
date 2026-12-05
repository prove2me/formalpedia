-- Prove2me | solution 2 for GlobalTheory.T.smith_normal_form_exists
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:41:59.013845+00:00
-- url     : https://prove2.me/submissions/745c62a1-9eaf-4489-8aac-afd9ee857e42

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SmithNormalFormExists
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_fc.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SmithNormalFormExistsStatement
import Theorems.hex_e7.hex_d0.Thm_GlobalTheory_T_elementaryDivisors_exist_discretelyValued
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.InertZeta
set_option maxHeartbeats 1000000
theorem _root_.solution : Smith := by
  first
  | exact GlobalTheory.T.elementaryDivisors_exist_discretelyValued
  | (intros; exact GlobalTheory.T.elementaryDivisors_exist_discretelyValued)
  | (apply GlobalTheory.T.elementaryDivisors_exist_discretelyValued <;> first | assumption | infer_instance)
