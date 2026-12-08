-- Prove2me | solution 3 for GlobalTheory.PrinTwo.DiffSpan.elemDiff_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:00.838379+00:00
-- url     : https://prove2.me/submissions/7533f925-3232-46aa-828b-7cd4c5f08601

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_43.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BallIndicatorSmallerBallsSumStatement
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferenceSpanLeStableSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.DiffSpan
open GlobalTheory.PrinTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution (c c' : k) (r : kˣ) (x : k) :
    elemDiff c c' r x = (ball c r).indicator 1 x - (ball c' r).indicator 1 x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold elemDiff; try unfold ball; try unfold indicator; first | rfl | simp_all | ring | omega | grind | aesop)
