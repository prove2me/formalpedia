-- Prove2me | solution 3 for GlobalTheory.GraphIntertwiner.sumL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:52:59.04425+00:00
-- url     : https://prove2.me/submissions/0ee32016-f0a6-41a8-b752-243668803cb3

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_e7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerNonzeroOnGeneratingSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.GraphIntertwiner
theorem solution {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (a : H →L[ℂ] H) (b : V →L[ℂ] V)
    (z : WithLp 2 (H × V)) :
    sumL a b z = WithLp.toLp 2 (a z.ofLp.1, b z.ofLp.2) := by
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
  | (try unfold sumL; try unfold WithLp.toLp; try unfold z.ofLp; first | rfl | simp_all | ring | omega | grind | aesop)
