-- Prove2me | solution 3 for ReciprocityTheory.MultiplicativeHeights.blockCoordEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:31.324174+00:00
-- url     : https://prove2.me/submissions/26cea1bd-d5e9-48c6-9745-dd4127e88681

import Definitions.hex_12.hex_4b.Def_ReciprocityTheory_SemistableReduction_SphereLogIntegrableStatement
import Definitions.hex_85.hex_81.Def_ReciprocityTheory_SemistableReduction_AeBlockSphereEvalNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open MeasureTheory Metric
theorem solution {B n : ℕ} (y : Fin B → EuclideanSpace ℂ (Fin n)) (p : Fin B × Fin n) :
    blockCoordEquiv B n y p = WithLp.ofLp (y p.1) p.2 := by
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
  | (try unfold blockCoordEquiv; try unfold WithLp.ofLp; first | rfl | simp_all | ring | omega | grind | aesop)
