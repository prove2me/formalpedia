-- Prove2me | solution 3 for ReciprocityTheory.MultiplicativeHeights.ApproximationGraph.graphMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:31.929161+00:00
-- url     : https://prove2.me/submissions/4aec7f0f-7f38-4933-8519-3fa06e26c504

import Definitions.hex_0d.hex_92.Def_ReciprocityTheory_SemistableReduction_ApproxGraphA
import Definitions.hex_ca.hex_77.Def_ReciprocityTheory_SemistableReduction_ApproxGraphB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.ApproximationGraph
open ComplexConjugate
theorem solution (p : ℕ) {r : ℕ} (X : Fin r → Fin r → ℂ) (w : Fin r → ℂ) :
    graphMap p X w = posPart p (∑ j, posPart p w j • X j) + negPart p w := by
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
  | (try unfold graphMap; try unfold posPart; try unfold negPart; first | rfl | simp_all | ring | omega | grind | aesop)
