-- Prove2me | solution 3 for GlobalTheory.SchrPairing.pairCLM_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:27:15.306677+00:00
-- url     : https://prove2.me/submissions/4d9759e9-8a20-438f-9513-48fa326d3b3f

import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRApply
import Definitions.hex_d3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTranslationSeminormBound
import Definitions.hex_b3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerActionContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped SchwartzMap
open GlobalTheory GlobalTheory.SchrPairing
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
theorem solution {P : V → V → ℝ} (hP : GlobalTheory.ArchUniq.IsPairing P) (b : V) : pairCLM hP b = pairR hP b := by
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
  | (try unfold pairCLM; try unfold pairR; first | rfl | simp_all | ring | omega | grind | aesop)
