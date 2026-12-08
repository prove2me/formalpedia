-- Prove2me | solution 2 for GlobalTheory.TransConstForm.sum_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:23:06.781155+00:00
-- url     : https://prove2.me/submissions/f92b8270-b0f3-41b5-a3e4-4a2432e7fa4f

import Mathlib
import Definitions.hex_d7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantSchwartzUnique
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_a8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCompactSupportDenseStatement
import Definitions.hex_47.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzPairingContinuousFunctionalStatement
import Definitions.hex_bd.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealCompactPartitionUnityStatement
import Definitions.hex_d7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationIsometrySchwartzOperatorStatement
import Definitions.hex_31.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFormConstL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.TransConstForm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem solution {ι : Type} (s : Finset ι) (F : ι → 𝓢(V, ℂ)) (x : V) : (∑ i ∈ s, F i) x = ∑ i ∈ s, F i x := by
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
