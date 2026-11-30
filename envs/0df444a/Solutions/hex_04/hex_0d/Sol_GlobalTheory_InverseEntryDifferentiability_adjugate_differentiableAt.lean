-- Prove2me | solution 1 for GlobalTheory.InverseEntryDifferentiability.adjugate_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:29:33.804169+00:00
-- url     : https://prove2.me/submissions/dcc657e3-a0ff-47ce-96d5-17e75eb5b2ad

import Mathlib
import Definitions.hex_35.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvEntryDifferentiableAt
import Theorems.hex_52.hex_b2.Thm_GlobalTheory_InverseEntryDifferentiability_det_differentiableAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InverseEntryDifferentiability
open Matrix
namespace GlobalTheory.InverseEntryDifferentiability
theorem _root_.solution {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {n : Type} [Fintype n] [DecidableEq n] (g : F → Matrix n n ℂ) (x : F)
    (hg : ∀ i j : n, DifferentiableAt ℂ (fun y : F => g y i j) x) (i j : n) :
    DifferentiableAt ℂ (fun y : F => (g y).adjugate i j) x := by
  simp_rw [Matrix.adjugate_apply]
  apply det_differentiableAt (fun y => (g y).updateRow j (Pi.single i 1)) x
  intro k l
  by_cases h : k = j
  · subst h
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne h]
    exact hg k l
end GlobalTheory.InverseEntryDifferentiability
