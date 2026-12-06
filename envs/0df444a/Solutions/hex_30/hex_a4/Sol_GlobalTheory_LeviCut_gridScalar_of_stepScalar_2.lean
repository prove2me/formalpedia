-- Prove2me | solution 2 for GlobalTheory.LeviCut.gridScalar_of_stepScalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:42:50.189425+00:00
-- url     : https://prove2.me/submissions/a183e0ed-a0fb-46b6-950c-52f7175b1a9b

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
import Theorems.hex_b6.hex_21.Thm_GlobalTheory_LeviCut_GridScalarProof_grid_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
open GridScalarProof
namespace GlobalTheory.LeviCut
theorem _root_.solution : StepScalar → GridScalar := by
  intro hS V _ _ a b K e lam v φ T he hD hv hij hT
  have hT' : T ∈ vanSub (a + b) e lam (Finset.range a) := hT
  have key := grid_scalar hS he hD hv hij hT' a le_rfl
  rw [Int.cast_prod]
  simp_rw [Int.cast_prod]
  exact key
end GlobalTheory.LeviCut
