-- Prove2me | solution 1 for GlobalTheory.BlockReps.hw_dominant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:14:35.01105+00:00
-- url     : https://prove2.me/submissions/76fa2163-8a93-4942-a50d-12e706b5e2ab

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Theorems.hex_6b.hex_a1.Thm_GlobalTheory_BlockReps_dominant
import Theorems.hex_03.hex_c8.Thm_GlobalTheory_BlockReps_stable_bot
import Theorems.hex_a4.hex_6b.Thm_GlobalTheory_TensorHW_mem_hw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.TensorHW
noncomputable section
open GlobalTheory GlobalTheory.BlockReps
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {act : Mat p q →ₗ[ℂ] Module.End ℂ V}
namespace GlobalTheory.BlockReps
theorem _root_.solution (hL : IsKLieAct act) {W : Submodule ℂ V} [FiniteDimensional ℂ W] (hW : KStable act W)
    {μ : Ix p q → ℚ} {v : V} (hv : v ∈ W) (h : IsHW act μ v) {a b : Ix p q} (hab : posC a b) :
    ∃ k : ℕ, μ a - μ b = k :=
  dominant hL hW stable_bot ⟨hv, h.2.1⟩ h.1 hab ((mem_hw.1 h.2).2 a b hab)
end GlobalTheory.BlockReps
