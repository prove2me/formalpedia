-- Prove2me | solution 1 for GlobalTheory.BlockReps.ofType_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:10:32.573929+00:00
-- url     : https://prove2.me/submissions/b0f7cc9a-9977-4684-b0b1-c4245ee02b21

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_BlockReps_mem_gen
import Theorems.hex_c0.hex_23.Thm_GlobalTheory_BlockReps_stable_gen
import Theorems.hex_20.hex_ff.Thm_GlobalTheory_BlockReps_gen_le
import Theorems.hex_d5.hex_5f.Thm_GlobalTheory_BlockReps_hw_unique
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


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
    {μ : Ix p q → ℚ} {v : V} (hvW : v ∈ W) (hv : IsHW act μ v) : OfType act μ v :=
  ⟨gen act v, Submodule.finiteDimensional_of_le (gen_le hvW hW), mem_gen v, stable_gen v,
    fun _ _ hw hh => (hw_unique hL hW hvW hv hw hh).1⟩
end GlobalTheory.BlockReps
