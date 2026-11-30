-- Prove2me | solution 1 for GlobalTheory.BlockReps.gen_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:30:45.421397+00:00
-- url     : https://prove2.me/submissions/a13a1820-f4a1-4c0b-a190-646afdd2cd74

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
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
theorem _root_.solution {v : V} {N : Submodule ℂ V} (hv : v ∈ N) (hN : KStable act N) : gen act v ≤ N :=
  sInf_le ⟨hv, hN⟩
end GlobalTheory.BlockReps
