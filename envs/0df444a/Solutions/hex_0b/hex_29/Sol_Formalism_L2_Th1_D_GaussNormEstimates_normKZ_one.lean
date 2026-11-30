-- Prove2me | solution 1 for Formalism.L2.Th1.D.GaussNormEstimates.normKZ_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:49:03.36834+00:00
-- url     : https://prove2.me/submissions/34e97d8a-0e37-4d5e-8a57-90c3c3ceadc2

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_2a.hex_dd.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open Formalism.L2.Th1.D.GaussNormEstimates
variable {l : ℕ} [hl : Fact l.Prime]
namespace Formalism.L2.Th1.D.GaussNormEstimates
theorem _root_.solution {a : ℤ} (h : ¬ (l : ℤ) ∣ a) : ‖(a : MaximalUnramifiedExtension l)‖ = 1 := by
  rw [normK]; push_cast; exact normZ_one h
end Formalism.L2.Th1.D.GaussNormEstimates
