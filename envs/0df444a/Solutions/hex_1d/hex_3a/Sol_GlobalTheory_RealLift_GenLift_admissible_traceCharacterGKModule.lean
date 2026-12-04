-- Prove2me | solution 1 for GlobalTheory.RealLift.GenLift.admissible_traceCharacterGKModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:33:59.712486+00:00
-- url     : https://prove2.me/submissions/b4a914be-5827-400f-b5ed-00af039e3000

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_48.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJointHarmonicsHighestWeightEqBotOfNotShape
import Definitions.hex_c2.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFockJointHarmonicsHighestWeightOfShape
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointShapeUniqueAndDegWEq
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_1e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointShapeGenerated

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.FockAlg.MinFirst
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.GenLift
variable {P Q R S : ℕ}
namespace GlobalTheory.RealLift.GenLift
theorem _root_.solution (p q : ℕ) (x : ℚ) : AdmGK (chMod p q x) := fun _ =>
  inferInstanceAs (FiniteDimensional ℂ ↥(hwSub (chAct p q x) _))
end GlobalTheory.RealLift.GenLift
