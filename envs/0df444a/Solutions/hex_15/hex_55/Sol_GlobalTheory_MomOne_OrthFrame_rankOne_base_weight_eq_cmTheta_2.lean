-- Prove2me | solution 2 for GlobalTheory.MomOne.OrthFrame.rankOne_base_weight_eq_cmTheta
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:02.922569+00:00
-- url     : https://prove2.me/submissions/895c6461-006f-4c74-adc2-acea39a87052

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsOrthogonalFrameNormsCoprimeOfUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators ComplexOrder
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.OrthFrame
variable {g : ℕ}
theorem solution (d : ℕ) : w0 d = wK d := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
