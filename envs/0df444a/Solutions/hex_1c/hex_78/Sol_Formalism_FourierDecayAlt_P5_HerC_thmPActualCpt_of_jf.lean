-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerC.thmPActualCpt_of_jf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:24:03.029181+00:00
-- url     : https://prove2.me/submissions/178dd08a-d71f-4962-a9e6-10e315090168

import Definitions.hex_9c.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StepFormCptAllOfStepFormAll
import Definitions.hex_ba.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerAnalyticFOfCls
import Definitions.hex_1c.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferWordEntriesMem
import Definitions.hex_92.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpLEqZeroOfEventually
import Theorems.hex_b9.hex_42.Thm_Formalism_FourierDecayAlt_P5_HerC_herCptTopAll_of_jf
import Theorems.hex_4d.hex_d7.Thm_Formalism_FourierDecayAlt_P5_HerC_thmPActualCpt_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P5.HerC
theorem _root_.solution (hJ : JFCptLocAll) (hSF : StepFormCptAll) : ThmPActualCpt := thmPActualCpt_of_parts (herCptTopAll_of_jf hJ) hSF
end Formalism.FourierDecayAlt.P5.HerC
