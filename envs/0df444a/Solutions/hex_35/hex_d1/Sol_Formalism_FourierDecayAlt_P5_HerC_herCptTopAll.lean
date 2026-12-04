-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerC.herCptTopAll
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:53:38.040327+00:00
-- url     : https://prove2.me/submissions/24a9c28a-f76a-4947-be52-3686dca80e86

import Definitions.hex_92.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpLEqZeroOfEventually
import Definitions.hex_48.hex_ef.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GroupFactorizationHolds
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_6f.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmPActualCptOfStepForm
import Theorems.hex_b9.hex_42.Thm_Formalism_FourierDecayAlt_P5_HerC_herCptTopAll_of_jf
import Theorems.hex_bc.hex_bc.Thm_Formalism_FourierDecayAlt_P5_HerC_jfCptLocAll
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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem solution : HerCptTopAll := by
  exact Formalism.FourierDecayAlt.P5.HerC.herCptTopAll_of_jf (Formalism.FourierDecayAlt.P5.HerC.jfCptLocAll)
