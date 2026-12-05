-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.level_zero_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:41:10.775889+00:00
-- url     : https://prove2.me/submissions/8d4bcd56-1e13-4c40-afc8-cbee0bcdfd2e

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_5b.hex_2a.Thm_Formalism_FourierDecayAlt_Final_d_levelZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
theorem solution : Formalism.FourierDecayAlt.D.LevelZero := by
  exact @Formalism.FourierDecayAlt.Final.d_levelZero
