-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Dx1.LZ.levelZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T20:59:24.237507+00:00
-- url     : https://prove2.me/submissions/ed31a553-f825-42d4-847f-00f9db490a10

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_07.hex_4d.Thm_Formalism_FourierDecayAlt_P_Dx1_SN_sliceAt_nil
import Theorems.hex_d1.hex_d5.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_levelZero_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution : LevelZero := by
  exact levelZero_of fun E _ _ _ k r z z' hz hz' F γ => SN.sliceAt_nil (E := E) k r z z' hz hz' F γ
end Formalism.FourierDecayAlt.P.Dx1.LZ
