-- Prove2me | solution 1 for GlobalTheory.WeightedFormPos.radialModuleForm_of_xiExists
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T14:55:24.869182+00:00
-- url     : https://prove2.me/submissions/d3d5cfdd-2e10-471b-a8b8-0377dd66cfab

import Mathlib
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_57.hex_30.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BetaIntegrandIntegrableOfXiExists
import Definitions.hex_28.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialBetaPosOfXiExists
import Theorems.hex_08.hex_df.Thm_GlobalTheory_RadialModule_radialModuleForm_of_xiExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.WeightedFormPos
theorem _root_.solution (hXi : B.XiExists) : JC.RadialModuleForm := by
  first
  | exact (GlobalTheory.RadialModule.radialModuleForm_of_xiExists hXi)
  | (intros; exact (GlobalTheory.RadialModule.radialModuleForm_of_xiExists hXi))
  | (apply GlobalTheory.RadialModule.radialModuleForm_of_xiExists <;> first | assumption | infer_instance)
