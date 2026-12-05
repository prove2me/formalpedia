-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.degLift_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:21:27.52265+00:00
-- url     : https://prove2.me/submissions/aa223e21-9455-4545-abf7-44fe92ac0670

import Definitions.hex_f3.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VLetZeroNear
import Definitions.hex_50.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroPointOver
import Definitions.hex_dc.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddingMapApplyFirstBlock
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_9d.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DegLiftOfParts
import Theorems.hex_6e.hex_22.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_normal_form_left_hypothesis
import Theorems.hex_00.hex_7e.Thm_Formalism_FourierDecayAlt_P_PBG_degLift_of
import Theorems.hex_46.hex_88.Thm_Formalism_FourierDecayAlt_P_PBG_liftDegAll_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
theorem solution (hLF : LeftFubiniLemmas.LeftFubini) (hKr : KrHyp) : KB.DegLift := by
  exact degLift_of (liftDegAll_of hLF LeftFubiniLemmas.normal_form_left_hypothesis hKr)
