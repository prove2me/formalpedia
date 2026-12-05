-- Prove2me | solution 1 for GlobalTheory.WeightedFormPos.formPosCpt_of_xiExists
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:29:06.483067+00:00
-- url     : https://prove2.me/submissions/b1f40b77-46f7-4407-af88-349e15d92bb7

import Mathlib
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_dd.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadContinuityAtZeroOfStandard
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_28.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialBetaPosOfXiExists
import Definitions.hex_30.hex_70.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PosAtOfCptCoefOfThmPActualCpt
import Theorems.hex_d5.hex_80.Thm_GlobalTheory_WeightedFormPos_form_nonneg_of_cptCoef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.QuantumDeterminants NumberField MeasureTheory
open scoped ComplexOrder
open GlobalTheory GlobalTheory.WeightedFormPos
theorem solution (hXi : B.XiExists) : PBL.FormPosCpt := by
  exact fun hP _ _ _ _ _ _ _ _ P p j hj w hc x hx => form_nonneg_of_cptCoef hXi hP P p j hj w hc x hx
