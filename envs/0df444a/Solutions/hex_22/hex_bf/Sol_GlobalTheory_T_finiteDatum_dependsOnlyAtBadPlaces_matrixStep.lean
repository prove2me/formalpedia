-- Prove2me | solution 1 for GlobalTheory.T.finiteDatum_dependsOnlyAtBadPlaces_matrixStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:21:24.719015+00:00
-- url     : https://prove2.me/submissions/25b83082-0531-4f23-84df-56a8dd2a4ee0

import Mathlib
import Definitions.hex_af.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumDependsOnlyAtBadPlacesMatrixStep
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_a1.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumDependsOnlyAtBadPlacesMatrixStepStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_52.hex_67.Thm_GlobalTheory_AwayMat_ptAway_mat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ i hi, i < t.m2 → PtAway A a i hi) := by
  first | exact @GlobalTheory.AwayMat.ptAway_mat | exact GlobalTheory.AwayMat.ptAway_mat | (intros; apply GlobalTheory.AwayMat.ptAway_mat <;> assumption)
end _root_.GlobalTheory.T
