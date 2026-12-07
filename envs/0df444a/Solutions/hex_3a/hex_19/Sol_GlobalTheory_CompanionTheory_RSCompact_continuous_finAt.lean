-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSCompact.continuous_finAt
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T09:07:24.101803+00:00
-- url     : https://prove2.me/submissions/86591ce2-f435-4451-b63e-be7836d88191

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_09.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicThird
import Theorems.hex_8a.hex_b1.Thm_GroundTheory_Automorphic_Reduction_continuous_finAt
import Theorems.hex_35.hex_8f.Thm_GroundTheory_Automorphic_Reduction_finAt_mul
import Theorems.hex_53.hex_e7.Thm_GroundTheory_Automorphic_Reduction_infAt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open Ad3 Ad3.R
open GroundTheory.Automorphic
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact finAt_mul infAt_mul finAt_one infAt_one)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSCompact
theorem solution (v : Pl) : Continuous (finAt v : G2 → GL (Fin 2) (Qv v)) := by
  exact GroundTheory.Automorphic.Reduction.continuous_finAt v
