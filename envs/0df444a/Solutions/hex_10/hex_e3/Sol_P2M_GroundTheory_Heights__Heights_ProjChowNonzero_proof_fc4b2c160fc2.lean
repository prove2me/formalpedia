-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ProjChowNonzero_proof_fc4b2c160fc2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:23:48.243705+00:00
-- url     : https://prove2.me/submissions/f6f2651d-1f3e-4982-8ff0-f88689d6b53c

import Mathlib
import Definitions.hex_76.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsProjChowNonzero
import Definitions.hex_ee.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PIncidenceZeroLocus
import Definitions.hex_2a.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PProjChowNonzero
import Theorems.hex_15.hex_71.Thm_P2M_GroundTheory_Heights__Heights_ProjChowNonzero_eq_zero_of_isFiniteProjection_8c93cbd97ac1
import Theorems.hex_09.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_ProjChowNonzero_aeval_ne_zero_of_not_incidence_5e2c1ccf5a9f
import Theorems.hex_d4.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_ProjChowNonzero_toK_injective_619b1b6f8180
import Theorems.hex_ba.hex_94.Thm_P2M_GroundTheory_Heights__Heights_ProjChowNonzero_value_eq_fcf9e3525991
import Theorems.hex_9b.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_ProjChowNonzero_atPt_aeval_07d6f56477c9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace ProjChowNonzero
theorem _root_.solution : ProjChowNonzero.Statement := by
  intro n e W f A hW hf hA
  rw [ProjChowNonzero.value_eq]
  intro h0
  have h1 : aeval (ProjChowNonzero.locPar A) f = 0 :=
    (map_eq_zero_iff _ (ProjChowNonzero.toK_injective e)).mp h0
  have h2 := congrArg (ProjChowNonzero.atPt e) h1
  rw [map_zero, ProjChowNonzero.atPt_aeval] at h2
  refine ProjChowNonzero.aeval_ne_zero_of_not_incidence hW.isHomog hf _ (fun y hyW hyv => ?_) h2
  refine ProjChowNonzero.eq_zero_of_isFiniteProjection hW.isHomog hA hyW fun i => ?_
  have hi := hyv i
  cases i using Fin.cases with
  | zero => simpa [ComplexSets.linPoly] using hi
  | succ i =>
    simp only [Fin.cases_succ, neg_mul, Finset.sum_neg_distrib, neg_eq_zero] at hi
    simpa [ComplexSets.linPoly] using hi
end ProjChowNonzero
end GroundTheory.Heights₂.Heights
