-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_VarLelongMono_proof_a3931f86e16e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:46:11.41668+00:00
-- url     : https://prove2.me/submissions/516bfba4-e4d7-4110-bb8f-e1f8bc771047

import Mathlib
import Definitions.hex_b8.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StVarLelongAnnulus
import Definitions.hex_41.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegLogDensNonneg
import Definitions.hex_19.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarLelongMono
import Theorems.hex_bd.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_LelongNumberMonotone_chartDens_annulus_nonneg_a83bd110f1f5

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
open MvPolynomial MeasureTheory Matrix ComplexSets
noncomputable section
open LelongNumberMonotone
namespace GroundTheory.Heights₂.Heights
namespace VarLelongMono
theorem _root_.solution (hA : VarLelongAnnulus.Statement) : VarLelongMono.Statement := by
  intro n d J A x r s hJ hdim hAf hr hrs
  have heq := hA n d J A x r s hJ hdim hAf hr hrs
  have hτ : 0 ≤ ∫ y, chartDens J A ((euclBall x s \ euclBall x r).indicator fun _ => 1)
      (fun _ => logDistSq x) y :=
    integral_nonneg fun y => chartDens_annulus_nonneg x hr y
  have hrs0 : 0 ≤ r ^ (2 * (d + 1)) * s ^ (2 * (d + 1)) :=
    mul_nonneg (pow_nonneg hr.le _) (pow_nonneg (hr.le.trans hrs) _)
  have := mul_nonneg hrs0 hτ
  linarith
end VarLelongMono
end GroundTheory.Heights₂.Heights
