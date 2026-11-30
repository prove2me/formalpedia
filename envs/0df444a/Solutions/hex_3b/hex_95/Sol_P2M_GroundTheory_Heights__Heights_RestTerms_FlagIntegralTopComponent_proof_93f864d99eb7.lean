-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_RestTerms_FlagIntegralTopComponent_proof_93f864d99eb7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T19:08:33.80981+00:00
-- url     : https://prove2.me/submissions/a9be84c8-eac6-4d2a-8852-defa093628c7

import Mathlib
import Definitions.hex_24.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Statements
import Definitions.hex_c0.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_StatementsFlag
import Definitions.hex_37.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PFlagIntegralTopComponent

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
open GroundTheory.Heights₂.Heights.RestTerms
open MvPolynomial Finset
namespace GroundTheory.Heights₂.Heights.RestTerms
namespace FlagIntegralTopComponent
theorem _root_.solution (h1 : FlagVandermondeHomogeneous.Statement) :
    FlagIntegralTopComponent.Statement := by
  intro f N Φ
  unfold flagIntegral
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg : α.degree = topDegree f N := by
    rw [Finsupp.degree_eq_weight_one]
    exact h1 f N (mem_support_iff.mp hα)
  rw [coeff_homogeneousComponent, if_pos hdeg]
end FlagIntegralTopComponent
end GroundTheory.Heights₂.Heights.RestTerms
