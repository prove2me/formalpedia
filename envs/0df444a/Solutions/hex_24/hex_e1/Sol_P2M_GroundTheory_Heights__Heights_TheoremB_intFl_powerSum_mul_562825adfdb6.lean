-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_intFl_powerSum_mul_562825adfdb6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:05:57.03449+00:00
-- url     : https://prove2.me/submissions/fb350475-2a2b-49b2-8c4a-895e6f5cea27

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_fb.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTotFormula
import Theorems.hex_04.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_intFl_apply_6b4953f0a8b3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (hK : RestTerms.FlagIntegralKillsPowerSums.Statement) (d : IndexData)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ d.N) (σ : Fin d.f) (G : XPoly d) :
    intFl d (RestTerms.blockPowerSum d.f d.N k σ * G) = 0 := by
  rw [intFl_apply, hK d.f d.N k σ G hk1 hkN, mul_zero]
end GroundTheory.Heights₂.Heights.TheoremB
