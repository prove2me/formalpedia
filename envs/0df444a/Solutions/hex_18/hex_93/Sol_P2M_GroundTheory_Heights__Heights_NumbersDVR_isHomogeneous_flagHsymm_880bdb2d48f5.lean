-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_isHomogeneous_flagHsymm_880bdb2d48f5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:17:56.837308+00:00
-- url     : https://prove2.me/submissions/49a6006b-022a-46cb-bf63-66ed6994d420

import Mathlib
import Definitions.hex_09.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosure
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_a8.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreClosureNumber
import Theorems.hex_d8.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isHomogeneous_flagVar_dc5f2ce7e0f0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (N n : ℕ) : ∀ k c, (flagHsymm N n k c).IsHomogeneous c
  | 0, c => by
    unfold flagHsymm
    split_ifs with h
    · subst h
      exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ _
  | k + 1, c => by
    unfold flagHsymm
    refine IsHomogeneous.sum _ _ _ fun j hj => ?_
    have hj' : j ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h := (solution N n k (c - j)).mul ((isHomogeneous_flagVar N n k).pow j)
    convert h using 1
    rw [one_mul]
    omega
end GroundTheory.Heights₂.Heights.NumbersDVR
