-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_hsymm_fin_zero_succ_42a52d2191fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:13:01.802253+00:00
-- url     : https://prove2.me/submissions/ef10844a-444b-4624-92eb-4679aac61111

import Mathlib
import Definitions.hex_09.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosure
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_a8.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreClosureNumber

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
theorem _root_.solution (c : ℕ) : hsymm (Fin 0) ℤ (c + 1) = 0 := by
  rw [hsymm]
  refine Finset.sum_eq_zero fun s _ => ?_
  obtain ⟨a, -⟩ := s.exists_mem
  exact a.elim0
end GroundTheory.Heights₂.Heights.NumbersDVR
