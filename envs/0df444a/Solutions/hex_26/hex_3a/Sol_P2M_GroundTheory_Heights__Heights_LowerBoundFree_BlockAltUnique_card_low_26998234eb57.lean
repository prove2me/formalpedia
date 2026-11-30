-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_card_low_26998234eb57
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:07:07.149129+00:00
-- url     : https://prove2.me/submissions/28354589-19db-486a-a718-b68d71720a2a

import Mathlib
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
import Definitions.hex_67.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlockAltUnique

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial Equiv
open GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
omit [Fintype Ψ] [DecidableEq Ψ]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
theorem _root_.solution (hj : j ≤ N) : (Finset.univ.filter fun i : Fin N => (i : ℕ) < j).card = j := by
  rw [Fin.card_filter_val_lt]
  omega
end GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
