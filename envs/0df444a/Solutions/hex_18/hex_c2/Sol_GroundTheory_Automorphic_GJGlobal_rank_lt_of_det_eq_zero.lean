-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.rank_lt_of_det_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:37:33.515034+00:00
-- url     : https://prove2.me/submissions/22b20f22-1324-406e-bc45-c6a936e368dd

import Mathlib
import Definitions.hex_d1.hex_c2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalRank
import Theorems.hex_c2.hex_89.Thm_GroundTheory_Automorphic_GJGlobal_rank_eq_iff_isUnit_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GJGlobal
variable {K : Type*} [Field K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {ξ : Matrix (Fin n) (Fin n) K} (h : ξ.det = 0) : ξ.rank < n := by
  have hle : ξ.rank ≤ n := by
    have := rank_le_card_width ξ
    rwa [Fintype.card_fin] at this
  refine lt_of_le_of_ne hle fun he => ?_
  have := (rank_eq_iff_isUnit_det ξ).1 he
  rw [h] at this
  exact not_isUnit_zero this
end GroundTheory.Automorphic.GJGlobal
