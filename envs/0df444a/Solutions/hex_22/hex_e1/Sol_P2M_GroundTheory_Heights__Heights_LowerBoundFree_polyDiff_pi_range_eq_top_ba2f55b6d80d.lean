-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_polyDiff_pi_range_eq_top_ba2f55b6d80d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:53:41.535888+00:00
-- url     : https://prove2.me/submissions/2cf2317b-c319-4615-8890-49c9fcb921e1

import Mathlib
import Definitions.hex_72.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLevelSetLocalInj
import Definitions.hex_ec.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PLevelSetLocalInj
import Theorems.hex_a7.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_polyDiff_apply_d941f5dfccd6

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
open MvPolynomial
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
theorem _root_.solution {J R : Type} [Fintype J] [Fintype R] (f : R → MvPolynomial J ℂ)
    (w₀ : J → ℂ) (hli : LinearIndependent ℂ (fun i => fun j => eval w₀ (pderiv j (f i)))) :
    LinearMap.range ((ContinuousLinearMap.pi fun i => polyDiff (f i) w₀ : (J → ℂ) →L[ℂ] (R → ℂ)) :
      (J → ℂ) →ₗ[ℂ] (R → ℂ)) = ⊤ := by
  classical
  let M : Matrix R J ℂ := Matrix.of fun i j => eval w₀ (pderiv j (f i))
  have hrank : M.rank = Fintype.card R := LinearIndependent.rank_matrix (M := M) hli
  have hLM : ((ContinuousLinearMap.pi fun i => polyDiff (f i) w₀ : (J → ℂ) →L[ℂ] (R → ℂ)) :
      (J → ℂ) →ₗ[ℂ] (R → ℂ)) = M.mulVecLin := by
    refine LinearMap.ext fun v => funext fun i => ?_
    simp [polyDiff_apply, M, Matrix.mulVec, dotProduct]
  rw [hLM]
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, ← hrank, Matrix.rank]
end GroundTheory.Heights₂.Heights.LowerBoundFree
