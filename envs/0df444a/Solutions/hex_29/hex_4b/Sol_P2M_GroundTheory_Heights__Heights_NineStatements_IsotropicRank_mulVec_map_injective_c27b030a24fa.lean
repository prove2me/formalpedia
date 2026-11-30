-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_mulVec_map_injective_c27b030a24fa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:53:59.287264+00:00
-- url     : https://prove2.me/submissions/e06149d4-7505-457a-9ca5-340598f0d1d4

import Mathlib
import Definitions.hex_34.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StIsotropicRank
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
import Definitions.hex_8f.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PIsotropicRank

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField
open scoped Matrix
open GroundTheory.Heights₂.Heights.NineStatements.IsotropicRank
namespace GroundTheory.Heights₂.Heights.NineStatements.IsotropicRank
theorem _root_.solution {K L : Type*} [Field K] [Field L] {n r : ℕ} (σ : K →+* L)
    (M : Matrix (Fin n) (Fin r) K) (hM : Function.Injective M.mulVec) : Function.Injective (M.map σ).mulVec := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin M)
    (LinearMap.ker_eq_bot.mpr hM)
  have hL : LinearMap.toMatrix' g * M = 1 := by
    have hM' : LinearMap.toMatrix' (Matrix.mulVecLin M) = M := by
      rw [← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
    rw [← hM', ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  have hLσ : (LinearMap.toMatrix' g).map σ * M.map σ = 1 := by
    rw [← Matrix.map_mul, hL, Matrix.map_one _ (map_zero σ) (map_one σ)]
  intro c d hcd
  have h := congrArg ((LinearMap.toMatrix' g).map σ).mulVec hcd
  simpa only [Matrix.mulVec_mulVec, hLσ, Matrix.one_mulVec] using h
end GroundTheory.Heights₂.Heights.NineStatements.IsotropicRank
