-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_det_fin_one_4978b9db05fa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:56:52.27582+00:00
-- url     : https://prove2.me/submissions/bcd1287a-1338-409a-86c5-b25dc638413e

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
theorem _root_.solution (L : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)) :
    LinearMap.det (L : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) = L (fun _ => 1) 0 := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin 1)), Matrix.det_unique,
    LinearMap.toMatrix_apply]
  have : (Pi.single 0 1 : Fin 1 → ℂ) = fun _ => 1 := by
    funext i
    fin_cases i
    simp
  simp [this]
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
