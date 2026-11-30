-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_euclideanNorm_smul_0b7abe7d8fda
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:59:53.234199+00:00
-- url     : https://prove2.me/submissions/d9b46923-59f6-4e8c-8ddf-14fa5515a87f

import Mathlib
import Definitions.hex_0f.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyCharts
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
import Theorems.hex_b0.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_normSq2_smul_b650de4bd303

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
open scoped LinearAlgebra.Projectivization ContDiff
open Topology Set
noncomputable section
variable {N : ℕ}
variable {ι : Type*} [Fintype ι]
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (t : ℂ) (v : ι → ℂ) : norm2 (t • v) = ‖t‖ * norm2 v := by
  rw [norm2, normSq2_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]; rfl
end GroundTheory.Heights₂.Heights
