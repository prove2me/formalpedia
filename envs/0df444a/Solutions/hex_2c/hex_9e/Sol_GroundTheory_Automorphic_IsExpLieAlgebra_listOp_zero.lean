-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.listOp_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:34:00.064298+00:00
-- url     : https://prove2.me/submissions/55b1649b-7352-4693-9fbd-efe1aa9d8c2b

import Mathlib
import Definitions.hex_2b.hex_4b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_ParametrixLie
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
import Theorems.hex_52.hex_70.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_listOp_smul
import Theorems.hex_1b.hex_2c.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothVector_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution (L : List 𝔤) : h.listOp π L (0 : E) = 0 := by
  have := h.listOp_smul π (h.isSmoothVector_zero π) 0 L
  rwa [zero_smul, zero_smul] at this
end GroundTheory.Automorphic.IsExpLieAlgebra
