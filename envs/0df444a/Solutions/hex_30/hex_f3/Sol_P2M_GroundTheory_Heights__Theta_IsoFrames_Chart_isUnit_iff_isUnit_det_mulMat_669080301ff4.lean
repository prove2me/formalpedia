-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_isUnit_iff_isUnit_det_mulMat_669080301ff4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:11:38.615197+00:00
-- url     : https://prove2.me/submissions/3dcf4871-f23f-4aaf-bd23-72a30e43a902

import Mathlib
import Definitions.hex_b5.hex_d8.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_Topology
import Definitions.hex_7d.hex_0a.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.IsoFrames
open GroundTheory.Heights₂.Theta.IsoFrames.Chart
open Matrix TensorProduct GroundTheory.Automorphic Topology
noncomputable section
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [CommRing R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
attribute [local instance] scTop finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
namespace GroundTheory.Heights₂.Theta.IsoFrames.Chart
theorem _root_.solution (z : R ⊗[K] E) :
    IsUnit z ↔ IsUnit (mulMat (K := K) (E := E) z).det := by
  constructor
  · intro hz
    exact (Matrix.isUnit_iff_isUnit_det _).1 (hz.map _)
  · intro hd
    set M := mulMat (K := K) (E := E) z
    have h : z * ofMulMat M⁻¹ = 1 := by
      apply (bA K E R).equivFun.injective
      rw [Module.Basis.equivFun_apply (bA K E R) (z * _), ← Algebra.leftMulMatrix_mulVec_repr,
        ← Module.Basis.equivFun_apply, ofMulMat, LinearEquiv.apply_symm_apply,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
    exact ⟨⟨z, ofMulMat M⁻¹, h, by rw [mul_comm]; exact h⟩, rfl⟩
end GroundTheory.Heights₂.Theta.IsoFrames.Chart
