-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuousAt_matrix_inv_A_5df8fd836ce8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:02:49.774517+00:00
-- url     : https://prove2.me/submissions/f4426799-fa49-4a88-a2d0-12945c3f60f5

import Mathlib
import Definitions.hex_b5.hex_d8.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_Topology
import Definitions.hex_7d.hex_0a.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Theorems.hex_de.hex_dd.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuousAt_inverse_A_adf54bb946aa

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
variable (hRu : IsOpen {r : R | IsUnit r}) (hRi : ∀ r : R, IsUnit r → ContinuousAt Ring.inverse r)
include hRu hRi
namespace GroundTheory.Heights₂.Theta.IsoFrames.Chart
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (R ⊗[K] E)) (hM : IsUnit M.det) : ContinuousAt Inv.inv M :=
  continuousAt_matrix_inv M (continuousAt_inverse_A hRu hRi _ hM)
end GroundTheory.Heights₂.Theta.IsoFrames.Chart
