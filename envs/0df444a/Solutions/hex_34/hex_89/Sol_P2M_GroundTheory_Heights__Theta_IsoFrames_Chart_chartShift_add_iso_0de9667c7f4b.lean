-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_chartShift_add_iso_0de9667c7f4b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:31:29.552919+00:00
-- url     : https://prove2.me/submissions/c1ddbc42-99f2-4f68-8806-f3b24505e157

import Mathlib
import Definitions.hex_7b.hex_3f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_Imports
import Definitions.hex_a7.hex_35.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousOnChartProjM
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Definitions.hex_b4.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousFramePairLeft
import Theorems.hex_85.hex_9a.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_chartShift_of_mem_e343200d5615
import Theorems.hex_2d.hex_64.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_chartShift_of_notMem_64d9172c8380
import Theorems.hex_fa.hex_00.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_shiftT_add_iso_94e59b4d5676
import Theorems.hex_8b.hex_b4.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_framePair_add_iso_5b8d6d8cafb8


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
open MeasureTheory Topology Filter Set Matrix TensorProduct GroundTheory.Automorphic FibreMeasure
noncomputable section
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [CommRing R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
  [LocallyCompactSpace R] [T2Space R] [SecondCountableTopology R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} {H : Matrix ι ι E}
attribute [local instance] scTop finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
local infixl:70 " ⬝ " => @HMul.hMul _ _ _ instHMulOfFintypeOfMulOfAddCommMonoid
variable {Z : Matrix ι (Fin p) (R ⊗[K] E)}
variable (hRu : IsOpen {r : R | IsUnit r}) (hRi : ∀ r : R, IsUnit r → ContinuousAt Ring.inverse r)
namespace GroundTheory.Heights₂.Theta.IsoFrames.Chart
theorem _root_.solution (hZ : gram K E R H Z = 0) (S : HermSp K E R p) (X : FrameSp K E R ι p)
    (d : FrameSp K E R (Fin p) p) :
    chartShift H Z S (ofM (toM X + Z ⬝ toM d)) = chartShift H Z S X := by
  have hmem : ofM (toM X + Z ⬝ toM d) ∈ chartSet R p H Z ↔ X ∈ chartSet R p H Z := by
    show IsUnit _ ↔ IsUnit _
    rw [show toM (ofM (toM X + Z ⬝ toM d) : FrameSp K E R ι p) = toM X + Z ⬝ toM d from rfl,
      framePair_add_iso hZ]
  by_cases hX : X ∈ chartSet R p H Z
  · have h1 := chartShift_of_mem (S := S) hX
    have h2 := chartShift_of_mem (S := S) (hmem.2 hX)
    rw [show toM (ofM (toM X + Z ⬝ toM d) : FrameSp K E R ι p) = toM X + Z ⬝ toM d from rfl,
      shiftT_add_iso hZ, ← h1] at h2
    exact h2
  · rw [chartShift_of_notMem hX, chartShift_of_notMem (fun h ↦ hX (hmem.1 h))]
end GroundTheory.Heights₂.Theta.IsoFrames.Chart
