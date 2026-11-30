-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_resolutionVolumeL2_le_sqrt_two_mul_f2b620f9ada1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:40:32.922939+00:00
-- url     : https://prove2.me/submissions/fe6c4018-ebaa-463f-95c3-a078578c0eb4

import Mathlib
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionSup
import Definitions.hex_cb.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTheoremHSM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory
noncomputable section
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (d : HSMDatum D Ω κ) (n : ℕ) (f : MvPolynomial (Ix κ) ℤ) :
    resolutionVolumeL2 d n f ≤ Real.sqrt 2 * resolutionSectionL2Norm d n f := by
  unfold resolutionVolumeL2 resolutionSectionL2Norm
  rw [← Real.sqrt_mul (by norm_num)]
  apply Real.sqrt_le_sqrt
  have hb : 0 ≤ ∫ y, ptNorm d.m (Int.castRingHom ℂ) n f (conjPt (resPt d y)) ^ 2 ∂d.dV :=
    integral_nonneg fun y => sq_nonneg _
  linarith
end GroundTheory.Heights₂.Heights.HilbertSamuel
