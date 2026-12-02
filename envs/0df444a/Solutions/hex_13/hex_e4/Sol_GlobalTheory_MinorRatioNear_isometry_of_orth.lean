-- Prove2me | solution 1 for GlobalTheory.MinorRatioNear.isometry_of_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:39:51.594399+00:00
-- url     : https://prove2.me/submissions/20fe1d6a-e33f-422c-aa92-ba06d81637a7

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MulSgnMatMulConjTranspose
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_MinorRatioNear_mul_sgnMat_mul_conjTranspose
import Theorems.hex_e4.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_det_ne_of_orth
import Theorems.hex_9b.hex_98.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_gram_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
  MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.MinorRatioNear
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.MinorRatioNear
theorem _root_.solution {r : ℕ} (X : Data E r) {x0 x : Frame X.Ψ r} (h0 : IsOrth X x0)
    (hx : IsOrth X x) (τ : X.Ψ) :
    ((mat x0 τ)⁻¹ * mat x τ) * sgnMat r X.p0 * ((mat x0 τ)⁻¹ * mat x τ)ᴴ = sgnMat r X.p0 := by
  apply mul_sgnMat_mul_conjTranspose
  have hu : IsUnit (mat x0 τ).det := (ExF.det_ne_of_orth X h0 τ).isUnit
  have := FrameDegreeData.gram_mul τ.1 X.Gm (mat x0 τ) ((mat x0 τ)⁻¹ * mat x τ)
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, hx τ, h0 τ] at this
  exact this.symm
end GlobalTheory.MinorRatioNear
