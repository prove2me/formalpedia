-- Prove2me | solution 1 for PI.WBL.Cv.BeC.ptB_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:04:25.863899+00:00
-- url     : https://prove2.me/submissions/8f82ba3e-8f31-4f6b-8e32-553561e79c55

import Definitions.hex_da.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_PsiMulStar
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_6d.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_SumNonnegNorms
import Theorems.hex_e7.hex_a0.Thm_PI_WBL_Cv_BeC_sum_nonneg_norms
import Theorems.hex_91.hex_4e.Thm_PI_WBL_Cv_BeC_ptB_nonneg
import Theorems.hex_63.hex_c5.Thm_PI_WBL_Cv_BeC_inner_sig
import Theorems.hex_eb.hex_ab.Thm_PI_WBL_Cv_BeC_gN_rpow_trans
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv PI.WBL.Cv.BeC
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.Cv
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
namespace PI.WBL.Cv.BeC
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {σ : Mx k r → (H →L[ℂ] H)} {a : ℝ} (hG : GrpF k r z)
    (hσ : SigU σ) (ha : 1 ≤ a) {w0 : H} (h0 : PtB σ a w0) {y : Mx k r} (hy : y ∈ UH (Hpk k r)) :
    PtB σ a (σ y w0) := by
  obtain ⟨C, Ws, hC, hWs, hb⟩ := ptB_nonneg h0
  refine ⟨C * Formalism.FourierDecayAlt.B.gN y ^ (a - 1), Ws, hWs, fun w hw x hx => ?_⟩
  obtain ⟨hyi1, hyi2, hyi⟩ := hG.2.1 y hy
  have hyx : y⁻¹ * x ∈ UH (Hpk k r) := hG.1 _ hyi _ hx
  have he : y * (y⁻¹ * x) = x := by rw [← Matrix.mul_assoc, hyi1, Matrix.one_mul]
  have hsx : σ x w = σ y (σ (y⁻¹ * x) w) := by
    conv_lhs => rw [← he]
    rw [hσ.2.1 _ hy _ hyx]
    rfl
  rw [hsx, inner_sig hσ hy]
  have hS := sum_nonneg_norms σ Ws w
  have hb' := hb w hw _ hyx
  have ht := gN_rpow_trans ha hx hy hyx he
  calc ‖⟪w0, σ (y⁻¹ * x) w⟫_ℂ‖ ≤ C * (Ws.map fun W => ‖dsigW σ W w‖).sum * Formalism.FourierDecayAlt.B.gN (y⁻¹ * x) ^ (1 - a) := hb'
    _ ≤ C * (Ws.map fun W => ‖dsigW σ W w‖).sum * (Formalism.FourierDecayAlt.B.gN y ^ (a - 1) * Formalism.FourierDecayAlt.B.gN x ^ (1 - a)) :=
        mul_le_mul_of_nonneg_left ht (mul_nonneg hC hS)
    _ = C * Formalism.FourierDecayAlt.B.gN y ^ (a - 1) * (Ws.map fun W => ‖dsigW σ W w‖).sum * Formalism.FourierDecayAlt.B.gN x ^ (1 - a) := by
        ring
end PI.WBL.Cv.BeC
