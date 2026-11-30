-- Prove2me | solution 1 for PI.WBL.Cv.BeC.ptB_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:38:15.70241+00:00
-- url     : https://prove2.me/submissions/f882f2eb-70c5-49d9-bffe-76c7426290f4

import Definitions.hex_da.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_PsiMulStar
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_6d.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_SumNonnegNorms
import Theorems.hex_e7.hex_a0.Thm_PI_WBL_Cv_BeC_sum_nonneg_norms
import Theorems.hex_91.hex_4e.Thm_PI_WBL_Cv_BeC_ptB_nonneg
import Theorems.hex_d8.hex_ca.Thm_Formalism_FourierDecayAlt_P_B6_gN_nonneg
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
theorem _root_.solution {σ : Mx k r → (H →L[ℂ] H)} {a : ℝ} {v1 v2 : H} (h1 : PtB σ a v1) (h2 : PtB σ a v2) :
    PtB σ a (v1 + v2) := by
  obtain ⟨C1, W1, hC1, hW1, hb1⟩ := ptB_nonneg h1
  obtain ⟨C2, W2, hC2, hW2, hb2⟩ := ptB_nonneg h2
  refine ⟨C1 + C2, W1 ++ W2, fun W hW => (List.mem_append.1 hW).elim (hW1 W) (hW2 W), fun w hw x hx => ?_⟩
  have s1 := sum_nonneg_norms σ W1 w
  have s2 := sum_nonneg_norms σ W2 w
  have hg : 0 ≤ Formalism.FourierDecayAlt.B.gN x ^ (1 - a) := Real.rpow_nonneg (Formalism.FourierDecayAlt.P.B6.gN_nonneg x) _
  rw [List.map_append, List.sum_append, inner_add_left]
  calc ‖⟪v1, σ x w⟫_ℂ + ⟪v2, σ x w⟫_ℂ‖ ≤ ‖⟪v1, σ x w⟫_ℂ‖ + ‖⟪v2, σ x w⟫_ℂ‖ := norm_add_le _ _
    _ ≤ C1 * (W1.map fun W => ‖dsigW σ W w‖).sum * Formalism.FourierDecayAlt.B.gN x ^ (1 - a) +
        C2 * (W2.map fun W => ‖dsigW σ W w‖).sum * Formalism.FourierDecayAlt.B.gN x ^ (1 - a) :=
        add_le_add (hb1 w hw x hx) (hb2 w hw x hx)
    _ ≤ _ := by nlinarith [mul_nonneg hC1 s2, mul_nonneg hC2 s1, mul_nonneg (mul_nonneg hC1 s2) hg,
          mul_nonneg (mul_nonneg hC2 s1) hg]
end PI.WBL.Cv.BeC
