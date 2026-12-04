-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.R2.th_ggpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:54:31.548446+00:00
-- url     : https://prove2.me/submissions/08bb9e1f-10a4-44ea-8072-8e1def5f85b0

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_21.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_th_gg
import Theorems.hex_d2.hex_a0.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_thb_gg
import Theorems.hex_d4.hex_4c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_gg_ggi
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_91.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_gg_ggi
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_b4.hex_35.Thm_Formalism_FourierDecayAlt_P_Mx5_gg_ggi
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.R2
theorem _root_.solution (hτ : 1 ≤ τ) (b : ℕ) : th ((gg : S τ) ^ b) = (b : ℂ) • (z * zb * ggi * gg ^ b) ∧
    thb ((gg : S τ) ^ b) = (b : ℂ) • (z * zb * ggi * gg ^ b) := by
  have h := gg_ggi hτ
  induction b with
  | zero => simp [th_one hτ, thb_one hτ]
  | succ b ih =>
    rw [pow_succ, th_mul, thb_mul, ih.1, ih.2, th_gg hτ, thb_gg hτ]
    have : (b : ℂ) • (z * zb * ggi * gg ^ b) * gg + gg ^ b * (z * zb) =
        ((b + 1 : ℕ) : ℂ) • (z * zb * ggi * (gg ^ b * (gg : S τ))) := by
      push_cast
      rw [add_smul, one_smul, smul_mul_assoc]
      congr 1
      · congr 1; ring
      · linear_combination (-(z * zb * gg ^ b)) * h
    exact ⟨this, this⟩
end Formalism.FourierDecayAlt.P.MAx2.R2
