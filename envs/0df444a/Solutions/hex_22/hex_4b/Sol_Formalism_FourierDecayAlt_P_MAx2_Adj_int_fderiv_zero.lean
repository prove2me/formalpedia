-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Adj.int_fderiv_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:03:53.398217+00:00
-- url     : https://prove2.me/submissions/3cb82577-141e-449e-8a4b-6908c0a75d4b

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_18.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_test_contDiff
import Theorems.hex_c7.hex_f3.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_test_integrable
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.Adj
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.Adj
theorem _root_.solution {f : SmQ r TT} (hf : f ∈ Test r TT) (d : E r) :
    ∫ x, fderiv ℝ (ext (f : Qp r TT → ℂ)) x d = 0 := by
  have hF := test_contDiff hf
  have hdiff : Differentiable ℝ (ext (f : Qp r TT → ℂ)) := hF.differentiable (by simp [sm])
  have hcont : Continuous fun x => fderiv ℝ (ext (f : Qp r TT → ℂ)) x d :=
    (hF.continuous_fderiv (by simp [sm])).clm_apply continuous_const
  have hint : Integrable (fun x => fderiv ℝ (ext (f : Qp r TT → ℂ)) x d) :=
    hcont.integrable_of_hasCompactSupport (hf.1.fderiv_apply (𝕜 := ℝ) d)
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E r)))
    (f := fun _ : E r => (1 : ℂ)) (g := ext (f : Qp r TT → ℂ)) (v := d)
    (by simp) (by simpa using hint) (by simpa using test_integrable hf)
    (fun x _ => differentiableAt_const _) (fun x _ => hdiff x)
  simpa using key
end Formalism.FourierDecayAlt.P.MAx2.Adj
