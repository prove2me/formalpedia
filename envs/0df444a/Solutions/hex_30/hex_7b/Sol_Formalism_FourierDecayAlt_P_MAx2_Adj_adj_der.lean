-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Adj.adj_der
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:32:15.476087+00:00
-- url     : https://prove2.me/submissions/839d101d-45b7-4d00-9384-97d7305ae48e

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_22.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_inner_eq_integral_alt
import Theorems.hex_50.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_cj_mul
import Theorems.hex_11.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_cj_mul
import Theorems.hex_dd.hex_c6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_inner_eq_integral_alt
import Theorems.hex_4a.hex_51.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_cj_mul
import Theorems.hex_3f.hex_5a.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_test_mul_left
import Theorems.hex_85.hex_52.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_test_mul_right
import Theorems.hex_10.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_test_neg
import Theorems.hex_dd.hex_00.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_test_euler
import Theorems.hex_7a.hex_e4.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inner_eq_integral_alt
import Theorems.hex_b4.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_IE_add
import Theorems.hex_f8.hex_01.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inner_neg_right_alt
import Theorems.hex_25.hex_e1.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_ev_cj
import Theorems.hex_20.hex_d1.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_IE_inv_euler
import Theorems.hex_5a.hex_7a.Thm_Formalism_FourierDecayAlt_P_analytic_leibniz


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
theorem _root_.solution (hTT : 0 ≤ TT) {v w : M.Var r} (hb : Bar v w) (m mb κ : SmQ r TT)
    (hm : cj mb = m) (hκ : m * d0Q = Ring.inverse (coordQ v) * κ) (hκ0 : eulerQ v κ = 0)
    (a : (anQ r TT).Pr) (h1 : ∀ f, a.1 f = m * eulerQ v f) (h2 : ∀ g, a.2.unop g = -(mb * eulerQ w g)) :
    IsAdj a := by
  refine ⟨fun f hf => ?_, fun g hg => ?_, fun f hf g hg => ?_⟩
  · exact (congrArg (fun t : SmQ r TT => t ∈ Test r TT) (h1 f)).mpr (test_mul_left m (test_euler v hf))
  · exact (congrArg (fun t : SmQ r TT => t ∈ Test r TT) (h2 g)).mpr
      (test_neg (test_mul_left mb (test_euler w hg)))
  · have main : ip0 (m * eulerQ v f) g = ip0 f (-(mb * eulerQ w g)) := by
      rw [inner_neg_right_alt, eq_neg_iff_add_eq_zero, inner_eq_integral_alt, inner_eq_integral_alt,
        ← IE_add (test_mul_right (test_mul_right (test_mul_left m (test_euler v hf)) _) _)
          (test_mul_right (test_mul_right hf _) _)]
      have key : m * eulerQ v f * cj g * d0Q + f * cj (mb * eulerQ w g) * d0Q =
          Ring.inverse (coordQ v) * eulerQ v (f * cj g * κ) := by
        rw [cj_mul, hm, ← ev_cj hb, Formalism.FourierDecayAlt.P.analytic_leibniz r TT v (f * cj g) κ, hκ0,
          Formalism.FourierDecayAlt.P.analytic_leibniz r TT v f (cj g)]
        linear_combination (eulerQ v f * cj g + f * eulerQ v (cj g)) * hκ
      rw [key]
      exact IE_inv_euler hTT v (test_mul_right (test_mul_right hf _) _)
    calc ip0 (a.1 f) g = ip0 (m * eulerQ v f) g := congrArg (fun t => ip0 t g) (h1 f)
      _ = ip0 f (-(mb * eulerQ w g)) := main
      _ = ip0 f (a.2.unop g) := (congrArg (fun t => ip0 f t) (h2 g)).symm
end Formalism.FourierDecayAlt.P.MAx2.Adj
