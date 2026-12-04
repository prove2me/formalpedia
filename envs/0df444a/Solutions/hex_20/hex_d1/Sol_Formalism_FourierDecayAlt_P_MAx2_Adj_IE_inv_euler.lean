-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Adj.IE_inv_euler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:20:59.940137+00:00
-- url     : https://prove2.me/submissions/8c353a49-1445-4e3b-b92a-04a0e6e0ee4c

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_a5.hex_45.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_ext_out
import Theorems.hex_c1.hex_e2.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_test_zero_near
import Theorems.hex_73.hex_1a.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_wirt_zero_of_near
import Theorems.hex_b3.hex_8b.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_int_wirt_zero
import Theorems.hex_51.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inv_val
import Theorems.hex_e7.hex_51.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_unit_coord
import Theorems.hex_ad.hex_54.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_ne
import Theorems.hex_e7.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx1_An_eulerQ_apply
import Theorems.hex_86.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_ext_of_mem
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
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
theorem _root_.solution (hTT : 0 ≤ TT) (v : M.Var r) {Ψ : SmQ r TT} (hΨ : Ψ ∈ Test r TT) :
    IE (Ring.inverse (coordQ v) * eulerQ v Ψ) = 0 := by
  unfold IE
  rw [← int_wirt_zero v hΨ]
  congr 1; funext x
  by_cases hx : x ∈ Qset r TT
  · rw [ext_of_mem _ hx, Subalgebra.coe_mul, Pi.mul_apply, inv_val _ (unit_coord hTT v), eulerQ_apply]
    show (coordE v x)⁻¹ * (coordE v x * wirt v (ext (Ψ : Qp r TT → ℂ)) x) = _
    rw [← mul_assoc, inv_mul_cancel₀ (coordE_ne hx hTT v), one_mul]
  · rw [ext_out _ hx, wirt_zero_of_near v (test_zero_near fun h => hx (hΨ.2 h))]
end Formalism.FourierDecayAlt.P.MAx2.Adj
