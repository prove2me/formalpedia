-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Adj.ev_d0Q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:50:38.076214+00:00
-- url     : https://prove2.me/submissions/4811cf97-f61b-4e6c-844d-0d84aee43ac8

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_bd.hex_14.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_ev_inv_coord
import Theorems.hex_e3.hex_bf.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_ev_prod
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
theorem _root_.solution (hTT : 0 ≤ TT) (v : M.Var r) : eulerQ v (d0Q : SmQ r TT) =
    (∑ m, ((if v = M.vc m then (-1 : ℂ) else 0) + (if v = M.vcb m then (-1 : ℂ) else 0))) • d0Q := by
  unfold d0Q
  apply ev_prod hTT v
  intro m
  rw [Formalism.FourierDecayAlt.P.analytic_leibniz r TT v, ev_inv_coord hTT, ev_inv_coord hTT, add_smul, smul_mul_assoc,
    mul_smul_comm]
end Formalism.FourierDecayAlt.P.MAx2.Adj
