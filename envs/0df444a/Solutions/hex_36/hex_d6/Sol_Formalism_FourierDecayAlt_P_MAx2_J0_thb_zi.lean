-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.J0.thb_zi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:51:26.113596+00:00
-- url     : https://prove2.me/submissions/76bec4f8-4fe1-41b9-a83a-849d14793302

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_71.hex_7e.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_laws
import Theorems.hex_a7.hex_e7.Thm_Formalism_FourierDecayAlt_P_MAx1_eci
import Theorems.hex_71.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_vz_ne
import Theorems.hex_35.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx1_vz_ne
import Theorems.hex_58.hex_80.Thm_Formalism_FourierDecayAlt_P_Mx2_eci
import Theorems.hex_de.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx2_vz_ne
import Theorems.hex_f7.hex_b3.Thm_Formalism_FourierDecayAlt_P_Mx4_eci
import Theorems.hex_ca.hex_e7.Thm_Formalism_FourierDecayAlt_P_Mx4_vz_ne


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.J0
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.J0
theorem _root_.solution (hτ : 0 ≤ τ) : thb (zi : S τ) = 0 := by
  have := Formalism.FourierDecayAlt.P.MAx1.eci (laws hτ) M.vzb M.vz; rwa [if_neg Formalism.FourierDecayAlt.P.MAx1.vz_ne.symm] at this
end Formalism.FourierDecayAlt.P.MAx2.J0
