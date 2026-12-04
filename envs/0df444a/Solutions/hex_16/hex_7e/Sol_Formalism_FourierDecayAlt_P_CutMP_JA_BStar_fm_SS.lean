-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.fm_SS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:25:09.506825+00:00
-- url     : https://prove2.me/submissions/e70236d9-790c-44d0-bb55-f926cd936d76

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_be.hex_36.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_fe_zero
import Theorems.hex_44.hex_18.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_fe_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
variable {P} {L : LevelData (A P (DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
theorem _root_.solution (i : ℕ) : FM P (SS P (DQ P) i) := by
  intro π π'
  simp only [SS, Matrix.of_apply]
  split_ifs
  · exact fe_alg P _
  · exact fe_zero P
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
