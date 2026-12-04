-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.fm_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:52:06.85321+00:00
-- url     : https://prove2.me/submissions/aef212e2-4ad3-42f6-a554-b8af3805bd48

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_1f.hex_48.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_fm_diag
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar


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
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
theorem _root_.solution (w : (DQ P).Pr) (hw : FE P w) : FM P (Matrix.scalar (M.Ty P) w) := by
  rw [Matrix.scalar_apply]; exact fm_diag P _ fun _ => hw
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
