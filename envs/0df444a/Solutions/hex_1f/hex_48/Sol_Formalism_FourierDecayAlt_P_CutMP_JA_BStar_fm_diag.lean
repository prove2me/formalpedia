-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.fm_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:05:42.201985+00:00
-- url     : https://prove2.me/submissions/bcc3b3c6-034a-4d16-8574-544755ceb2eb

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_be.hex_36.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_fe_zero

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
theorem _root_.solution (d : M.Ty P → (DQ P).Pr) (hd : ∀ π, FE P (d π)) : FM P (Matrix.diagonal d) := by
  intro π π'
  by_cases h : π = π'
  · subst h; rw [Matrix.diagonal_apply_eq]; exact hd π
  · rw [Matrix.diagonal_apply_ne _ h]; exact fe_zero P
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
