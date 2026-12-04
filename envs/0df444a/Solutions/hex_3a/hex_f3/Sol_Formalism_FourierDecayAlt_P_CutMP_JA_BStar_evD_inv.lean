-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.evD_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:07:24.203719+00:00
-- url     : https://prove2.me/submissions/41da6ba9-9f41-475e-9ece-2c5162ade17e

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_ad.hex_54.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_ne
import Theorems.hex_51.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inv_val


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
theorem _root_.solution (hTT : 0 ≤ P.TT) (v : M.Var P.r) (q : Qp P.r P.TT) :
    evD P q ((DQ P).inv ((DQ P).x v)) = (coordE v q.1)⁻¹ :=
  inv_val _ (fun q => coordE_ne q.2 hTT v) q
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
