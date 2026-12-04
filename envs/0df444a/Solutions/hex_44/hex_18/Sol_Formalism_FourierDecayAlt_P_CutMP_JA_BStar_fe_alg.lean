-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.fe_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:15:24.446552+00:00
-- url     : https://prove2.me/submissions/d1ad0812-35c9-4061-9862-46224f65630e

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_c3.hex_7b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_evD_alg
import Theorems.hex_bd.hex_ab.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD_alg
import Theorems.hex_da.hex_82.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_algebraMap_eq_multiplierPair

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
theorem _root_.solution (c : ℂ) : FE P (algebraMap ℂ (DQ P).Pr c) :=
  ⟨algebraMap ℂ (DQ P).R c, ‖c‖, by rw [cjD_alg, algebraMap_eq_multiplierPair], fun q => by rw [evD_alg]⟩
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
