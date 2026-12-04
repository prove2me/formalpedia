-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.cjD_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:48:41.42841+00:00
-- url     : https://prove2.me/submissions/3ed4bbe3-55bd-4adf-8577-1f670bc35233

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_2b.hex_96.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_evD_cjD
import Theorems.hex_2d.hex_4b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_extD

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
theorem _root_.solution : cjD P 1 = 1 := extD P fun q => by rw [evD_cjD, map_one, map_one]
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
