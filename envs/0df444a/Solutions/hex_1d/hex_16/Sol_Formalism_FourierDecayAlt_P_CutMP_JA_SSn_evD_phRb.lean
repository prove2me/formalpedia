-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.evD_phRb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:51:43.618162+00:00
-- url     : https://prove2.me/submissions/99186432-43fa-4dc9-afda-dc7327998412

import Definitions.hex_d0.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddOp
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_5b.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn
import Theorems.hex_56.hex_c5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_evD_inv_cb
import Theorems.hex_db.hex_ff.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_evaluation_of_coordinate_variable
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_3e.hex_51.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_coordE_vc
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open scoped ComplexConjugate Matrix
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn
theorem _root_.solution (q : Qp P.r P.TT) :
    evD P q (phRb P) = (∏ i, q.1.1 i) * ∏ i, (conj (q.1.1 i))⁻¹ := by
  unfold phRb
  rw [map_mul, map_prod, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [evaluation_of_coordinate_variable, Formalism.FourierDecayAlt.P.MAx2.Adj.coordE_vc]
  · exact Finset.prod_congr rfl fun i _ => evD_inv_cb P i q
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn
