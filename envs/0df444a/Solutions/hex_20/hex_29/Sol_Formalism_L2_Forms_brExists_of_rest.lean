-- Prove2me | solution 1 for Formalism.L2.Forms.brExists_of_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:09:05.404962+00:00
-- url     : https://prove2.me/submissions/af34e4ec-f8a6-43a4-a403-4241b3b705c9

import Definitions.hex_f7.hex_e4.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrRow
import Definitions.hex_11.hex_8c.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrCl
import Theorems.hex_0b.hex_d9.Thm_Formalism_L2_Forms_coM_mem_of
import Theorems.hex_37.hex_09.Thm_Formalism_L2_Forms_coP_mem_of_isUnit_det
import Theorems.hex_c9.hex_22.Thm_Formalism_L2_Forms_coP_inj_of_isUnit_det
import Theorems.hex_bb.hex_03.Thm_Formalism_L2_Forms_coM_inj_of
import Theorems.hex_6e.hex_28.Thm_Formalism_L2_Forms_brExists_of_tied


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Matrix
variable {D : D7} {u : D.what₂.Word}
variable (Tf : FormsTied D u)
  (B : D.what₂.places.Pl → (D.fm u).clsP → Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) D.host.E)
  (hB : ∀ w c, IsUnit (B w c).det)
include hB
namespace Formalism.L2.Forms
theorem _root_.solution (hL : LowerLevelCompatible Tf)
    (gP : D.what₂.places.Pl → (D.fm u).clsP → D.what₂.Tau → GL (Fin (D.R.N D.R.m - 1)) ℂ) (h : PendRest Tf B gP) :
    ∃ P : Pend D u, ArchimedeanSignatureMatching P :=
  brExists_of_tied Tf hL B gP
    { coM_mem := coM_mem_of Tf B hB, coM_inj := coM_inj_of Tf B hB, coP_mem := coP_mem_of_isUnit_det Tf B hB,
      coP_inj := coP_inj_of_isUnit_det Tf B hB, exP := h.exP, lat_co := h.lat_co, pt_co := h.pt_co, ipV_co := h.ipV_co,
      re_petersson_self_eq_sum_coord := h.re_petersson_self_eq_sum_coord }
end Formalism.L2.Forms
