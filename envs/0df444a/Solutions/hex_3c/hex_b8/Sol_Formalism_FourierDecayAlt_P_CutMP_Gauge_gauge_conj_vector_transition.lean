-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.gauge_conj_vector_transition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:01:02.57756+00:00
-- url     : https://prove2.me/submissions/5a04a96f-1393-45b4-a9b0-bc9247ef8dea

import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVTr
import Definitions.hex_9b.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVsTr
import Theorems.hex_ac.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_vabs_ind
import Theorems.hex_e1.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_sitesCommonSpace_v0_eq_Vp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge
open VLem
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge
theorem _root_.solution : GVsTr := by
  intro Wp Wq _ _ _ _ _ _ P Bs hpl hk e he Dc Φ hΦ Y a
  have h := vabs_ind hpl hk he Y P.r le_rfl Dc Φ hΦ
  rw [sitesCommonSpace_v0_eq_Vp]
  fin_cases a
  · exact ⟨h.1.1, fun ρ => congrFun h.1.2 ρ⟩
  · exact ⟨h.2.1, fun ρ => congrFun h.2.2 ρ⟩
end Formalism.FourierDecayAlt.P.CutMP.Gauge
