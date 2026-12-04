-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.capelli_transition_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:38:15.848928+00:00
-- url     : https://prove2.me/submissions/e59b8d83-145c-49ef-ae41-caf836a71460

import Definitions.hex_a8.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapA
import Definitions.hex_be.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRModelV
import Definitions.hex_b1.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRDrTr
import Definitions.hex_e4.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAVTr
import Theorems.hex_92.hex_df.Thm_Formalism_FourierDecayAlt_P_CutMP_capa_tvprod
import Theorems.hex_1c.hex_69.Thm_Formalism_FourierDecayAlt_P_CutMP_capa_vab_ind
import Theorems.hex_67.hex_bf.Thm_Formalism_FourierDecayAlt_P_CutMP_capa_vabm_ind
import Theorems.hex_e1.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_sitesCommonSpace_v0_eq_Vp
import Theorems.hex_7a.hex_20.Thm_Formalism_FourierDecayAlt_P_CutMP_site_vector_eq_tensor_product
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Gauge Gauge.VLem
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution : JDAVTr := by
  intro Wp Wq _ _ _ _ _ _ P Bs hpl hk e he L hL Dc Φ hΦ y
  have hA := (capa_vab_ind hpl hk he y P.r le_rfl Dc Φ hΦ).1
  have hAv := (capa_vabm_ind hpl hk he L hL y P.r le_rfl Dc Φ hΦ).1
  refine ⟨⟨hA.1, ?_⟩, ⟨hAv.1, ?_⟩⟩
  · rw [hA.2, R.LevelData.Ar, ← site_vector_eq_tensor_product P L hL y 0, sitesCommonSpace_v0_eq_Vp]
  · rw [hAv.2, R.LevelData.Avr, capa_tvprod]
end Formalism.FourierDecayAlt.P.CutMP
