-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx2.partialDerivBar_commute_nabs
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T20:47:50.654804+00:00
-- url     : https://prove2.me/submissions/26a582fe-ef85-427d-adec-67089fc65009

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Theorems.hex_3c.hex_f0.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_mul
import Theorems.hex_75.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx2_smul_fnP
import Theorems.hex_d1.hex_ad.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_zero
import Theorems.hex_b1.hex_0d.Thm_Formalism_FourierDecayAlt_P_Mx2_zeta_free_of_variable
import Theorems.hex_e2.hex_0a.Thm_Formalism_FourierDecayAlt_P_Mx2_zf_zb
import Theorems.hex_93.hex_23.Thm_Formalism_FourierDecayAlt_P_Mx2_zf_zi
import Theorems.hex_77.hex_df.Thm_Formalism_FourierDecayAlt_P_Mx2_zf_zbi
import Theorems.hex_0a.hex_b8.Thm_Formalism_FourierDecayAlt_P_Mx2_zf_ggi
import Theorems.hex_cb.hex_4b.Thm_Formalism_FourierDecayAlt_P_Mx2_zf_mul
import Theorems.hex_87.hex_31.Thm_Formalism_FourierDecayAlt_P_Mx2_zf_smul
import Theorems.hex_d6.hex_f9.Thm_Formalism_FourierDecayAlt_P_Mx2_partialDerivBar_mul_fn
import Theorems.hex_fd.hex_9c.Thm_Formalism_FourierDecayAlt_P_Mx2_comm_eu
import Theorems.hex_b1.hex_36.Thm_Formalism_FourierDecayAlt_P_Mx2_mk_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx2
variable {r : ℕ}
namespace Formalism.FourierDecayAlt.P.Mx2
theorem _root_.solution (l : Fin r) (a TT : ℝ) : pbP l * nabsE a TT = nabsE a TT * pbP l := by
  unfold nabsE
  rw [zP, ggiP, multiplierPair_mul, smul_fnP, mul_add, add_mul, partialDerivBar_mul_fn,
    ((zf_smul _ (zf_mul zeta_free_of_variable (zf_ggi TT))) l).2, ((zf_smul _ (zf_mul zf_zb (zf_ggi TT))) l).1, multiplierPair_zero, add_zero,
    mul_neg, neg_mul]
  congr 2
  apply mk_comm
  · exact comm_eu _ _ _ (zf_zbi l).2
  · rw [neg_mul_neg, neg_mul_neg]; exact comm_eu _ _ _ (zf_zi l).1
end Formalism.FourierDecayAlt.P.Mx2
