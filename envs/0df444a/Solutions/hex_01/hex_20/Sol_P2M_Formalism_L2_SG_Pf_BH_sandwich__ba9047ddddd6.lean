-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_BH_sandwich__ba9047ddddd6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:14:11.633226+00:00
-- url     : https://prove2.me/submissions/1a1e3e5b-2e55-45c8-b9dc-8ecf083f159b

import Definitions.hex_03.hex_d3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SwSandwichOf
import Definitions.hex_d8.hex_19.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SwGaussUniq
import Definitions.hex_da.hex_b7.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SwPhiForm
import Definitions.hex_db.hex_a3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SwBigCellG
import Definitions.hex_1e.hex_66.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SwPhiDeriv
import Definitions.hex_8b.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHR
import Definitions.hex_be.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLIso
import Definitions.hex_a9.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHDim
import Definitions.hex_5e.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstSandwich
import Theorems.hex_39.hex_f8.Thm_Formalism_L2_SG_Pf_BH_Sw_lIso
import Theorems.hex_dc.hex_79.Thm_Formalism_L2_SG_Pf_BH_Sw_w0Sq
import Theorems.hex_dc.hex_e6.Thm_P2M_Formalism_L2_SG_Pf_BH_Sw_lieG__52fe99388247
import Theorems.hex_c1.hex_bc.Thm_P2M_Formalism_L2_SG_Pf_BH_Sw_lieWb__6a3b17967814
import Theorems.hex_30.hex_d5.Thm_P2M_phi_form__7b939bde157d
import Theorems.hex_ca.hex_46.Thm_big_cell_g
import Theorems.hex_79.hex_21.Thm_gauss_sum_unique
import Theorems.hex_20.hex_08.Thm_phiDeriv_of
import Theorems.hex_4d.hex_59.Thm_sandwich_of_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH
namespace Formalism.L2.SG.Pf.BH
theorem _root_.solution : Sandwich := by
  refine sandwich_of_chart Sw.lieG' Sw.lieWb' gauss_sum_unique phi_form' big_cell_g
    (phiDeriv_of Sw.w0Sq) Sw.lIso Sw.w0Sq ?_ ?_
  · unfold PI.SwSand.LieEN
    intros
    exact Formalism.MainNotions.BridgeCSB.lieE_N
  · intros
    apply Formalism.MainNotions.BridgeCSB.exp_mem_N
end Formalism.L2.SG.Pf.BH
