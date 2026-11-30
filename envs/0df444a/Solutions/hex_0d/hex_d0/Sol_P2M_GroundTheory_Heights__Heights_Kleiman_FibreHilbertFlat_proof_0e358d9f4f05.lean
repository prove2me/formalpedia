-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_FibreHilbertFlat_proof_0e358d9f4f05
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:36.752245+00:00
-- url     : https://prove2.me/submissions/8f819cbe-5d4c-46f1-a6f6-7cbcd764188d

import Mathlib
import Definitions.hex_f1.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsFibreHilbertFlat
import Definitions.hex_bd.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsFibreSectionsFlat
import Definitions.hex_35.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExtendTwist
import Definitions.hex_44.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PFibreHilbertFlat
import Theorems.hex_c1.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_interSum_single_eq_2e6b3b16db8c
import Theorems.hex_d6.hex_19.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SubSystem_extend_twistSys_b6dc4fb6663d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u w
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace FibreHilbertFlat
theorem _root_.solution (h : FibreSectionsFlat.Statement.{u, w}) : FibreHilbertFlat.Statement.{u, w} := by
  intro S _ _ F _ _ _ Ω _ _ _ _ N x M 𝔪 h𝔪 qq hq hconst hsub
  have hM := h S F Ω N x M 𝔪 h𝔪 qq hq hconst 1 hsub
  have hO := h S F Ω N x (twistBundle S x 0) 𝔪 h𝔪 qq hq hconst 1 hsub
  filter_upwards [hM, hO] with c eM eO
  have hO0 : (twistBundle S x 0).toSubSystem = twistSys S x 0 := rfl
  rw [hO0, SubSystem.extend_twistSys, twistSys_zero_twist, twistSys_zero_twist] at eO
  rw [interSum_single_eq, interSum_single_eq, eM, eO]
end FibreHilbertFlat
end GroundTheory.Heights₂.Heights.Kleiman
