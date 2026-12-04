-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NormalFormRelations.model_star_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:06:20.875731+00:00
-- url     : https://prove2.me/submissions/e22bc434-6d81-4caf-9e48-09ac6e2c0c27

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Theorems.hex_6a.hex_ba.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_star_prod_comm
import Theorems.hex_f8.hex_77.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_model_star_c
import Theorems.hex_8a.hex_9f.Thm_Formalism_FourierDecayAlt_P_RuleGD_fc
import Theorems.hex_77.hex_e7.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cb
import Theorems.hex_b2.hex_07.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cbi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (MA.A P (MA.DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (hM : MA.IsModelLevel P (MA.DQ P) L) : star L.Dr = L.Drb ∧ star L.Dri = L.Drbi := by
  constructor
  · rw [LevelData.Dr, LevelData.Drb, List.ofFn_eq_map, List.ofFn_eq_map]
    exact star_prod_comm _ _ (fun l => (model_star_c hM l).2.1) (fun i j => fc L (m_cb L i) (m_cb L j)) _
  · rw [LevelData.Dri, LevelData.Drbi, List.ofFn_eq_map, List.ofFn_eq_map]
    exact star_prod_comm _ _ (fun l => (model_star_c hM l).2.2) (fun i j => fc L (m_cbi L i) (m_cbi L j)) _
end Formalism.FourierDecayAlt.P.NormalFormRelations
