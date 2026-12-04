-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.gM_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:53:24.835475+00:00
-- url     : https://prove2.me/submissions/2d432924-ffb7-4cc1-9023-e8b7e8a6917a

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_0f.hex_3c.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_bT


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
theorem _root_.solution (hM : MA.IsModelLevel P (MA.DQ P) L) (l0 : ℕ) {S : Type} [Fintype S] [DecidableEq S]
    (w : List (Letter ℂ S)) (e : Ix S) :
    gM P l0 L w e = ((ofWord L (MA.startM P (MA.DQ P) l0) w).F * TL.bTA L w) e e1 := by
  have e1 : TL.bTA L w = ((MA.sites P (MA.DQ P)).map fun σ => bT σ w).prod := by
    rw [TL.bTA, hM.1, hM.2.2.1, hM.2.2.2.1]
    simp [MA.sites, List.ofFn_eq_map, List.map_reverse, Function.comp_def, MA.siteA]
  rw [e1, Matrix.mul_apply]
  rfl
end Formalism.FourierDecayAlt.P.NormalFormRelations
