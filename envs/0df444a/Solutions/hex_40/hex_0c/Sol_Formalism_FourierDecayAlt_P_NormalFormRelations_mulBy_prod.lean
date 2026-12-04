-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.mulBy_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:15:22.776373+00:00
-- url     : https://prove2.me/submissions/416929b5-7496-43e1-a3fa-12d2e5527f07

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Theorems.hex_6a.hex_17.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_MulBy_mul
import Theorems.hex_13.hex_cf.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mulBy_one
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod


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
theorem _root_.solution {ι : Type} (a : ι → MA.A P (MA.DQ P)) (φ : ι → MA.Qp P.r P.TT → ℂ) (h : ∀ i, MulBy (a i) (φ i))
    (l : List ι) : MulBy (l.map a).prod fun q => (l.map fun i => φ i q).prod := by
  induction l with
  | nil => simpa using mulBy_one
  | cons i l ih => simpa only [List.map_cons, List.prod_cons] using (h i).mul ih
end Formalism.FourierDecayAlt.P.NormalFormRelations
