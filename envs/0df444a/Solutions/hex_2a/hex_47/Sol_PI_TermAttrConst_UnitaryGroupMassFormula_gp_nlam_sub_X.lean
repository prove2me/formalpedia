-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.gp_nlam_sub_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:33:04.905212+00:00
-- url     : https://prove2.me/submissions/ed61b57e-d4cd-47ec-ae7c-5049eda3352b

import Mathlib
import Definitions.hex_ba.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixLeU
import Definitions.hex_2e.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixMapLoc
import Theorems.hex_df.hex_bb.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_Xflag_le_X
import Theorems.hex_41.hex_d5.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_e_mem_Xflag
import Theorems.hex_dc.hex_db.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_frame_castSucc
import Theorems.hex_e6.hex_bb.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_frame_last
import Theorems.hex_c3.hex_bc.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_z_mem_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
set_option linter.style.haveILetI false
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
  IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  {Λ : Submodule (𝓞 E) S.V}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution {F' : LFlag S r T'} {m : S.V ≃ₗ[E] S.V} (hm : m ∈ NLam Λ F') (b : Fin (r + 1)) :
    m (frame F' b) - frame F' b ∈ Xsp F' := by
  induction b using Fin.lastCases with
  | last =>
    rw [frame_last]
    exact hm.2.2 _ (z_mem_orth F')
  | cast i =>
    rw [frame_castSucc]
    exact Xflag_le_X F' i.1 (hm.2.1 i.1 _ (e_mem_Xflag F' i))
end PI.TermAttrConst.UnitaryGroupMassFormula
