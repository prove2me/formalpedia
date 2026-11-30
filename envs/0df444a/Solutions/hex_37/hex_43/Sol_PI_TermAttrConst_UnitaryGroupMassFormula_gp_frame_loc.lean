-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.gp_frame_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:43:35.521564+00:00
-- url     : https://prove2.me/submissions/481cada3-c37e-46f2-ba96-98268e4078a9

import Mathlib
import Definitions.hex_ba.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixLeU
import Definitions.hex_2e.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixMapLoc
import Theorems.hex_20.hex_95.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_e_mem
import Theorems.hex_dc.hex_db.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_frame_castSucc
import Theorems.hex_e6.hex_bb.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_frame_last
import Theorems.hex_4e.hex_5e.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_le_locP
import Theorems.hex_8d.hex_67.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_locP_mono
import Theorems.hex_e0.hex_90.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_mem_XLam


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
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (g : ℕ) {F' : LFlag S r T'} (hl : IsLift Λ F')
    (hc : IsFixedConv Λ g F') (hP : (g : 𝓞 E) ∈ P.asIdeal) (b : Fin (r + 1)) :
    (haveI := P.isPrime; frame F' b ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal Λ) := by
  haveI := P.isPrime
  induction b using Fin.lastCases with
  | last =>
    rw [frame_last]
    exact gp_le_locP _ _ hl.1
  | cast i =>
    rw [frame_castSucc]
    refine locP_mono _ (fun v hv => (mem_XLam.1 hv).1) (gp_e_mem P g hc hP i)
end PI.TermAttrConst.UnitaryGroupMassFormula
