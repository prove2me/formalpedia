-- Prove2me | solution 1 for CompanionTheory.D.Upq.QuotSetU.modFun_UW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:20:54.573273+00:00
-- url     : https://prove2.me/submissions/3ead16c4-2fe7-432d-823d-055e5fe822d2

import Mathlib
import Definitions.hex_ee.hex_4b.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_NContract
import Definitions.hex_d7.hex_34.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_StabilizerModularFunctionTrivial
import Theorems.hex_ae.hex_81.Thm_CompanionTheory_D_Upq_QuotSetU_pow_mem_UW
import Theorems.hex_e9.hex_cb.Thm_CompanionTheory_D_Upq_QuotSetU_modFun_eq_one_of_bdd
import Theorems.hex_b0.hex_12.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_inv_mem_UW
import Theorems.hex_db.hex_a2.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_uw_sub_S
import Theorems.hex_e0.hex_8d.Thm_PI_QuotSetU_UnitaryGroupMassFormula_unitary_weyl_compact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.QuotSetU
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula PI.QuotSetU.UnitaryGroupMassFormula.SW
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ}
local notation "𝕄" => Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ
variable {D : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → ℝ}
  (hD : UnitaryGroupMassFormula.ModProps (Sset k r z) D)
include hD
namespace CompanionTheory.D.Upq.QuotSetU
theorem _root_.solution (hz : inWb k r z) (hT : 0 < Tz k r z) {h : 𝕄} (hh : h ∈ UWset k r z) :
    D h = 1 := by
  obtain ⟨M, hM⟩ := hD.2.2.2 (UWset k r z) (fun x hx => SW.uw_sub_S hx) (unitary_weyl_compact k r z hz hT)
  exact modFun_eq_one_of_bdd hD (SW.uw_sub_S hh) (SW.uw_sub_S (inv_mem_UW hh))
    ⟨M, fun p => hM _ (pow_mem_UW hh p)⟩ ⟨M, fun p => hM _ (pow_mem_UW (inv_mem_UW hh) p)⟩
end CompanionTheory.D.Upq.QuotSetU
