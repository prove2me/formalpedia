-- Prove2me | solution 1 for PI.OrbJet.AO.rename_psubst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:04:59.721051+00:00
-- url     : https://prove2.me/submissions/a4c685f4-5ae4-407b-a46b-b7d4543dac8a

import Definitions.hex_76.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_LogInv
import Definitions.hex_6f.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ProdMonomialOne
import Theorems.hex_bf.hex_d9.Thm_P2M_PI_OrbJet_AO_rename_subst__15b54e497d38

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet PI.OrbJet.AO
open MvPowerSeries
variable {p : ℕ} [Fact p.Prime]
variable {σ τ υ : Type*}
namespace PI.OrbJet.AO
theorem _root_.solution (e : σ ↪ τ) {g : MvPowerSeries σ ℂ_[p]} (hg : PowerSeries.HasSubst g)
    (f : PowerSeries ℂ_[p]) :
    rename e (PowerSeries.subst g f) = PowerSeries.subst (rename e g) f := by
  rw [PowerSeries.subst, rename_subst' e hg.const]
  rfl
end PI.OrbJet.AO
