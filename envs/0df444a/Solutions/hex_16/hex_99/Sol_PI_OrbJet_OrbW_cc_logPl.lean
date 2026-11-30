-- Prove2me | solution 1 for PI.OrbJet.OrbW.cc_logPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:30:23.61005+00:00
-- url     : https://prove2.me/submissions/603e8a74-3527-4bf0-ac50-676a37143a50

import Definitions.hex_e7.hex_53.Def_Formalism_PeriodIntegrals_OrbRestr
import Definitions.hex_b1.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_KillSubst
import Definitions.hex_52.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_OrbEmb
import Definitions.hex_50.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_ConstantCoeffZeroOfVanishing
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.OrbW
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbShared
variable {σ τ υ R : Type*} [CommRing R]
namespace PI.OrbJet.OrbW
theorem _root_.solution (D : D7) (p : ℕ) [Fact p.Prime] {β : Type} (v : Pl D × β) :
    constantCoeff (logPl D p v) = 0 := by
  show logPl D p v 0 = 0
  unfold logPl
  refine Finset.sum_eq_zero fun e _ => if_neg fun h => ?_
  exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (Finsupp.single_eq_zero.mp h.symm)
end PI.OrbJet.OrbW
