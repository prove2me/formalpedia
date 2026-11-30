-- Prove2me | solution 1 for PI.OrbJet.OrbW.orbitRestriction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:55:41.59403+00:00
-- url     : https://prove2.me/submissions/2a3661cc-d1a7-471c-8944-cda2407ac9cd

import Definitions.hex_40.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_RestrictedJetEquation
import Definitions.hex_60.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_OrbitRestriction
import Theorems.hex_ff.hex_23.Thm_PI_OrbJet_OrbW_constant_coeff_zero_of_vanishing_alt
import Theorems.hex_ba.hex_bc.Thm_PI_OrbJet_OrbW_restricted_jet_equation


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
namespace PI.OrbJet.OrbW
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (E : PI.OrbJet.Ent D), PI.OrbJet.OrbitRestriction E := by
  intro D E
  unfold PI.OrbJet.OrbitRestriction
  intro p _ h u i R hR ep sg be hbe Th hB r hr
  obtain ⟨U, hU, hEq⟩ := hB
  obtain ⟨-, -, hb⟩ := hbe
  haveI : NeZero (nP D p) := ⟨by have := h.two; omega⟩

  have hcc : ∀ r ∈ R, MvPowerSeries.constantCoeff (be r) = 0 := fun r hr =>
    constant_coeff_zero_of_vanishing_alt p (nP D p) (be r) (hb r hr).2.2.1
  have key := restricted_jet_equation D p R hR ep sg be hcc Th U hEq hr
  unfold PI.OrbJet.OrbitThetaExpansion
  refine ⟨_, ?_, key⟩
  intro m
  exact hU _
end PI.OrbJet.OrbW
