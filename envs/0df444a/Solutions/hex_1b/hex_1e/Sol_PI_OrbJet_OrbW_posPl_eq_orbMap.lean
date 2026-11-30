-- Prove2me | solution 1 for PI.OrbJet.OrbW.posPl_eq_orbMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:37:47.038954+00:00
-- url     : https://prove2.me/submissions/94069bae-a6e4-4e65-a73c-2b73a26d4bf0

import Definitions.hex_e7.hex_53.Def_Formalism_PeriodIntegrals_OrbRestr
import Definitions.hex_52.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_OrbEmb
import Theorems.hex_f7.hex_73.Thm_Formalism_BasicNotions_posPl_mod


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
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet
namespace PI.OrbJet.OrbW
theorem _root_.solution (D : D7) (p : ℕ) (z : Pl D) (k : ℕ) :
    posPl D p z k = orbMap D p z (k : ZMod (nP D p)) := by
  show posPl D p z k = posPl D p z ((k : ZMod (nP D p)).val)
  rw [ZMod.val_natCast, posPl_mod]
end PI.OrbJet.OrbW
