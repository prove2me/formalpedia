-- Prove2me | solution 1 for PI.OrbJet.OrbW.orbit_of_backPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:21:56.199154+00:00
-- url     : https://prove2.me/submissions/8191ca8a-361c-49f5-beae-7e2394395b5a

import Definitions.hex_e7.hex_53.Def_Formalism_PeriodIntegrals_OrbRestr
import Definitions.hex_52.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_OrbEmb
import Theorems.hex_1b.hex_1e.Thm_PI_OrbJet_OrbW_posPl_eq_orbMap
import Theorems.hex_3c.hex_9d.Thm_Formalism_BasicNotions_posPl_add
import Theorems.hex_f7.hex_73.Thm_Formalism_BasicNotions_posPl_mod
import Theorems.hex_35.hex_d8.Thm_Formalism_BasicNotions_posPl_zero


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
theorem _root_.solution (D : D7) (p : ℕ) (z y : Pl D) (s : ZMod (nP D p)) (e : ℕ)
    (h : backPl D p y e = orbMap D p z s) : ∃ s', orbMap D p z s' = y := by
  refine ⟨s + e, ?_⟩
  have h3 : e * (nP D p - 1) + e = e * nP D p := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne (nP D p))
    rw [hk, Nat.succ_sub_one, Nat.mul_succ]
  have h1 : posPl D p (backPl D p y e) e = y := by
    unfold backPl
    rw [posPl_add, h3, ← posPl_mod, Nat.mul_mod_left, posPl_zero]
  have h2 : posPl D p (orbMap D p z s) e = orbMap D p z (s + e) := by
    show posPl D p (posPl D p z s.val) e = _
    rw [posPl_add, posPl_eq_orbMap]
    congr 1
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
  calc orbMap D p z (s + e) = posPl D p (orbMap D p z s) e := h2.symm
    _ = posPl D p (backPl D p y e) e := by rw [h]
    _ = y := h1
end PI.OrbJet.OrbW
