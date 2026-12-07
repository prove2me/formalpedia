-- Prove2me | solution 2 for PI.WittUnramWork.sHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:36:44.430483+00:00
-- url     : https://prove2.me/submissions/286cc360-7de5-4eed-9664-367ab6ea0e2f

import Mathlib
import Definitions.hex_fe.hex_6b.Def_Formalism_PeriodIntegrals_WittUnram
import Definitions.hex_2e.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WittUnramified_GhostComponentG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WittUnramWork
open WittVector Finset
variable {p : ℕ} [hp : Fact p.Prime] {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
variable (p Qq) [Invertible (p : Qq)] (F : W →+* W)
variable (hF : ∀ x : W, ∃ y : W, F x = x ^ p + (p : W) * y)
include hF
theorem solution (hinj : Function.Injective (algebraMap W Qq)) (x : W) :
    sHom p Qq F hF hinj x = sFun p Qq F hF hinj x := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
