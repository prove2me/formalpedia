-- Prove2me | solution 3 for PI.WittUnramWork.sHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:21.875483+00:00
-- url     : https://prove2.me/submissions/3db70d5b-d300-4803-b182-91f2dc3b9b39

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold sHom; try unfold sFun; first | rfl | simp_all | ring | omega | grind | aesop)
