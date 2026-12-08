-- Prove2me | solution 3 for Formalism.IndefR.Lift.iota_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:58:53.413843+00:00
-- url     : https://prove2.me/submissions/bf886c6f-8897-4066-aea8-f942ca870b96

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.IndefR Formalism.IndefR.Lift
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
theorem solution (dn : M →ₗ[ℂ] N) (V0 : Submodule ℂ M) (x : V0) :
    iota dn V0 (Submodule.Quotient.mk x) = dn x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold iota; try unfold Submodule.Quotient.mk; first | rfl | ring | abel | norm_num | simp_all | grind)
