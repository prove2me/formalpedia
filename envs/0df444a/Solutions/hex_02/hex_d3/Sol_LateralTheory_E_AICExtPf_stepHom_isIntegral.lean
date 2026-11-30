-- Prove2me | solution 1 for LateralTheory.E.AICExtPf.stepHom_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:45.619432+00:00
-- url     : https://prove2.me/submissions/76189bc1-d89c-47a2-a64d-14088d74daa2

import Mathlib
import Definitions.hex_14.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_AdjoinRootExtension_AdjoinRootOfInjective
import Theorems.hex_2b.hex_9b.Thm_LateralTheory_E_AICExtPf_step_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.AICExtPf
universe u
variable (R : Type u) [CommRing R]
namespace LateralTheory.E.AICExtPf
theorem _root_.solution : (stepHom R).IsIntegral := by
  intro z
  change IsIntegral R z
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction q using MvPolynomial.induction_on with
  | C a => exact isIntegral_algebraMap
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | mul_X a p ha =>
    rw [map_mul]
    refine ha.mul ⟨p.1, p.2.1, ?_⟩
    rw [← eval_map]
    exact step_root R p
end LateralTheory.E.AICExtPf
