-- Prove2me | solution 1 for GlobalTheory.QCoh.support_eq_empty_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:14:17.76876+00:00
-- url     : https://prove2.me/submissions/c2c65751-9720-4d4e-bb39-2ca5e2f5592f

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Theorems.hex_bf.hex_31.Thm_GlobalTheory_QCoh_notMem_support_iff
import Theorems.hex_36.hex_54.Thm_GlobalTheory_QCoh_section_eq_zero_of_germ
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct IsLocalRing
universe u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X : Scheme.{u}} {F G H : X.Modules} {U V : X.Opens}
namespace GlobalTheory.QCoh
theorem _root_.solution : support F = ∅ ↔ IsZero F := by
  constructor
  · intro h
    rw [IsZero.iff_id_eq_zero]
    ext U s
    refine section_eq_zero_of_germ (F := F) s fun x hx ↦ ?_
    have := notMem_support_iff.1 (Set.eq_empty_iff_forall_notMem.1 h x)
    exact Subsingleton.elim _ _
  · intro h
    refine Set.eq_empty_iff_forall_notMem.2 fun x ↦ notMem_support_iff.2 ?_
    have := stalkLinear_id F x
    rw [(IsZero.iff_id_eq_zero F).1 h, stalkLinear_zero] at this
    exact subsingleton_of_forall_eq 0 fun t ↦ congr($this t).symm
end GlobalTheory.QCoh
