-- Prove2me | solution 1 for GlobalTheory.Forms.pullback_mem_balForms_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:03:38.269514+00:00
-- url     : https://prove2.me/submissions/49833519-7270-4aad-9bf6-287b61c25cf5

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Theorems.hex_9d.hex_ff.Thm_GlobalTheory_Forms_pullback_mem_symForms_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {S : Type*} [Semiring S] (O : Type*) [CommRing O] [StarRing O] {Y Y' : Type*} [AddCommGroup Y] [Module O Y]
  [AddCommGroup Y'] [Module O Y'] {A : Type*} [AddCommGroup A]
variable {O}
variable [Module S A]
namespace GlobalTheory.Forms
theorem _root_.solution {f : Y →ₗ[O] Y'} (hf : Function.Surjective f) {b : Bil Y' A} :
    pullback S A (f.restrictScalars ℤ) b ∈ balForms S O Y A ↔ b ∈ balForms S O Y' A := by
  refine ⟨fun h => ⟨(pullback_mem_symForms_iff (f := f.restrictScalars ℤ) hf).1 h.1,
    fun a y y' => ?_⟩, pullback_mem_balForms f⟩
  obtain ⟨y, rfl⟩ := hf y
  obtain ⟨y', rfl⟩ := hf y'
  rw [← f.map_smul, ← f.map_smul]
  exact h.2 a y y'
end GlobalTheory.Forms
