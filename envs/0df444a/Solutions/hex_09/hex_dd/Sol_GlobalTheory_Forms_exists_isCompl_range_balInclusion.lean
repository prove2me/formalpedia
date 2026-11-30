-- Prove2me | solution 1 for GlobalTheory.Forms.exists_isCompl_range_balInclusion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:10:05.768319+00:00
-- url     : https://prove2.me/submissions/de9f7af0-c5b5-4fa7-83a5-cea7a7a42ae4

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear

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
variable (O Y)
namespace GlobalTheory.Forms
theorem _root_.solution [Module.Finite ℤ Y] [Module.Free ℤ Y] :
    ∃ Q : Submodule ℤ (SymLattice Y), IsCompl (LinearMap.range (balInclusion O Y)) Q := by
  have : Module.Free ℤ (SymLattice Y ⧸ LinearMap.range (balInclusion O Y)) :=
    Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (LinearMap.range (balInclusion O Y)).mkQ LinearMap.id (Submodule.mkQ_surjective _)
  refine ⟨LinearMap.range s, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x hx ⟨q, rfl⟩
    have h1 : q = 0 := by
      rw [← (Submodule.Quotient.mk_eq_zero _).2 hx]
      exact (congr($hs q)).symm
    rw [h1, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    refine Submodule.mem_sup.2 ⟨x - s (Submodule.Quotient.mk x), ?_, _, ⟨_, rfl⟩,
      sub_add_cancel _ _⟩
    rw [← Submodule.Quotient.eq]
    exact (congr($hs (Submodule.Quotient.mk x))).symm
end GlobalTheory.Forms
