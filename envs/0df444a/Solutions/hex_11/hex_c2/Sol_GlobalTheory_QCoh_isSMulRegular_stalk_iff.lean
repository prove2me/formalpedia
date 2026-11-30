-- Prove2me | solution 1 for GlobalTheory.QCoh.isSMulRegular_stalk_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:21:39.228208+00:00
-- url     : https://prove2.me/submissions/6bb6c5c5-f2a4-4780-928c-fedb407abe4c

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Theorems.hex_d6.hex_a2.Thm_GlobalTheory_QCoh_mem_assPoints_iff_exists
import Theorems.hex_14.hex_9d.Thm_GlobalTheory_QCoh_isSMulRegular_sections_iff
import Theorems.hex_d3.hex_86.Thm_GlobalTheory_QCoh_isLocalizedModule_germLinear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct IsLocalRing
universe u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X : Scheme.{u}} {F G H : X.Modules} {U V : X.Opens}
variable [IsLocallyNoetherian X]
namespace GlobalTheory.QCoh
theorem _root_.solution [F.IsQuasicoherent] (f : Γ(X, U)) :
    (∀ (x : X) (hx : x ∈ U), IsSMulRegular (F.presheaf.stalk x :) (X.presheaf.germ U x hx f)) ↔
      assPoints F ∩ U ⊆ X.basicOpen f := by
  constructor
  · rintro h x ⟨hx, hxU⟩
    obtain ⟨t, ht⟩ := mem_assPoints_iff_exists.1 hx
    by_contra hf
    have hm : X.presheaf.germ U x hxU f ∈ maximalIdeal (X.presheaf.stalk x) :=
      fun hu ↦ hf ((X.mem_basicOpen f x hxU).2 hu)
    have ht0 : t = 0 := (h x hxU).right_eq_zero_of_smul ((ht _).2 hm)
    exact (ht 1).1 (by rw [ht0, smul_zero]) isUnit_one
  · intro h x hx
    obtain ⟨V, hV, hxV, hVU⟩ := exists_affine_mem_le x hx
    obtain ⟨x, rfl⟩ : ∃ x' : V, x' = x := ⟨⟨x, hxV⟩, rfl⟩
    have hreg := (isSMulRegular_sections_iff (F := F) hV
      (X.presheaf.map (homOfLE hVU).op f)).2 fun y hy ↦ by
        rw [Scheme.basicOpen_res]
        exact ⟨hy.2, h ⟨hy.1, hVU hy.2⟩⟩
    have := hV.isLocalization_stalk x
    have := isLocalizedModule_germLinear F hV x
    rw [← X.presheaf.germ_res_apply (homOfLE hVU) x hxV]
    exact IsSMulRegular.of_isLocalizedModule (X.presheaf.stalk (x : X))
      (hV.primeIdealOf x).asIdeal.primeCompl (germLinear F x) hreg
end GlobalTheory.QCoh
