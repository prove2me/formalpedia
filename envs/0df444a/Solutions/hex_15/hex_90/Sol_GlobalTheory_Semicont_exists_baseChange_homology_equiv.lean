-- Prove2me | solution 1 for GlobalTheory.Semicont.exists_baseChange_homology_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:11:50.890891+00:00
-- url     : https://prove2.me/submissions/a914dbe6-e60d-4fe5-af64-38a1d0e9e358

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_d4.hex_df.Thm_GlobalTheory_Semicont_tensorKer_bijective_of_comp_comp_eq
import Theorems.hex_55.hex_2c.Thm_GlobalTheory_baseChange_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open GlobalTheory.Semicont
variable {R : Type*} [CommRing R] {M₀ M₁ M₂ : Type*} [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
namespace GlobalTheory.Semicont
theorem _root_.solution (S : Type*) [CommRing S] [Algebra R S]
    (f : M₀ →ₗ[R] M₁) (g : M₁ →ₗ[R] M₂) (hfg : g ∘ₗ f = 0)
    (s : M₂ →ₗ[R] M₁) (hs : g ∘ₗ s ∘ₗ g = g) :
    ∃ e : S ⊗[R] (LinearMap.ker g ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker g)) ≃ₗ[S]
        LinearMap.ker (g.baseChange S) ⧸
          (LinearMap.range (f.baseChange S)).submoduleOf (LinearMap.ker (g.baseChange S)),
      ∀ (a : S) (x : LinearMap.ker g), e (a ⊗ₜ Submodule.Quotient.mk x) =
        Submodule.Quotient.mk ⟨a ⊗ₜ (x : M₁), by simp⟩ := by
  let e₀ : S ⊗[R] LinearMap.ker g ≃ₗ[S] LinearMap.ker (g.baseChange S) :=
    LinearEquiv.ofBijective (LinearMap.tensorKer S S g)
      (tensorKer_bijective_of_comp_comp_eq S S g s hs)
  have he₀ : ∀ z, (e₀ z : S ⊗[R] M₁) = (LinearMap.ker g).subtype.baseChange S z :=
    fun z => LinearMap.tensorKer_coe S S g z
  let f' : M₀ →ₗ[R] LinearMap.ker g := f.codRestrict _ (LinearMap.congr_fun hfg)
  have hf' : (LinearMap.range f).submoduleOf (LinearMap.ker g) = LinearMap.range f' :=
    (LinearMap.range_codRestrict _ _ _).symm
  have hff' : ∀ y, (e₀ (f'.baseChange S y) : S ⊗[R] M₁) = f.baseChange S y := fun y => by
    rw [he₀, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    rfl
  refine ⟨baseChangeQuotEquiv S _ ≪≫ₗ Submodule.Quotient.equiv _ _ e₀ ?_, fun a x => rfl⟩
  rw [hf', baseChange_range]
  ext z
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, (hff' y).symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨_, ⟨y, rfl⟩, Subtype.ext ((hff' y).trans hy)⟩
end GlobalTheory.Semicont
