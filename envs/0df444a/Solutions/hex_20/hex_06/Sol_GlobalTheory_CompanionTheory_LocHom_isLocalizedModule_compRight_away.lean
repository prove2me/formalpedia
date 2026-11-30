-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocHom.isLocalizedModule_compRight_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:23:12.131234+00:00
-- url     : https://prove2.me/submissions/e2c49c4f-ed1c-4b6d-bfdd-2d34379b0616

import Mathlib
import Definitions.hex_4e.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizedModuleBaseChange
import Theorems.hex_4e.hex_e7.Thm_GlobalTheory_CompanionTheory_LocHom_isLocalizedModule_of_retract
import Theorems.hex_e2.hex_da.Thm_GlobalTheory_CompanionTheory_LocHom_map_away_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocHom
variable {R : Type*} [CommRing R]
namespace GlobalTheory.CompanionTheory.LocHom
theorem _root_.solution :
    ∀ (R P C C' : Type) [CommRing R] [CommRing C] [CommRing C'] [Algebra R C] [Algebra R C']
      (f t : R) [AddCommGroup P] [Module R P]
      [Module (Localization.Away f) P] [IsScalarTower R (Localization.Away f) P]
      [Module.Finite (Localization.Away f) P]
      [Module.Projective (Localization.Away f) P], IsUnit (algebraMap R C f) →
      ∀ c : C →ₐ[R] C',
      IsLocalizedModule (Submonoid.powers t) c.toLinearMap →
      IsLocalizedModule (Submonoid.powers t)
        (LinearMap.compRight R c.toLinearMap : (P →ₗ[R] C) →ₗ[R] (P →ₗ[R] C')) := by
  intro R P C C' _ _ _ _ _ f t _ _ _ _ _ _ hf c hc
  have hunit : ∀ y : Submonoid.powers f, IsUnit ((Algebra.ofId R C) (y : R)) := by
    rintro ⟨_, k, rfl⟩
    simpa [Algebra.ofId_apply] using hf.pow k
  let ρ : Localization.Away f →ₐ[R] C := IsLocalization.liftAlgHom (M := Submonoid.powers f) hunit
  let ρ' : Localization.Away f →ₐ[R] C' := c.comp ρ
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' (Localization.Away f) P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let s₀ : P →ₗ[R] (Fin n → Localization.Away f) := s.restrictScalars R
  let b : Fin n → P := fun k => π (fun j => if k = j then 1 else 0)
  have hexp : ∀ p : P, ∑ k, s p k • b k = p := by
    intro p
    have h1 := LinearMap.congr_fun hs p
    have h2 := LinearMap.pi_apply_eq_sum_univ π (s p)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [h1] at h2
    exact h2.symm
  have hret : ∀ {D : Type} [CommRing D] [Algebra R D] (σ : Localization.Away f →ₐ[R] D)
      (φ : P →ₗ[R] D), assemble s₀ σ (evalAt D b φ) = φ := by
    intro D _ _ σ φ
    ext p
    conv_rhs => rw [← hexp p]
    simp [assemble, evalAt, coord, s₀, map_sum, map_away_smul σ, mul_comm]
  haveI : IsLocalizedModule (Submonoid.powers t)
      (LinearMap.pi fun k : Fin n => c.toLinearMap ∘ₗ LinearMap.proj k) :=
    IsLocalizedModule.pi (Submonoid.powers t) (fun _ : Fin n => c.toLinearMap)
  refine isLocalizedModule_of_retract (Submonoid.powers t) _
    (LinearMap.pi fun k : Fin n => c.toLinearMap ∘ₗ LinearMap.proj k)
    (evalAt C b) (assemble s₀ ρ) (evalAt C' b) (assemble s₀ ρ')
    (hret ρ) (hret ρ') ?_ ?_
  · intro φ
    rfl
  · intro v
    ext p
    simp [assemble, coord, ρ', map_sum]
end GlobalTheory.CompanionTheory.LocHom
