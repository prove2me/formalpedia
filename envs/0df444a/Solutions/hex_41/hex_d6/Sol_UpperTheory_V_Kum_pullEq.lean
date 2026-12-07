-- Prove2me | solution 1 for UpperTheory.V.Kum.pullEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:35.219038+00:00
-- url     : https://prove2.me/submissions/19f1106d-56d5-474f-b2c7-5a7ae61cb429

import Definitions.hex_c2.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ClPullApply
import Definitions.hex_ae.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PullOnto
import Definitions.hex_dc.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PullCond
import Definitions.hex_6f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PullEq
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_9e.hex_9d.Thm_UpperTheory_V_Kum_pullCond
import Theorems.hex_dd.hex_8a.Thm_UpperTheory_V_Kum_pullOnto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
namespace UpperTheory.V.Kum
theorem _root_.solution :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K Ω] [IsScalarTower F K Ω] [IsAlgClosure K Ω] [Normal F K] (U : Subgroup (G F Ω)) (hU : U ≤ galOf F K Ω) (N : ℕ) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R (G F Ω) M), N ≠ 0 → galOf F K Ω ≤ U → (IsTotallyComplex K ∨ ∀ m : M, 2 • m = 0 → m = 0) →
    (ClEq K N ρ).map (clPull K hU R M) = EqHom N U ρ ∧ ∀ (τ : K ≃+* K) (σ : Ω ≃+* Ω) (s : R), IsLift τ σ → (ClEig K N ρ σ s).map (clPull K hU R M) = EqEig N U ρ σ s := by
  intro F Ω _ _ _ _ _ K _ _ _ _ _ _ _ U hU N R M _ _ _ ρ hN hU' hM
  have hO := pullOnto F Ω K U hU N R M hN hU' hM
  have hL : ∀ g : G F Ω, IsLift (AlgEquiv.restrictNormal g K).toRingEquiv g.toRingEquiv := fun g x =>
    (AlgEquiv.restrictNormal_commutes g K x).symm
  have hC : ∀ (g : G F Ω) (θ : ClassGroup (𝓞 K) → M),
      θ ∈ clCond K g.toRingEquiv (ρ g) ↔ clPull K hU R M θ ∈ conjCond U g.toRingEquiv (ρ g) := fun g θ =>
    pullCond F Ω K U hU R M _ _ (ρ g) θ hU' (hL g)
  have h1 : (ClEq K N ρ).map (clPull K hU R M) = EqHom N U ρ := by
    apply le_antisymm
    · rintro _ ⟨θ, ⟨hθ, hθ'⟩, rfl⟩
      refine ⟨hO ▸ Submodule.mem_map_of_mem hθ, (Submodule.mem_iInf _).2 fun g => (hC g θ).1 ((Submodule.mem_iInf _).1 hθ' g)⟩
    · rintro φ ⟨hφ, hφ'⟩
      have hφ2 : φ ∈ (ClDual K N R M).map (clPull K hU R M) := by rw [hO]; exact hφ
      obtain ⟨θ, hθ, rfl⟩ := hφ2
      exact ⟨θ, ⟨hθ, (Submodule.mem_iInf _).2 fun g => (hC g θ).2 ((Submodule.mem_iInf _).1 hφ' g)⟩, rfl⟩
  refine ⟨h1, fun τ σ s h => le_antisymm ?_ ?_⟩
  · rintro _ ⟨θ, ⟨hθ, hθ'⟩, rfl⟩
    have h2 : clPull K hU R M θ ∈ EqHom N U ρ := by rw [← h1]; exact Submodule.mem_map_of_mem hθ
    exact ⟨h2, (pullCond F Ω K U hU R M τ σ _ θ hU' h).1 hθ'⟩
  · rintro φ ⟨hφ, hφ'⟩
    have hφ2 : φ ∈ (ClEq K N ρ).map (clPull K hU R M) := by rw [h1]; exact hφ
    obtain ⟨θ, hθ, rfl⟩ := hφ2
    exact ⟨θ, ⟨hθ, (pullCond F Ω K U hU R M τ σ _ θ hU' h).2 hφ'⟩, rfl⟩
end UpperTheory.V.Kum
