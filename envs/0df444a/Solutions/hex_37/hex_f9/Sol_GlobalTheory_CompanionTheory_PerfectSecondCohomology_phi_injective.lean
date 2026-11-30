-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfectSecondCohomology.phi_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:46:11.267101+00:00
-- url     : https://prove2.me/submissions/dbc6cea4-5494-4017-bf79-966e01ba1d95

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
import Theorems.hex_36.hex_51.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_ladder
import Theorems.hex_db.hex_7a.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_exists_cocycle
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfectSecondCohomology
variable {R k : Type} [CommRing R] [CommRing k] [Algebra R k]
  {D₀ D₁ D₂ E₀ E₁ E₂ Hh Hh' X : Type}
  [AddCommGroup D₀] [Module R D₀] [AddCommGroup D₁] [Module R D₁] [AddCommGroup D₂] [Module R D₂]
  [AddCommGroup E₀] [Module k E₀] [AddCommGroup E₁] [Module k E₁] [AddCommGroup E₂] [Module k E₂]
  [AddCommGroup Hh] [Module R Hh] [AddCommGroup Hh'] [Module k Hh'] [AddCommGroup X] [Module R X]
namespace GlobalTheory.CompanionTheory.PerfectSecondCohomology
theorem _root_.solution {A₀ A₁ A₂ : Type} [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁]
    [AddCommGroup A₂] [Module R A₂] (a : A₀ →ₗ[R] A₁) (b : A₁ →ₗ[R] A₂) (hab : ∀ x, a x ∈ LinearMap.ker b)
    (ψ : A₁ →ₗ[R] D₁) (d : D₀ →ₗ[R] D₁) (δ : E₀ →ₗ[k] E₁) {c₀ : D₀ → E₀} {c₁ : D₁ → E₁}
    (e₀ : k ⊗[R] D₀ ≃ₗ[k] E₀) (e₁ : k ⊗[R] D₁ ≃ₗ[k] E₁)
    (he₀ : ∀ a, e₀ (1 ⊗ₜ a) = c₀ a) (he₁ : ∀ a, e₁ (1 ⊗ₜ a) = c₁ a) (hd : ∀ a, c₁ (d a) = δ (c₀ a))
    (Z : Submodule R D₁) (Z' : Submodule k E₁)
    (mk : Z →ₗ[R] Hh) (mk' : Z' →ₗ[k] Hh') (hmk' : ∀ w : Z', mk' w = 0 → ∃ y, δ y = w.1)
    (hz : ∀ z ∈ Z, c₁ z ∈ Z') (Φ : k ⊗[R] Hh →ₗ[k] Hh') (hΦ : ∀ z : Z, Φ (1 ⊗ₜ mk z) = mk' ⟨c₁ z, hz z z.2⟩)
    (q : LinearMap.ker b →ₗ[R] Z) (hq : ∀ y, (q y).1 = ψ y.1) (hθ : Function.Surjective (mk ∘ₗ q))
    (hθa : ∀ x, mk (q ⟨a x, hab x⟩) = 0)
    (hqk : ∀ x, b.lTensor k x = 0 → (∃ y, d.lTensor k y = ψ.lTensor k x) → ∃ y, a.lTensor k y = x)
    (hinj : Function.Injective ((LinearMap.ker b).subtype.lTensor k)) : Function.Injective Φ := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨v, rfl⟩ := LinearMap.lTensor_surjective k hθ t
  obtain ⟨w, h1, h2⟩ := exists_cocycle Z Z' mk mk' e₁ he₁ hz Φ hΦ q v
  obtain ⟨y', hy'⟩ := hmk' w (h2.trans ht)
  have hψq : Z.subtype ∘ₗ q = ψ ∘ₗ (LinearMap.ker b).subtype := LinearMap.ext hq
  have hb0 : b ∘ₗ (LinearMap.ker b).subtype = 0 := LinearMap.ext fun y ↦ y.2
  have e1 : d.lTensor k (e₀.symm y') = ψ.lTensor k ((LinearMap.ker b).subtype.lTensor k v) := by
    apply e₁.injective
    rw [ladder e₀ e₁ he₀ he₁ d δ hd, LinearEquiv.apply_symm_apply, hy', h1, hψq, LinearMap.lTensor_comp]
    rfl
  obtain ⟨u, hu⟩ := hqk _ (by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hb0, LinearMap.lTensor_zero]; rfl) ⟨_, e1⟩
  let a' : A₀ →ₗ[R] LinearMap.ker b := a.codRestrict _ hab
  have ha' : (LinearMap.ker b).subtype ∘ₗ a' = a := LinearMap.ext fun _ ↦ rfl
  have hv : v = a'.lTensor k u := hinj (by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ha']; exact hu.symm)
  have h0 : (mk ∘ₗ q) ∘ₗ a' = 0 := LinearMap.ext hθa
  rw [hv, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h0, LinearMap.lTensor_zero]; rfl
end GlobalTheory.CompanionTheory.PerfectSecondCohomology
