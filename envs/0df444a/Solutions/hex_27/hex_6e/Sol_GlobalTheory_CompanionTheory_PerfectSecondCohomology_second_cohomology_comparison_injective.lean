-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfectSecondCohomology.second_cohomology_comparison_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:58:24.953586+00:00
-- url     : https://prove2.me/submissions/c2823ac6-76a3-417e-bf8a-45203434fbaf

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
import Theorems.hex_37.hex_f9.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_phi_injective
import Theorems.hex_80.hex_d0.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_rep1
import Theorems.hex_b1.hex_5b.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_rep2
import Theorems.hex_79.hex_3e.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_isTwoCochain_diffOne
import Theorems.hex_28.hex_ce.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_Phi2_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] {F : C ⥤ CommAlgCat.{0} R}
  {P₀ P₁ P₂ P₃ : Type} [AddCommGroup P₀] [Module R P₀] [AddCommGroup P₁] [Module R P₁]
  [AddCommGroup P₂] [Module R P₂] [AddCommGroup P₃] [Module R P₃]
  (a₀ : P₀ →ₗ[R] P₁) (a₁ : P₁ →ₗ[R] P₂) (a₂ : P₂ →ₗ[R] P₃)
  (ψ₁ : P₁ →ₗ[R] C1 F) (ψ₂ : P₂ →ₗ[R] C2 F) (ψ₃ : P₃ →ₗ[R] C3 F)
variable {k : Type} [CommRing k] [Algebra R k] {F' : C ⥤ CommAlgCat.{0} k}
variable [Finite C] [∀ T T' : C, Finite (T ⟶ T')]
namespace GlobalTheory.CompanionTheory.PerfectSecondCohomology
theorem _root_.solution (m : BC F F') (hc2 : ψ₂ ∘ₗ a₁ = d1 F ∘ₗ ψ₁) (hc3 : ψ₃ ∘ₗ a₂ = d2 F ∘ₗ ψ₂)
    (h21 : a₂ ∘ₗ a₁ = 0) (hθ : Function.Surjective (H2.mk F ∘ₗ q2 a₂ ψ₂ ψ₃ hc3))
    (hq : ∀ x, a₂.lTensor k x = 0 → (∃ y, (d1 F).lTensor k y = ψ₂.lTensor k x) → ∃ y, a₁.lTensor k y = x)
    (hinj : Function.Injective ((LinearMap.ker a₂).subtype.lTensor k)) : Function.Injective (Phi2 m) := by
  obtain ⟨e₁, he₁⟩ := rep1 m
  obtain ⟨e₂, he₂⟩ := rep2 m
  have hab : ∀ x, a₁ x ∈ LinearMap.ker a₂ := fun x ↦ LinearMap.congr_fun h21 x
  refine phi_injective a₁ a₂ hab ψ₂ (d1 F) (d1 F') e₁ e₂ he₁ he₂ (isTwoCochain_diffOne m) (Z2 F) (Z2 F') (H2.mk F) (H2.mk F')
    (fun w hw ↦ H2.mk_eq_zero.1 hw) (fun z hz ↦ (m.coef.pullbackTwoCocycle ⟨z, hz⟩).2) (Phi2 m) (fun z ↦ Phi2_one m _)
    (q2 a₂ ψ₂ ψ₃ hc3) (fun _ ↦ rfl) hθ (fun x ↦ ?_) hq hinj
  exact H2.mk_eq_zero.2 ⟨ψ₁ x, (LinearMap.congr_fun hc2 x).symm⟩
end GlobalTheory.CompanionTheory.PerfectSecondCohomology
