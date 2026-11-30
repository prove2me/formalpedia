-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfectSecondCohomology.finite_projective_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:48:23.575801+00:00
-- url     : https://prove2.me/submissions/629a9fd9-06df-4572-8ff4-d6faab2d7f8b

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfectSecondCohomology
variable {R : Type} [CommRing R] {A₁ A₂ : Type} [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
namespace GlobalTheory.CompanionTheory.PerfectSecondCohomology
theorem _root_.solution {Y H : Type} [AddCommGroup Y] [Module R Y] [AddCommGroup H] [Module R H]
    [Module.Finite R Y] [Module.Projective R Y] (θ : Y →ₗ[R] H) (hθ : Function.Surjective θ) (τ : Y →ₗ[R] Y)
    (h1 : ∀ y, θ y = 0 → τ y = 0) (h2 : ∀ y, θ (τ y) = θ y) : Module.Finite R H ∧ Module.Projective R H := by
  refine ⟨Module.Finite.of_surjective θ hθ, ?_⟩
  let e := θ.quotKerEquivOfSurjective hθ
  let σ : H →ₗ[R] Y := (LinearMap.ker θ).liftQ τ (fun y hy ↦ h1 y hy) ∘ₗ e.symm.toLinearMap
  refine Module.Projective.of_split σ θ (LinearMap.ext fun c ↦ ?_)
  obtain ⟨y, rfl⟩ := hθ c
  have : e.symm (θ y) = Submodule.Quotient.mk y := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp only [σ, LinearMap.comp_apply, LinearEquiv.coe_coe, this, LinearMap.id_apply]
  exact h2 y
end GlobalTheory.CompanionTheory.PerfectSecondCohomology
