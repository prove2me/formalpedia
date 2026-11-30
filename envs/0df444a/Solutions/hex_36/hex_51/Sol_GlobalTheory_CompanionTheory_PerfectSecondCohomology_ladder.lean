-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfectSecondCohomology.ladder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:40:38.838441+00:00
-- url     : https://prove2.me/submissions/37a0177a-8053-48ee-859c-8e03f474f5f5

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
import Theorems.hex_8c.hex_27.Thm_GlobalTheory_CechDR_IsPull1_add
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_c2.hex_5c.Thm_GlobalTheory_CechDR_IsPull2_add
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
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
variable {R k : Type} [CommRing R] [CommRing k] [Algebra R k] {A A' B B' : Type}
  [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A'] [AddCommGroup B] [Module k B]
  [AddCommGroup B'] [Module k B']
namespace GlobalTheory.CompanionTheory.PerfectSecondCohomology
theorem _root_.solution {c : A → B} {c' : A' → B'} (e : k ⊗[R] A ≃ₗ[k] B) (e' : k ⊗[R] A' ≃ₗ[k] B')
    (he : ∀ a, e (1 ⊗ₜ a) = c a) (he' : ∀ a, e' (1 ⊗ₜ a) = c' a) (d : A →ₗ[R] A') (δ : B →ₗ[k] B')
    (h : ∀ a, c' (d a) = δ (c a)) (y : k ⊗[R] A) : e' (d.lTensor k y) = δ (e y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul l a =>
    have h1 : l ⊗ₜ[R] a = l • ((1 : k) ⊗ₜ[R] a) := by simp [TensorProduct.smul_tmul']
    have h2 : l ⊗ₜ[R] d a = l • ((1 : k) ⊗ₜ[R] d a) := by simp [TensorProduct.smul_tmul']
    rw [LinearMap.lTensor_tmul, h1, h2, map_smul, map_smul, map_smul, he, he', h]
end GlobalTheory.CompanionTheory.PerfectSecondCohomology
