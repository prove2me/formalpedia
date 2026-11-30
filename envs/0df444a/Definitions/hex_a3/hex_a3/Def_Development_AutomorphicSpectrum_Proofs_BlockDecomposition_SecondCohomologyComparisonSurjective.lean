-- Prove2me | Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T08:04:00.903044+00:00
-- url     : https://prove2.me/theorems/a3a398de-04e4-406c-9880-28f403394cc1
-- title:
--   Second Cohomology Comparison Surjective
-- statement:
--   Definitions and structural lemmas for Second Cohomology Comparison Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCohomologyComparisonSurjective.lean

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Theorems.hex_5b.hex_67.Thm_GlobalTheory_CatCoh_commAlgFunctorCocyclesOne_eq_ker
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
namespace GlobalTheory.CompanionTheory.PerfectSecondCohomology
section Alg
variable {R : Type} [CommRing R] {A₀ A₁ A₂ D₀ D₁ D₂ : Type}
  [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
  [AddCommGroup D₀] [Module R D₀] [AddCommGroup D₁] [Module R D₁] [AddCommGroup D₂] [Module R D₂]
  (k : Type) [AddCommGroup k] [Module R k]
end Alg
section Split
variable {R : Type} [CommRing R] {A₁ A₂ : Type} [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
end Split
def Rep {R : Type} [CommRing R] (k : Type) [CommRing k] [Algebra R k] {A B : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module k B] (c : A → B) : Prop :=
  ∃ e : k ⊗[R] A ≃ₗ[k] B, ∀ a, e (1 ⊗ₜ a) = c a
@[reducible] def Pm {J : Type} {A B : J → Type} (c : ∀ i, A i → B i) : (∀ i, A i) → ∀ i, B i := fun a i ↦ c i (a i)
section Ladder
variable {R k : Type} [CommRing R] [CommRing k] [Algebra R k] {A A' B B' : Type}
  [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A'] [AddCommGroup B] [Module k B]
  [AddCommGroup B'] [Module k B']
end Ladder
section Deg
variable {R k : Type} [CommRing R] [CommRing k] [Algebra R k]
  {D₀ D₁ D₂ E₀ E₁ E₂ Hh Hh' X : Type}
  [AddCommGroup D₀] [Module R D₀] [AddCommGroup D₁] [Module R D₁] [AddCommGroup D₂] [Module R D₂]
  [AddCommGroup E₀] [Module k E₀] [AddCommGroup E₁] [Module k E₁] [AddCommGroup E₂] [Module k E₂]
  [AddCommGroup Hh] [Module R Hh] [AddCommGroup Hh'] [Module k Hh'] [AddCommGroup X] [Module R X]
end Deg
section Fib
variable {R k : Type} [CommRing R] [CommRing k] [Algebra R k] {C : Type} [Category.{0} C]
  {F : C ⥤ CommAlgCat.{0} R} {F' : C ⥤ CommAlgCat.{0} k} (m : BC F F')
def c0 : C0 F → C0 F' := Pm fun T ↦ m.α T
def c1 : C1 F → C1 F' := Pm fun T ↦ Pm fun T' ↦ Pm fun _ ↦ m.α T'
def c2 : C2 F → C2 F' := Pm fun T ↦ Pm fun T' ↦ Pm fun T'' ↦ Pm fun _ ↦ Pm fun _ ↦ m.α T''
def c3 : C3 F → C3 F' := Pm fun T ↦ Pm fun T' ↦ Pm fun T'' ↦ Pm fun T''' ↦ Pm fun _ ↦ Pm fun _ ↦ Pm fun _ ↦ m.α T'''
theorem d2_apply {S : Type} [CommRing S] (G : C ⥤ CommAlgCat.{0} S) (z : C2 G) {T T' T'' T''' : C} (φ : T ⟶ T')
    (ψ : T' ⟶ T'') (χ : T'' ⟶ T''') : d2 G z T T' T'' T''' φ ψ χ = z T' T'' T''' ψ χ - z T T'' T''' (φ ≫ ψ) χ +
      z T T' T''' φ (ψ ≫ χ) - mp G χ (z T T' T'' φ ψ) := rfl
theorem mem_Z2_iff {S : Type} [CommRing S] (G : C ⥤ CommAlgCat.{0} S) (z : C2 G) : z ∈ Z2 G ↔ d2 G z = 0 := by
  refine ⟨fun h ↦ ?_, fun h T T' T'' T''' φ ψ χ ↦ ?_⟩
  · funext T T' T'' T''' φ ψ χ
    have := h φ ψ χ
    rw [d2_apply]
    simp only [Pi.zero_apply]
    linear_combination -this
  · have := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun h T) T') T'') T''') φ) ψ) χ
    rw [d2_apply] at this
    simp only [Pi.zero_apply] at this
    linear_combination -this
end Fib
section Model
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] {F : C ⥤ CommAlgCat.{0} R}
  {P₀ P₁ P₂ P₃ : Type} [AddCommGroup P₀] [Module R P₀] [AddCommGroup P₁] [Module R P₁]
  [AddCommGroup P₂] [Module R P₂] [AddCommGroup P₃] [Module R P₃]
  (a₀ : P₀ →ₗ[R] P₁) (a₁ : P₁ →ₗ[R] P₂) (a₂ : P₂ →ₗ[R] P₃)
  (ψ₁ : P₁ →ₗ[R] C1 F) (ψ₂ : P₂ →ₗ[R] C2 F) (ψ₃ : P₃ →ₗ[R] C3 F)
def q1 (h : ψ₂ ∘ₗ a₁ = d1 F ∘ₗ ψ₁) : LinearMap.ker a₁ →ₗ[R] Z1 F :=
  (ψ₁ ∘ₗ (LinearMap.ker a₁).subtype).codRestrict (Z1 F) fun y ↦ by
    have h1 := LinearMap.congr_fun h y.1
    have h2 : a₁ y.1 = 0 := y.2
    rw [commAlgFunctorCocyclesOne_eq_ker, LinearMap.mem_ker]
    simpa [h2] using h1.symm
def q2 (h : ψ₃ ∘ₗ a₂ = d2 F ∘ₗ ψ₂) : LinearMap.ker a₂ →ₗ[R] Z2 F :=
  (ψ₂ ∘ₗ (LinearMap.ker a₂).subtype).codRestrict (Z2 F) fun y ↦ by
    have h2 : a₂ y.1 = 0 := y.2
    rw [mem_Z2_iff]
    exact (LinearMap.congr_fun h y.1).symm.trans (by
      show ψ₃ (a₂ y.1) = 0
      rw [h2, map_zero])
variable {k : Type} [CommRing k] [Algebra R k] {F' : C ⥤ CommAlgCat.{0} k}
def Phi2 (m : BC F F') : k ⊗[R] H2 F →ₗ[k] H2 F' := GlobalTheory.DeRham.liftSemi m.coef.pull2
variable [Finite C] [∀ T T' : C, Finite (T ⟶ T')]
end Model
section Core
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] [Finite C] [∀ T T' : C, Finite (T ⟶ T')]
end Core
end GlobalTheory.CompanionTheory.PerfectSecondCohomology


