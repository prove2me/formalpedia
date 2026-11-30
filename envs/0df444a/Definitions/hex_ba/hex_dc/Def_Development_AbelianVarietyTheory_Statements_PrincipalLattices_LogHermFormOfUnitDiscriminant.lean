-- Prove2me | Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
-- name    : Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T08:32:54.600831+00:00
-- url     : https://prove2.me/theorems/badc2779-b153-521a-8c1f-f5f89c851836
-- title:
--   Log Herm Form Of Unit Discriminant
-- statement:
--   Definitions and structural lemmas for Log Herm Form Of Unit Discriminant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/LogHermFormOfUnitDiscriminant.lean

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_62.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ModularJExpansionAndPolynomialAndIsIntegral
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_DedekindZetaEqSumRealEisenstein
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped UpperHalfPlane
namespace GlobalTheory
section Defs
variable {R R' : Type} [CommRing R] [CommRing R']
def IsPolFibre (f : R →+* R') (P : Out.PolAV (Sp R)) (P' : Out.PolAV (Sp R')) (φ : P'.A.left ⟶ P.A.left) : Prop :=
  P'.g = P.g ∧ IsGrpPullback P'.A P.A (spMap f) φ ∧ LBIso (P.L.pull φ) P'.L
def IsVecOver (f : R →+* R') {A : Over (Sp R)} {A' : Over (Sp R')} (φ : A'.left ⟶ A.left) (v : epsR R ⟶ A)
    (v' : epsR R' ⟶ A') : Prop :=
  v'.left ≫ φ = spMap (Chart.dualMapR f) ≫ v.left
def IsLieNormSq (P : Out.PolAV (Sp R)) (v : epsR R ⟶ P.A) (s : R →+* ℂ) (r : ℝ) : Prop :=
  ∃ (P' : Out.PolAV (Sp ℂ)) (φ : P'.A.left ⟶ P.A.left) (v' : epsR ℂ ⟶ P'.A) (u : HolUnif P'.A P'.L P'.g)
    (Hm : Matrix (Fin P'.g) (Fin P'.g) ℂ) (χ : u.Λ → ℂ) (w : Fin P'.g → ℂ),
    IsPolFibre s P P' φ ∧ IsVecOver s φ v v' ∧ u.IsAH Hm χ ∧ u.IsDiff w v' ∧ r = Real.pi * (hermForm Hm w w).re
end Defs
def CMCurve : Prop :=
  ∀ d : ℕ, 7 ≤ d → Squarefree d → d % 4 = 3 →
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → (∃ r : K, r ^ 2 = -(d : K)) →
  ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (w : M) (P : Out.PolAV (Sp (𝓞 M))) (v : epsR (𝓞 M) ⟶ P.A),
    (w : ℂ) = (1 + Complex.I * √d) / 2 ∧ P.g = 1 ∧ IsLieBasis ![v] ∧
    (∃ (P₀ : Out.PolAV (Sp M)) (φ : P₀.A.left ⟶ P.A.left) (v₀ : epsR M ⟶ P₀.A) (W : P₀.A ⟶ P₀.A),
      IsPolFibre (algebraMap (𝓞 M) M) P P₀ φ ∧ IsVecOver (algebraMap (𝓞 M) M) φ v v₀ ∧ IsLieBasis ![v₀] ∧
      IsMonHom W ∧ (W ≫ W) * (𝟙 P₀.A) ^ ((1 + d) / 4) = W ∧ IsLieComb ![w] ![v₀] (v₀ ≫ W)) ∧
    (∀ (P' : Out.PolAV (Sp ℂ)) (φ : P'.A.left ⟶ P.A.left),
      IsPolFibre ((algebraMap M ℂ).comp (algebraMap (𝓞 M) M)) P P' φ → ∀ u : HolUnif P'.A P'.L P'.g,
      ∃ c : ℂ, c ≠ 0 ∧ ∀ z, z ∈ u.Λ ↔ ∃ m n : ℤ, z = fun _ => c * (m + n * (w : ℂ))) ∧
    (∀ s : M →+* ℂ, ∃ r : ℝ, 0 < r ∧ ∀ r', IsLieNormSq P v (s.comp (algebraMap (𝓞 M) M)) r' ↔ r' = r) ∧
    ∀ n : (M →+* ℂ) → ℝ, (∀ s, IsLieNormSq P v (s.comp (algebraMap (𝓞 M) M)) (n s)) →
    ∀ (σ : K →+* ℂ) (τ : ClassGroup (𝓞 K) → ℍ), (∀ C, IsIdealClassPoint σ C (τ C)) →
      (∑ s, Real.log (n s)) / Module.finrank ℚ M =
        (∑ C, -Real.log (4 * Real.pi * (τ C).im * ‖ModularForm.eta (τ C)‖ ^ 4)) / classNumber K
section Inhabitants
variable {R R' : Type} [CommRing R] [CommRing R']
end Inhabitants
section Sign
end Sign
end GlobalTheory


