-- Prove2me | Definitions.hex_cb.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ExponentSeparationLemma_ExponentSeparation
-- name    : Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ExponentSeparationLemma_ExponentSeparation
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T04:46:56.613919+00:00
-- url     : https://prove2.me/theorems/cb6fdb8d-f84a-515c-b6aa-127607c76528
-- title:
--   Exponent Separation
-- statement:
--   Definitions and structural lemmas for Exponent Separation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TwistedFactors/LocalBaseChange/ExponentSeparationLemma/ExponentSeparation.lean

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.Lbc
open Module
section Alg
variable {Λ : Type*} [CommGroup Λ] {W : Type*} [AddCommGroup W] [Module ℂ W]
def genEig (ρ : Representation ℂ Λ W) (χ : Λ →* ℂ) : Submodule ℂ W :=
  ⨅ l : Λ, Module.End.maxGenEigenspace (ρ l) (χ l)
open Classical in

def trOn (B : W →ₗ[ℂ] W) (p : Submodule ℂ W) : ℂ :=
  if h : ∀ x ∈ p, B x ∈ p then LinearMap.trace ℂ p (B.restrict h) else 0
end Alg
def ExponentSeparation : Prop :=
  ∀ (Λ : Type) [CommGroup Λ] (ι : Type) [Fintype ι] (W : ι → Type) [∀ i, AddCommGroup (W i)]
    [∀ i, Module ℂ (W i)] [∀ i, FiniteDimensional ℂ (W i)]
    (ρ : ∀ i, Representation ℂ Λ (W i)) (B : ∀ i, W i →ₗ[ℂ] W i),
    (∀ i l, B i ∘ₗ ρ i l = ρ i l ∘ₗ B i) →
    ∀ (C : Submonoid Λ), (∀ l : Λ, ∃ a ∈ C, ∃ b ∈ C, l = a * b⁻¹) →
    ∀ l₀ : Λ, (∀ c ∈ C, ∑ i, LinearMap.trace ℂ (W i) (B i ∘ₗ ρ i (l₀ * c)) = 0) →
    ∀ χ : Λ →* ℂ, ∑ i, trOn (B i) (genEig (ρ i) χ) = 0
open Classical in

def TwistedTrace : Prop :=
  ∀ (Λ : Type) [CommGroup Λ] (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ Λ W) (θ : Λ ≃* Λ) (A : W →ₗ[ℂ] W),
    (∀ l, A ∘ₗ ρ l = ρ (θ l) ∘ₗ A) →
    ∀ S : Finset (Λ →* ℂ), (∀ χ, genEig ρ χ ≠ ⊥ → χ ∈ S) →
    ∀ l : Λ, LinearMap.trace ℂ W (A ∘ₗ ρ l) =
      ∑ χ ∈ S with χ.comp θ.toMonoidHom = χ, χ l * trOn A (genEig ρ χ)
def TwistedSeparation : Prop :=
  ∀ (Λ : Type) [CommGroup Λ] (ι : Type) [Fintype ι] (W : ι → Type) [∀ i, AddCommGroup (W i)]
    [∀ i, Module ℂ (W i)] [∀ i, FiniteDimensional ℂ (W i)]
    (ρ : ∀ i, Representation ℂ Λ (W i)) (θ : Λ ≃* Λ) (A : ∀ i, W i →ₗ[ℂ] W i),
    (∀ i l, A i ∘ₗ ρ i l = ρ i (θ l) ∘ₗ A i) →
    ∀ (C : Submonoid Λ), (∀ l : Λ, ∃ a ∈ C, ∃ b ∈ C, l = a * b⁻¹) →
    ∀ l₀ : Λ, (∀ c ∈ C, ∑ i, LinearMap.trace ℂ (W i) (A i ∘ₗ ρ i (l₀ * c)) = 0) →
    ∀ χ : Λ →* ℂ, χ.comp θ.toMonoidHom = χ → ∑ i, trOn (A i) (genEig (ρ i) χ) = 0
open GlobalTheory.LocGL
def GenericBySupport : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    (x y : IrrGL k) (s : Multiset (IrrGL k)),
    IsGeneric x.rep → IsGeneric y.rep → HasSupport x.rep s → HasSupport y.rep s → x = y
def SphericalBySupport : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (x y : IrrGL k) (s : Multiset (IrrGL k)),
    GlobalTheory.SmGL.IsSpherical x.rep → GlobalTheory.SmGL.IsSpherical y.rep → HasSupport x.rep s → HasSupport y.rep s → x = y
end PositivityTheory.Lbc


