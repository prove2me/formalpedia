-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphericalSpan.eq_mul_sphericalWhittaker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:13:05.191485+00:00
-- url     : https://prove2.me/submissions/de0c71b6-db2e-4957-8746-b55696d3c9ae

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_09.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedWhittakerSphericalSpan
import Theorems.hex_d7.hex_25.Thm_GlobalTheory_CompanionTheory_SphericalSpan_eq_mul_sphericalWhittaker_of_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory.CompanionTheory.SphericalSpan
namespace GlobalTheory.CompanionTheory.SphericalSpan
theorem _root_.solution :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      (n : ℕ) (ψ₀ : AddChar F ℂ), (∀ x ∈ 𝒪[F], ψ₀ x = 1) →
      (∃ x : F, (GLnLocal.uniformizer F : F) * x ∈ 𝒪[F] ∧ ψ₀ x ≠ 1) →
      ∀ (z : Fin n → ℂˣ) (W : GL (Fin n) F → ℂ),
        W ∈ Submodule.span ℂ {f : GL (Fin n) F → ℂ | ∃ h : GL (Fin n) F,
          f = fun g => Spherical.sphericalWhittaker ψ₀ z (g * h)} →
        (∀ g, ∀ k ∈ GLnLocal.integralGL F n, W (g * k) = W g) →
        ∀ g, W g = W 1 * Spherical.sphericalWhittaker ψ₀ z g := by
  intro F _ _ _ _ n ψ₀ hψ₀ hψ₁ z W hW hWK g
  borelize (GL (Fin n) F)
  exact eq_mul_sphericalWhittaker_of_mem_span (Measure.haar : Measure (GL (Fin n) F)) hψ₀ hψ₁ z hW
    hWK g
end GlobalTheory.CompanionTheory.SphericalSpan
