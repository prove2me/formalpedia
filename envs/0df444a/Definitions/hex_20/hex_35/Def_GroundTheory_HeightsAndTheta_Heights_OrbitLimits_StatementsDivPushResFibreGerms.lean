-- Prove2me | Definitions.hex_20.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDivPushResFibreGerms
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDivPushResFibreGerms
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:48:38.664314+00:00
-- url     : https://prove2.me/theorems/20359f3a-366a-5bb8-919c-4116fa017b3c
-- title:
--   Statements Div Push Res Fibre Germs
-- statement:
--   Definitions and structural lemmas for Statements Div Push Res Fibre Germs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsDivPushResFibreGerms.lean

import Mathlib
import Definitions.hex_16.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDivPushResBranches
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory Topology Filter ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
def resAbove {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)} {e n : ℕ}
    (R : AnLogRes P J e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (y : Fin n → ℂ)
    (w : ((k : K) → ι k) → ℂ) : Set R.X :=
  {x | projCoord R Ψ x = y ∧ divPt R Ψ x = w}
def DivPushResFibreGerms.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P J : Ideal (MRing ι)) (n : ℕ)
    (R : AnLogRes P J (n + 1)) (A : HermLine ι) (s : MRing ι)
    (r : ℕ) (m : Fin r → ℕ) (W : Fin r → Set R.X)
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)),
    IsArithVar P (n + 2) → IsSectionOn P A s →
    IsSNC R.A (potOf R A) (fun x y => eval (R.lift x y) (map (Int.castRingHom ℂ) s)) m W →
    (∀ W' ∈ divSupp P s, IsHorizontal W' → IsGoodProj W' Ψ) →
    ∀ᵐ y, ∀ W' ∈ divSupp P s, IsHorizontal W' → ∀ w ∈ fibre W' Ψ y,
      ∀ Wa ∈ (W'.map (MvPolynomial.map (Int.castRingHom ℂ))).minimalPrimes,
      ∀ z : (Σ k, ι k) → ℂ, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → (∀ f ∈ Wa, eval z f = 0) → segre z = w →
        (resAbove R Ψ y w).Finite ∧
        ∃ V : R.X → Set R.X,
          (∀ x ∈ resAbove R Ψ y w, IsOpen (V x) ∧ x ∈ V x ∧ V x ⊆ R.U x) ∧
          (∀ x ∈ resAbove R Ψ y w, ∀ k k', x ∈ W k → x ∈ W k' → k = k') ∧
          (∀ x ∈ resAbove R Ψ y w, ∀ y₁ ∈ V x, ∀ y₂ ∈ V x,
            SameOrbit (R.lift x y₁) (R.lift x y₂) → y₁ = y₂) ∧
          (∀ x ∈ resAbove R Ψ y w, ∀ x' ∈ resAbove R Ψ y w, x ≠ x' → ∀ v : (Σ k, ι k) → ℂ,
            (∃ y₁ ∈ V x, SameOrbit v (R.lift x y₁)) → (∃ y₂ ∈ V x', SameOrbit v (R.lift x' y₂)) →
              eval v (map (Int.castRingHom ℂ) s) = 0) ∧
          (∀ V' : R.X → Set R.X, (∀ x ∈ resAbove R Ψ y w, V' x ∈ 𝓝 x) →
            ∃ N ∈ 𝓝 z, ∀ v ∈ mcPts P ∩ N, ∃ x ∈ resAbove R Ψ y w, ∃ y₁ ∈ V' x ∩ V x,
              SameOrbit v (R.lift x y₁)) ∧
          (∀ V' : R.X → Set R.X, (∀ x ∈ resAbove R Ψ y w, V' x ∈ 𝓝 x) →
            ∃ N ∈ 𝓝 z, ∀ v ∈ N, (∀ f ∈ Wa, eval v f = 0) → ∀ x ∈ resAbove R Ψ y w,
              ∃ y₁ ∈ V' x ∩ V x, eval (R.lift x y₁) (map (Int.castRingHom ℂ) s) = 0 ∧
                SameOrbit v (R.lift x y₁))
end GroundTheory.Heights₂.Heights.Targets


