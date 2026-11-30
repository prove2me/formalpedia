-- Prove2me | Definitions.hex_31.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterExt
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterExt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:17:41.17691+00:00
-- url     : https://prove2.me/theorems/31695afe-cc44-5bbe-819a-7b3571a42cba
-- title:
--   Inter Ext
-- statement:
--   Definitions and structural lemmas for Inter Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/InterExt.lean

import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_af.hex_8e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsSmoothPts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
def IsSmoothOnPts {J : Type} [Fintype J] (P : Ideal (MvPolynomial J ℤ)) (D : ℕ)
    (u : (J → ℂ) → ℝ) : Prop :=
  IsDegZero u ∧ ∀ (U : Set (Fin D → ℂ)) (γ : (Fin D → ℂ) → J → ℂ), IsParam P U γ →
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u ∘ γ) U
def ExtStatement : Prop :=
  ∀ (J : Type) [Fintype J] (P : Ideal (MvPolynomial J ℤ)) (D : ℕ) (u : (J → ℂ) → ℝ),
    P.IsPrime → IsHomogIdeal ℤ P → P.comap (C : ℤ →+* MvPolynomial J ℤ) = ⊥ →
    IsSmoothPts P D → IsSmoothOnPts P D u →
    ∃ ũ : (J → ℂ) → ℝ, IsDegZero ũ ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ũ {z | z ≠ 0} ∧ (∀ z ∈ pts P, ũ z = u z) ∧
      ((∀ z ∈ pts P, u (conjPt z) = u z) → ∀ z, ũ (conjPt z) = ũ z)
def PtsLocalStatement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (e : ℕ)
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
    (φ φ' : Fin e → ((Σ k, ι k) → ℂ) → ℝ) (g g' : ((Σ k, ι k) → ℂ) → ℝ),
    (∀ j, ∀ z ∈ mcPts P, φ j z = φ' j z) → (∀ z ∈ mcPts P, g z = g' z) →
    ptsIntegralAt P Ψ φ g = ptsIntegralAt P Ψ φ' g' ∧ ptsIntegral P φ g = ptsIntegral P φ' g'
end ReciprocityTheory.ChartRestriction.G.Geo


