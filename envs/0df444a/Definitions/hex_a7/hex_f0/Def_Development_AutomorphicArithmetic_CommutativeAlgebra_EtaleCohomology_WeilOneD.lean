-- Prove2me | Definitions.hex_a7.hex_f0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_WeilOneD
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_WeilOneD
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:05:30.359902+00:00
-- url     : https://prove2.me/theorems/a7f05161-433a-5798-bf66-346c7aaaccf1
-- title:
--   Weil One D
-- statement:
--   Definitions and structural lemmas for Weil One D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/WeilOneD.lean

import Mathlib
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsProjOver)
namespace UpperTheory.Et
def WeilAt (l : ℕ) [Fact l.Prime] {F : Type} [Field F] [Fintype F] (Ω : Type) [Field Ω] [Algebra F Ω] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of F)) (φ : Ω ≃ₐ[F] Ω) (i : ℕ) : Prop :=
  ∃ (_ : FiniteDimensional ℚ_[l] (HQ l (sch.obj (GlobalTheory.Et.geom Ω p)) i 0)) (P : Polynomial ℚ),
    P.map (algebraMap ℚ ℚ_[l]) = LinearMap.charpoly (galHQ l Ω p i 0 φ⁻¹) ∧
    ∀ z ∈ (P.map (algebraMap ℚ ℂ)).roots, ‖z‖ = (Fintype.card F : ℝ) ^ ((i : ℝ) / 2)
def WeilOneD : Prop := ∀ (l : ℕ) [Fact l.Prime] (F Ω : Type) [Field F] [Fintype F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω],
  IsUnit (l : F) → ∀ (d : ℕ) {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of F)), SmoothOfRelativeDimension d p → IsProjOver p →
  ∀ φ : Ω ≃ₐ[F] Ω, (∀ x, φ x = x ^ Fintype.card F) → ∀ i : ℕ, WeilAt l Ω p φ i
def WeilOneP : Prop := ∀ (l : ℕ) [Fact l.Prime] (F Ω : Type) [Field F] [Fintype F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω],
  IsUnit (l : F) → ∀ {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of F)), Smooth p → IsProjOver p →
  ∀ φ : Ω ≃ₐ[F] Ω, (∀ x, φ x = x ^ Fintype.card F) → ∀ i : ℕ, WeilAt l Ω p φ i
def pwSum {K : Type*} [CommSemiring K] (a : Multiset K) (r : ℕ) : K := (a.map (· ^ r)).sum
end UpperTheory.Et
end


