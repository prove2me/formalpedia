-- Prove2me | Definitions.hex_1d.hex_60.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
-- name    : Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:08:23.113892+00:00
-- url     : https://prove2.me/theorems/1d605be2-ed82-55f9-b0e2-9fe25ba8f4ac
-- title:
--   HTChart Exists
-- statement:
--   Definitions and structural lemmas for HTChart Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/HTChartExists.lean

import Mathlib
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_3e.hex_a5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsCompactUnitaryPointsAtPlaceFstMemCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.BT
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
def IsHTChartOf {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] {E : Type} [Field E] [NumberField E]
    {c : E ≃+* E} {p n N : ℕ} {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module R Ω] [IsScalarTower R K Ω]
    (D : HT.HTChart R K c p n N Ω) {T : Type} [CommGroup T] (Γ : QFGroup R T) {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {x : Spec (CommRingCat.of R) ⟶ S} (i : Γ.G.left ⟶ G.left) {L : Type} [AddCommGroup L] [Module R L]
    (M : LieModel G x L) (ρ : 𝓞 E →+* Module.End R L) (j : Module.Dual R L →ₗ[R] Ω)
    (π : Multiplicative (Fin N → 𝓞 E) →* T) (ζ : Rˣ) : Prop :=
  D.om = LinearMap.range j ∧
  (∀ a w, D.ρΩ a (j w) = j (w ∘ₗ ρ (RingOfIntegers.mapRingEquiv c a))) ∧
  ∀ y, ∃ (χ : T →* Rˣ) (w : Module.Dual R L), (∀ z, χ (π (Multiplicative.ofAdd z)) = ζ ^ (D.e y z).val) ∧
    D.h y = j w ∧ Γ.IsHT i M (p ^ n) χ w
def HTChartExists : Prop :=
  ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] [CharZero R] [Field K]
    [Algebra R K] [IsFractionRing R K] (E : Type) [Field E] [NumberField E] (c : E ≃+* E) (p n N : ℕ) [Fact p.Prime]
    (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (S : Scheme.{0}) (G : Over S) [GrpObj G] [IsCommMonObj G]
    (x : Spec (CommRingCat.of R) ⟶ S) (i : Γ.G.left ⟶ G.left), Γ.IsTorsionAlong G x (p ^ n) i → Smooth G.hom →
    ∀ (act : 𝓞 E → (G ⟶ G)), (∀ a, IsMonHom (act a)) →
    ∀ (L : Type) [AddCommGroup L] [Module R L] (M : LieModel G x L) (ρ : 𝓞 E →+* Module.End R L), M.IsActOf act ρ →
    ∀ (Ω : Type) [AddCommGroup Ω] [Module K Ω] [Module R Ω] [IsScalarTower R K Ω] (j : Module.Dual R L →ₗ[R] Ω),
      IsBaseChange K j →
    ∀ (π : Multiplicative (Fin N → 𝓞 E) →* T), Function.Surjective π →
      (∀ y, π (Multiplicative.ofAdd y) = 1 ↔ ∃ y', y = (p ^ n) • y') →
      (∀ (a : 𝓞 E) y, (Γ.pt (π (Multiplicative.ofAdd (a • y)))).left ≫ i =
        (Γ.pt (π (Multiplicative.ofAdd y))).left ≫ i ≫ (act a).left) →
    ∀ (ζ : Rˣ), ζ ^ (p ^ n) = 1 →
    ∀ (e : (Fin N → 𝓞 E) →+ (Fin N → 𝓞 E) →+ ZMod (p ^ n)), (∀ y, e y y = 0) →
      (∀ (a : 𝓞 E) (y z : Fin N → 𝓞 E), e (a • y) z = e y (RingOfIntegers.mapRingEquiv c a • z)) →
      (∀ φ : (Fin N → 𝓞 E) →+ ZMod (p ^ n), ∃ y, e y = φ) → (∀ y, e y = 0 → ∃ y', y = (p ^ n) • y') →
    ∃ D : HT.HTChart R K c p n N Ω, D.e = e ∧ IsHTChartOf D Γ i M ρ j π ζ
end GlobalTheory.CompanionTheory.Ar.BT


