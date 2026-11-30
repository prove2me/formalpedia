-- Prove2me | Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
-- name    : Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:07:11.020119+00:00
-- url     : https://prove2.me/theorems/96560009-5c6f-5b4f-9509-a68d3f60ba4a
-- title:
--   Nonempty Equiv Of Card Hom
-- statement:
--   Definitions and structural lemmas for Nonempty Equiv Of Card Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/NonemptyEquivOfCardHom.lean

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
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
def QFGroup.IsDerAtOne {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] (Γ : QFGroup R T)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {x : Spec (CommRingCat.of R) ⟶ S}
    (i : Γ.G.left ⟶ G.left) {L : Type} [AddCommGroup L] [Module R L] (M : LieModel G x L) (N : ℕ)
    (f : T → R) (w : Module.Dual R L) : Prop :=
  ∃ s : Γ(Γ.G.left, ⊤), Γ.HasValues s f ∧ ∀ e : L,
    ∃ v : Spec (CommRingCat.of (DualNumber (R ⧸ Ideal.span {(N : R)}))) ⟶ Γ.G.left,
      v ≫ Γ.G.hom = Spec.map (CommRingCat.ofHom ((algebraMap (R ⧸ Ideal.span {(N : R)})
        (DualNumber (R ⧸ Ideal.span {(N : R)}))).comp (Ideal.Quotient.mk _))) ∧
      v ≫ i = Spec.map (CommRingCat.ofHom (dualMap (Ideal.Quotient.mk (Ideal.span {(N : R)})))) ≫ (M.pt e).left ∧
      valAt v ⊤ le_top s = TrivSqZeroExt.inl (Ideal.Quotient.mk (Ideal.span {(N : R)}) (f 1)) +
        TrivSqZeroExt.inr (Ideal.Quotient.mk (Ideal.span {(N : R)}) (w e))
def LemmaBT : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] (T : Type) [CommGroup T] [Finite T]
    (Γ : QFGroup R T) (S : Scheme.{0}) (G : Over S) [GrpObj G] [IsCommMonObj G] (x : Spec (CommRingCat.of R) ⟶ S)
    (N : ℕ) (i : Γ.G.left ⟶ G.left), Γ.IsTorsionAlong G x N i → Smooth G.hom →
    IsHopfOrder (Γ.btOrder ⊤) ∧
    (∃ j : Γ.G.left ⟶ Spec (CommRingCat.of (Γ.btOrder ⊤)), Γ.IsEmb (Γ.btOrder ⊤) j ∧ IsOpenImmersion j ∧
      Γ.TranslatesCover (Γ.btOrder ⊤) j ⊤ ∧ (IsProper (pullback.snd G.hom x) → IsIso j)) ∧
    (IsUnit (N : R) → Γ.btOrder ⊤ = ⊤) ∧
    (∀ (a : G ⟶ G) [IsMonHom a] (α : T →* T), (∀ t, (Γ.pt (α t)).left ≫ i = (Γ.pt t).left ≫ i ≫ a.left) →
      ∀ f ∈ Γ.btOrder ⊤, (fun t => f (α t)) ∈ Γ.btOrder ⊤) ∧
    (∀ (R' : Type) [CommRing R'] [IsDomain R'] [Algebra R R'] (Γ' : QFGroup R' T) (F : Γ'.G.left ⟶ Γ.G.left),
      Γ'.IsBaseChange Γ (algebraMap R R') F →
      ∃ e : R' ⊗[R] (Γ.btOrder ⊤) ≃ₐ[R'] Γ'.btOrder ⊤,
        ∀ (a : Γ.btOrder ⊤) (t : T), (e (1 ⊗ₜ a)).1 t = algebraMap R R' (a.1 t)) ∧
    ∀ (L : Type) [AddCommGroup L] [Module R L] (M : LieModel G x L),
      ∃ θ : Module.Dual R L →ₗ[R] omega (Γ.btOrder ⊤),
        (Function.Surjective θ ∧ ∀ (f : augIdeal (Γ.btOrder ⊤)) (w : Module.Dual R L),
          θ w = (augIdeal (Γ.btOrder ⊤)).toCotangent f ↔ Γ.IsDerAtOne i M N (f.1.1 : T → R) w) ∧
        (∀ w, θ w = 0 ↔ ∃ u, w = N • u) ∧
        ∀ (χ : T →* Rˣ) (w : Module.Dual R L), Γ.IsHT i M N χ w → θ w = dlogChar (Γ.btOrder ⊤) χ
end GlobalTheory.CompanionTheory.Ar.BT


