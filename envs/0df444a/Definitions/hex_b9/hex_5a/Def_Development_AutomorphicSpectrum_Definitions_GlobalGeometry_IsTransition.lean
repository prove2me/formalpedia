-- Prove2me | Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:28:12.756882+00:00
-- url     : https://prove2.me/theorems/b95acc79-45aa-5a06-8269-1de07f8ef37e
-- title:
--   Is Transition
-- statement:
--   Definitions and structural lemmas for Is Transition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsTransition.lean

import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Fl
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
def tauE {l : Level H} (c : Coeff l) (τ : E →+* ℂ) : E →+* c.F := (τ.codRestrict c.F.toSubfield (c.conj τ) :)
def IsLocBasis (O : Type) [CommRing O] {M : Type} [AddCommGroup M] [Module O M] (p : ℕ) {I : Type} (x : I → M) : Prop :=
  LinearIndependent O x ∧ ∃ n : ℕ, ¬ p ∣ n ∧ ∀ y, n • y ∈ Submodule.span O (Set.range x)
def gramE (D : Datum H) {I : Type} (x : I → D.La) : Matrix I I E := Matrix.of fun m n => sesq D (x m) (x n)
def IsTransition (D : Datum H) {I : Type} [Fintype I] (x e : I → D.La) (T : Matrix I I E) : Prop :=
  ∀ m y, sesq D (x m) y = ∑ n, T m n * sesq D (e n) y
def sgnRt (H : Host E) (b : Bool) : ℂ := if b then H.rt0 else -H.rt0
def IsPure {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {P : D.La →+ (Fin g → ℂ)} (hP : IsPeriod D ty P) {p q : ℕ}
    (x : Fin p ⊕ Fin q → D.La) : Prop :=
  (∀ a, x (.inl a) ∈ PureType.lat hP (sgnRt H true)) ∧ ∀ j, x (.inr j) ∈ PureType.lat hP (sgnRt H false)
end GlobalTheory.CompanionTheory.Ar.Fl


