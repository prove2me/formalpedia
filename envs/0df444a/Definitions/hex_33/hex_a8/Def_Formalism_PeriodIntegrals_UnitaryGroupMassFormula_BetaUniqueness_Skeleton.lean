-- Prove2me | Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T18:33:11.012527+00:00
-- url     : https://prove2.me/theorems/33a885e3-d231-456c-b147-f80badad777d
-- title:
--   Skeleton
-- statement:
--   Definitions and structural lemmas for Skeleton, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/Skeleton.lean

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace PI.UnitaryGroupMassFormula.BetaLUniq
section Gen
def GramNondeg : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) (Λ : Submodule (𝓞 E) S.V) {r : ℕ} {T T' : E} (F : LFlag S r T) (F' : LFlag S r T'),
    Submodule.IsLattice E Λ → IsLift Λ F → IsLift Λ F' → Gval F F' ≠ 0 →
      finrank E (UUE Λ F F') = 2 * r + 2 ∧ UUE Λ F F' ⊓ orth S (UUE Λ F F') = ⊥
def AgreeOnH : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) (Λ : Submodule (𝓞 E) S.V) {r : ℕ} {T T' : E} (F : LFlag S r T) (F' F'' : LFlag S r T')
    (β₁ β₂ : S.V ≃ₗ[E] S.V) (k : ℕ), Submodule.IsLattice E Λ → IsLift Λ F → IsLift Λ F'' →
    finrank E S.V = k + 2 * r + 1 →
    (finrank E (UUE Λ F F') = 2 * r + 2 ∧ UUE Λ F F' ⊓ orth S (UUE Λ F F') = ⊥) →
    (finrank E (UUE Λ F F'') = 2 * r + 2 ∧ UUE Λ F F'' ⊓ orth S (UUE Λ F F'') = ⊥) →
    s0 Λ F F' F'' β₁ k = 1 → s0 Λ F F' F'' β₂ k = 1 →
      ∀ x ∈ Hp Λ F F', β₂ x - β₁ x ∈ Xsp F''
def EigenOne {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} (Λ : Submodule (𝓞 E) S.V) {r : ℕ} {T T' : E} (F : LFlag S r T)
    (F' : LFlag S r T') (β₁ β₂ : S.V ≃ₗ[E] S.V) : Prop :=
  ∀ v ∈ orth S (Xplus F'), v ∉ Xsp F' → (∀ h ∈ Hp Λ F F', S.hT h v = 0) →
    ∀ μ : E, β₁.symm (β₂ v) - μ • v ∈ Xsp F' → μ = 1
def LineReduce : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) (Λ : Submodule (𝓞 E) S.V) {r : ℕ} {T T' : E} (F : LFlag S r T) (F' F'' : LFlag S r T')
    (β₁ β₂ : S.V ≃ₗ[E] S.V) (k : ℕ), finrank E S.V = k + 2 * r + 1 →
    (finrank E (UUE Λ F F') = 2 * r + 2 ∧ UUE Λ F F' ⊓ orth S (UUE Λ F F') = ⊥) →
    (∀ w ∈ orth S (Xplus F'), S.hT w w = 0 → w ∈ Xsp F') →
    β₁ ∈ Formalism.HermitianLatticesTheory.isom S.hT → β₂ ∈ Formalism.HermitianLatticesTheory.isom S.hT →
    (∀ j, (Xflag F' j).map (β₁ : S.V →ₗ[E] S.V) = Xflag F'' j) →
    (∀ j, (Xflag F' j).map (β₂ : S.V →ₗ[E] S.V) = Xflag F'' j) →
    β₁ F'.fl.z = F''.fl.z → β₂ F'.fl.z = F''.fl.z →
    (∀ x ∈ Hp Λ F F', β₂ x - β₁ x ∈ Xsp F'') →
    EigenOne Λ F F' β₁ β₂ →
      ∀ x ∈ orth S (Xsp F'), β₂ x - β₁ x ∈ Xsp F''
end Gen
section D7
open PI.BetaLUniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def WAniso : Prop :=
  ∀ (D : D7) (u' : D.what₂.Word) (F' : Fl D (Tu D u')) (w : (hS D).V),
    w ∈ orth (hS D) (Xplus F') → (hS D).hT w w = 0 → w ∈ Xsp F'
def EigenvalueLastLineOne : Prop :=
  ∀ (D : D7) (u u' : D.what₂.Word),
  ∀ (Λ : Lt D) (F : Fl D (Tu D u)) (F' F'' : Fl D (Tu D u')) (β₁ β₂ : (hS D).V ≃ₗ[D.host.E] (hS D).V),
    FixedHyp D Λ F → IsTerm Λ (gS D) F F' → IsTerm Λ (gS D) F F'' → IsGeneric Λ (gS D) F F' →
    IsGeneric Λ (gS D) F F'' → IsPair Λ F F' F'' β₁ (gS D) → IsPair Λ F F' F'' β₂ (gS D) →
    Lat.s0 Λ F F' F'' β₁ D.R.k = 1 → Lat.s0 Λ F F' F'' β₂ D.R.k = 1 →
      EigenOne Λ F F' β₁ β₂
end D7
end PI.UnitaryGroupMassFormula.BetaLUniq


