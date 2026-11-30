-- Prove2me | Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T06:52:08.456052+00:00
-- url     : https://prove2.me/theorems/22a66721-b5c7-5cc6-a977-658e70a5c265
-- title:
--   Skeleton
-- statement:
--   Definitions and structural lemmas for Skeleton, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/Skeleton.lean

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
namespace PI.UnitaryGroupMassFormula.BetaModX
section Gen
def ModXAbs : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r T' g : ℕ)
    (F' : LFlag S r (T' : E)) (Λ : Submodule (𝓞 E) S.V) (γ : S.V ≃ₗ[E] S.V),
    (∀ (τ : E →+* ℂ) (a : E), τ (star a) = starRingEnd ℂ (τ a)) →
    0 < T' → 3 ≤ g → Submodule.IsLattice E Λ →
    (∀ τ : E →+* ℂ, ∀ w ∈ orth S (Xplus F'), w ∉ Xsp F' → 0 < (τ (S.hT w w)).re) →
    IsAutLam S Λ γ → (Xsp F').map (γ : S.V →ₗ[E] S.V) = Xsp F' → γ F'.fl.z = F'.fl.z →
    (∀ w ∈ Lrep Λ F', γ w - w ∈ Ideal.span {(g : 𝓞 E)} • Λ ⊔ XLam Λ F') →
    ∀ v ∈ orth S (Xsp F'), γ v - v ∈ Xsp F'
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
end Gen
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def IotaSurj : Prop :=
  ∀ (D : D7) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (Λ : Submodule (𝓞 D.host.E) (VS D).V), IsRowLat D F0 Λ →
    ∀ x : Carrier (PD D Λ (lf D F0) u'), ∀ w ∈ Lrep Λ x.1,
      ∃ l ∈ Lrep Λ (lf D F0), l - w ∈ NgX Λ (gS D) (lf D F0) x.1
def XLamSub : Prop :=
  ∀ (D : D7) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (Λ : Submodule (𝓞 D.host.E) (VS D).V), IsRowLat D F0 Λ →
    ∀ y : Carrier (PD D Λ (lf D F0) u'),
      XLam Λ (lf D F0) ≤ Ideal.span {(gS D : 𝓞 D.host.E)} • Λ ⊔ XLam Λ y.1
def PosW : Prop :=
  ∀ (D : D7) (T' : ℕ) (F' : LFlag (hS D) D.R.rS ((T' : ℕ) : D.host.E)) (τ : D.host.E →+* ℂ) (w : (hS D).V),
    0 < T' → w ∈ orth (hS D) (Xplus F') → w ∉ Xsp F' → 0 < (τ ((hS D).hT w w)).re
end D7
end PI.UnitaryGroupMassFormula.BetaModX


