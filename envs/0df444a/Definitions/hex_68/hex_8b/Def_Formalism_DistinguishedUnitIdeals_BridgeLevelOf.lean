-- Prove2me | Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
-- name    : Formalism_DistinguishedUnitIdeals_BridgeLevelOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T23:44:55.005751+00:00
-- url     : https://prove2.me/theorems/688bfd3e-b649-483c-b8f9-c1a01a3fefb9
-- title:
--   Bridge Level Of
-- statement:
--   Definitions and structural lemmas for Bridge Level Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/BridgeLevelOf.lean

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.ExponentWindows.G
structure BridgeItems {O : Type} [CommRing O] {B : E.Base O} {n : ℕ} {V : Type} [AddCommGroup V]
    [Module (PowerSeries O) V] {L : E.Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
    {S : E.LevelData L c ell Λ r} {LL : Type} [Field LL] [Algebra O LL]
    {Ks : ℕ → Type} [∀ s, CommRing (Ks s)] [∀ s, Algebra LL (Ks s)] {Δ D : Type}
    [AddCommGroup D] [Module LL D] (R : LevelModel S LL Ks Δ D) (ϖ : O) (η : ℕ)
    (kind : ℕ → Kind) (b : ℕ → ℕ) (lam : Fin r → D) (U : ℕ → Submodule O (Fin r → O)) : Prop where

  frac : IsFractionRing O LL

  kind_eq : ∀ s < ell, R.kind s = kind s

  b_eq : ∀ s < ell, R.b s = b s

  η_eq : R.η = η

  k1b : R.K1b

  unitsAt : R.UnitsAt

  compl : R.Compl ϖ

  locLIs : R.LocLIs lam

  lamInd : LinearIndependent LL lam

  lamSpan : Submodule.span LL (Set.range lam) = ⊤

  uIs : ∀ s < ell, ∀ v : Fin r → O,
    v ∈ U s ↔ ∑ k, algebraMap O LL (v k) • lam k ∈ UOf (kind s) (b s) η (R.Fil s)
def BridgeLevelOf : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ →
    ∀ (B : E.Base O) (n : ℕ) (V : Type) [AddCommGroup V] [Module (PowerSeries O) V]
    (L : E.Lat B n V) (c : ZMod n) (ell : ℕ) (H : ℕ → ℕ) (r : ℕ)
    (S : E.LevelData L c ell (abelian₂ B.p H ell) r) (LL : Type) [Field LL] [Algebra O LL]
    (Ks : ℕ → Type) [∀ s, CommRing (Ks s)] [∀ s, Algebra LL (Ks s)] (Δ D : Type)
    [AddCommGroup D] [Module LL D] (R : LevelModel S LL Ks Δ D) (η : ℕ) (kind : ℕ → Kind)
    (b : ℕ → ℕ) (lam : Fin r → D) (U : ℕ → Submodule O (Fin r → O)),
    BridgeItems R ϖ η kind b lam U →
    ∀ s < ell, ∀ y : Fin r → PowerSeries O,
      S.locL s y ∈ S.Nb s ↔ LevelCond ϖ (B.p s) (H s) (b s) (kind s) (U s) y
def BridgeSatOf : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ →
    ∀ (B : E.Base O) (n : ℕ) (V : Type) [AddCommGroup V] [Module (PowerSeries O) V]
    (L : E.Lat B n V) (c : ZMod n) (ell : ℕ) (H : ℕ → ℕ) (r : ℕ)
    (S : E.LevelData L c ell (abelian₂ B.p H ell) r) (LL : Type) [Field LL] [Algebra O LL]
    (Ks : ℕ → Type) [∀ s, CommRing (Ks s)] [∀ s, Algebra LL (Ks s)] (Δ D : Type)
    [AddCommGroup D] [Module LL D] (R : LevelModel S LL Ks Δ D) (η : ℕ) (kind : ℕ → Kind)
    (b : ℕ → ℕ) (lam : Fin r → D) (U : ℕ → Submodule O (Fin r → O)),
    BridgeItems R ϖ η kind b lam U → ∀ s < ell, Saturated ϖ (U s)
def BridgeOf : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ →
    ∀ (B : E.Base O) (n : ℕ) (V : Type) [AddCommGroup V] [Module (PowerSeries O) V]
    (L : E.Lat B n V) (c : ZMod n) (ell : ℕ) (H : ℕ → ℕ) (r : ℕ)
    (S : E.LevelData L c ell (abelian₂ B.p H ell) r) (LL : Type) [Field LL] [Algebra O LL]
    (Ks : ℕ → Type) [∀ s, CommRing (Ks s)] [∀ s, Algebra LL (Ks s)] (Δ D : Type)
    [AddCommGroup D] [Module LL D] (R : LevelModel S LL Ks Δ D) (η : ℕ) (kind : ℕ → Kind)
    (b : ℕ → ℕ) (lam : Fin r → D) (U : ℕ → Submodule O (Fin r → O)),
    BridgeItems R ϖ η kind b lam U → S.Bridge ϖ H b kind U
end Formalism.ExponentWindows.G


