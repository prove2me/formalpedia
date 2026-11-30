-- Prove2me | Definitions.hex_7b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BcDatumNatural
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_BcDatumNatural
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T12:09:06.585605+00:00
-- url     : https://prove2.me/theorems/7b457012-2530-4507-9871-0cd8723ebaac
-- title:
--   Bc Datum Natural
-- statement:
--   Definitions and structural lemmas for Bc Datum Natural, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BcDatumNatural.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace GlobalTheory.DescentLocal
abbrev Datum {X U Y : Scheme.{0}} (u : U ⟶ X) (p : Y ⟶ U) :=
  ∀ (T : Scheme.{0}) (a b : T ⟶ U), a ≫ u = b ≫ u → {y : T ⟶ Y // y ≫ p = a} → {y : T ⟶ Y // y ≫ p = b}
variable {X U Y X' : Scheme.{0}} (u : U ⟶ X) (p : Y ⟶ U) (j : X' ⟶ X)
def bcDatum (θ : Datum u p) : Datum (pullback.snd u j) (pullback.snd p (pullback.fst u j)) :=
  fun T a b h y ↦
    ⟨pullback.lift (θ T (a ≫ pullback.fst u j) (b ≫ pullback.fst u j)
        (by rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h])
        ⟨y.1 ≫ pullback.fst p (pullback.fst u j),
          by rw [Category.assoc, pullback.condition, reassoc_of% y.2]⟩).1 b
        (θ T _ _ _ _).2,
      pullback.lift_snd _ _ _⟩
end GlobalTheory.DescentLocal
namespace GlobalTheory.DescentLocal
variable {X U Y X' : Scheme.{0}} (u : U ⟶ X) (p : Y ⟶ U) (j : X' ⟶ X)
def Natural {X U Y : Scheme.{0}} {u : U ⟶ X} {p : Y ⟶ U} (θ : Datum u p) : Prop :=
  ∀ (T T' : Scheme.{0}) (w : T' ⟶ T) (a b : T ⟶ U) (h : a ≫ u = b ≫ u) (y : {y : T ⟶ Y // y ≫ p = a}),
    (θ T' (w ≫ a) (w ≫ b) (by rw [Category.assoc, Category.assoc, h]) ⟨w ≫ y.1, by rw [Category.assoc, y.2]⟩).1 =
      w ≫ (θ T a b h y).1
def Unital {X U Y : Scheme.{0}} {u : U ⟶ X} {p : Y ⟶ U} (θ : Datum u p) : Prop :=
  ∀ (T : Scheme.{0}) (a : T ⟶ U) (y : {y : T ⟶ Y // y ≫ p = a}), θ T a a rfl y = y
def Cocycle {X U Y : Scheme.{0}} {u : U ⟶ X} {p : Y ⟶ U} (θ : Datum u p) : Prop :=
  ∀ (T : Scheme.{0}) (a b c : T ⟶ U) (hab : a ≫ u = b ≫ u) (hbc : b ≫ u = c ≫ u) (y : {y : T ⟶ Y // y ≫ p = a}),
    θ T b c hbc (θ T a b hab y) = θ T a c (hab.trans hbc) y
end GlobalTheory.DescentLocal
namespace GlobalTheory.DescentLocal
variable {X U Y X₁ X₂ X₃ : Scheme.{0}} (u : U ⟶ X) (p : Y ⟶ U) {j₁ : X₁ ⟶ X} {j₂ : X₂ ⟶ X}
  {j₃ : X₃ ⟶ X}
def cmpU (k : X₁ ⟶ X₂) (hk : k ≫ j₂ = j₁) : pullback u j₁ ⟶ pullback u j₂ :=
  pullback.lift (pullback.fst u j₁) (pullback.snd u j₁ ≫ k)
    (by rw [Category.assoc, hk, pullback.condition])
@[reassoc (attr := simp)]
theorem cmpU_fst (k : X₁ ⟶ X₂) (hk : k ≫ j₂ = j₁) :
    cmpU u k hk ≫ pullback.fst u j₂ = pullback.fst u j₁ := pullback.lift_fst _ _ _
def cmpY (k : X₁ ⟶ X₂) (hk : k ≫ j₂ = j₁) :
    pullback p (pullback.fst u j₁) ⟶ pullback p (pullback.fst u j₂) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ cmpU u k hk)
    (by rw [Category.assoc, cmpU_fst, pullback.condition])
end GlobalTheory.DescentLocal


