-- Prove2me | Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:00:38.67813+00:00
-- url     : https://prove2.me/theorems/b6b6e71e-4a44-57a1-b3fe-029985f50137
-- title:
--   Splits
-- statement:
--   Definitions and structural lemmas for Splits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/Splits.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace CrystallineSemistableComparison.R
variable {S : Type} [CommRing S]
variable (S) in

def Aic : Prop := ∀ P : Polynomial S, P.Monic → 0 < P.natDegree → ∃ x, P.IsRoot x
def Val (ϖ : S) : Prop := ∀ f g : S, (∃ N : ℕ, ϖ ^ N ∈ Ideal.span {f, g}) →
  ∃ e : S, IsIdempotentElem e ∧ e * f ∈ Ideal.span {g} ∧ (1 - e) * g ∈ Ideal.span {f}
variable (S) in

def Val0 : Prop := ∀ f g : S, ∃ e : S, IsIdempotentElem e ∧ e * f ∈ Ideal.span {g} ∧ (1 - e) * g ∈ Ideal.span {f}
def Val2 (ϖ : S) : Prop := ∀ f g : S, ∃ e : S, IsIdempotentElem e ∧ e * f ∈ Ideal.span {g, ϖ ^ 2} ∧
  (1 - e) * g ∈ Ideal.span {f, ϖ ^ 2}
def Dich (ϖ : S) : Prop := ∀ f g : S, (∃ N : ℕ, ϖ ^ N ∈ Ideal.span {f, g}) → g ∣ f ∨ f ∣ g
variable (S) in

def Loc : Prop := ∀ f : S, ∃ e : S, IsIdempotentElem e ∧ e ∈ Ideal.span {f} ∧ 1 - e ∈ Ideal.span {1 - f}
def compI (P : Ideal S) : Ideal S := Ideal.span {e | IsIdempotentElem e ∧ e ∈ P}
def Step (ϖ : S) : Prop := ∀ (Q : Polynomial S) (n : ℕ), Q.Monic → 0 < Q.natDegree → ϖ ^ n ∣ Q.eval 0 →
  ∃ z, ϖ ^ (n + 1) ∣ Q.eval z ∧ ϖ ^ n ∣ z ^ Q.natDegree
def Roots (ϖ : S) : Prop := ∀ (f : S) (N i : ℕ), f ∣ ϖ ^ N → 0 < i → ∃ (r : S) (u : Sˣ), f = u * r ^ i
def Splits (U : Scheme.{0}) : Prop := ∀ (Y : Scheme.{0}) (f : Y ⟶ U), Etale f → Surjective f → ∃ s : U ⟶ Y, s ≫ f = 𝟙 U
def SecOn {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of S)) (e : S) : Prop :=
  ∃ s : Spec (CommRingCat.of (Localization.Away e)) ⟶ Y, s ≫ f = Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away e)))
variable (S) in

def TF : Prop := ∀ k : ℕ, k ≠ 0 → (k : S) ∈ nonZeroDivisors S
def PdI (I : Ideal S) : Prop := ∀ x ∈ I, ∀ k : ℕ, k ≠ 0 → ∃ y ∈ I, (k.factorial : S) * y = x ^ k
def IsPd {E : Type} [CommRing E] (π : S →+* E) (I : Ideal S) {J : Ideal E} (δ : DividedPowers J) : Prop :=
  J = I.map π ∧ ∀ (k : ℕ) (x y : S), x ∈ I → (k.factorial : S) * y = x ^ k → δ.dpow k (π x) = π y
end CrystallineSemistableComparison.R


