-- Prove2me | Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
-- name    : Formalism_DistinguishedUnitIdeals_UnivPart
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T18:58:37.15491+00:00
-- url     : https://prove2.me/theorems/df099376-c586-4cc5-bf0e-7f609655de06
-- title:
--   Univ Part
-- statement:
--   Definitions and structural lemmas for Univ Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/UnivPart.lean

import Mathlib
import Definitions.hex_26.hex_00.Def_Formalism_DistinguishedUnitIdeals_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.ExponentWindows
def NbThin {K D : Type} [Field K] [AddCommGroup D] [Module K D] (k : ℤ) : Submodule K D :=
  if k < 0 then ⊥ else ⊤
def NbUp {K D : Type} [Field K] [AddCommGroup D] [Module K D] (b : ℤ) (C : Submodule K D)
    (k : ℤ) : Submodule K D :=
  if k < -b then ⊥ else if k < 0 then C else ⊤
def NbDown {K D : Type} [Field K] [AddCommGroup D] [Module K D] (b : ℤ) (F : Submodule K D)
    (k : ℤ) : Submodule K D :=
  if k < 0 then ⊥ else if k < b then F else ⊤
def IsFilt {K D : Type} [Field K] [AddCommGroup D] [Module K D] (Fil : ℤ → Submodule K D) : Prop :=
  Antitone Fil ∧ (∃ lo : ℤ, Fil lo = ⊤) ∧ (∃ hi : ℤ, Fil hi = ⊥)
def Rounding : Prop :=
  ∀ (K D : Type) [Field K] [AddCommGroup D] [Module K D] (Fil : ℤ → Submodule K D)
    (G S η g b : ℤ), IsFilt Fil → 0 ≤ G → 0 ≤ S → 0 ≤ η → G ≤ g → S ≤ g → η ≤ g → g < b →
    ((∀ u, Fil u ≠ Fil (u + 1) → -G ≤ u ∧ u ≤ G) →
      ∀ i, NbThin (i - g) ≤ Fil (-i) ∧ Fil (-i) ≤ NbThin (i + g)) ∧
    ((∀ u, Fil u ≠ Fil (u + 1) → (b ≤ u ∧ u ≤ b + S) ∨ (-η ≤ u ∧ u ≤ η)) →
      ∀ i, NbUp b (Fil b) (i - g) ≤ Fil (-i) ∧ Fil (-i) ≤ NbUp b (Fil b) (i + g)) ∧
    ((∀ u, Fil u ≠ Fil (u + 1) → (-b - S ≤ u ∧ u ≤ -b) ∨ (-η ≤ u ∧ u ≤ η)) →
      ∀ i, NbDown b (Fil (-η)) (i - g) ≤ Fil (-i) ∧ Fil (-i) ≤ NbDown b (Fil (-η)) (i + g))
def UnivPart : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ →
    ∀ (r m : ℕ) (Up Dn : Finset ℕ) (C F : ℕ → Submodule O (Fin r → O)),
      (∀ s ∈ Up, ∀ v : Fin r → O, ϖ • v ∈ C s → v ∈ C s) →
      (∀ s ∈ Dn, ∀ v : Fin r → O, ϖ • v ∈ F s → v ∈ F s) →
      (∀ s ∈ Up, r ≤ Module.finrank O (C s) + m) → (∀ s ∈ Dn, Module.finrank O (F s) ≤ m) →
      ∃ L'' Lrest : Submodule O (Fin r → O), IsCompl L'' Lrest ∧ (∀ s ∈ Up, L'' ≤ C s) ∧
        (∀ s ∈ Dn, F s ≤ Lrest) ∧ Module.finrank O Lrest ≤ m * (Up.card + Dn.card)
def Descent : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (ϖ : O), Irreducible ϖ →
    ∀ (φ : PowerSeries O →ₐ[O] PowerSeries O) (d : ℕ), 1 ≤ d → UnitDist ϖ d (φ PowerSeries.X) →
      ∀ (c : O) (f g : PowerSeries O),
        φ f ∈ Ideal.span {PowerSeries.C c, φ g} → f ∈ Ideal.span {PowerSeries.C c, g}
end Formalism.ExponentWindows


