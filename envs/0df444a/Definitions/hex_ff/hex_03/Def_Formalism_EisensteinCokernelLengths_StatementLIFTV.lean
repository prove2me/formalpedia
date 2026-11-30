-- Prove2me | Definitions.hex_ff.hex_03.Def_Formalism_EisensteinCokernelLengths_StatementLIFTV
-- name    : Formalism_EisensteinCokernelLengths_StatementLIFTV
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T17:09:06.058356+00:00
-- url     : https://prove2.me/theorems/ff0336bd-12bb-4e6c-9ef0-5f9fd2737cd4
-- title:
--   Statement LIFTV
-- statement:
--   Definitions and structural lemmas for Statement LIFTV, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/StatementLIFTV.lean

import Mathlib
import Definitions.hex_ef.hex_80.Def_Formalism_LagrangeIdealLifts_Statement
import Definitions.hex_a9.hex_fc.Def_Formalism_WindowSums_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.ZetaNonvanishing.LIFTV
def LagrangeIdealSg : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (R : Type) [CommRing R] [IsDomain R] (sg : ℕ) (S₁ S₂ : Finset ℤ)
    (c : ℤ → R), Disjoint S₁ S₂ →
    (∀ a ∈ S₁, ∀ b ∈ S₁ ∪ S₂, a ≠ b →
      Associated (c a - c b) ((ℓ : R) ^ (sg + padicValInt ℓ (a - b)))) →
    Polynomial.C ((ℓ : R) ^ (S₁.sup fun a =>
        (∑ b ∈ S₂, (sg + padicValInt ℓ (a - b))) + ∑ a' ∈ S₁.erase a, (sg + padicValInt ℓ (a - a')))) ∈
      Ideal.span ({∏ a ∈ S₁, (Polynomial.X - Polynomial.C (c a)),
        ∏ b ∈ S₂, (Polynomial.X - Polynomial.C (c b))} : Set (Polynomial R))
def WindowDiff : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (a₀ : ℤ) (y D : ℕ) (S : Finset ℤ) (a : ℤ),
    S ⊆ Finset.Icc a₀ (a₀ + y) → (∀ b ∈ S, |a - b| ≤ D) →
    ((∑ b ∈ S.erase a, padicValInt ℓ (a - b) : ℕ) : ℝ) ≤ ((y : ℝ) + 1) / ((ℓ : ℝ) - 1) + Real.logb ℓ D
end Formalism.ZetaNonvanishing.LIFTV


