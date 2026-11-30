-- Prove2me | Definitions.hex_5b.hex_14.Def_Formalism_TruncatedSeriesCounting_LengthQuotientLeOfPowSMul
-- name    : Formalism_TruncatedSeriesCounting_LengthQuotientLeOfPowSMul
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T18:01:58.514167+00:00
-- url     : https://prove2.me/theorems/5b140022-eb8d-5c1c-894c-2c7f6c158782
-- title:
--   Length Quotient Le Of Pow SMul
-- statement:
--   Definitions and structural lemmas for Length Quotient Le Of Pow SMul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/LengthQuotientLeOfPowSMul.lean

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
namespace Formalism.TruncatedSeriesCounting.R9
open PowerSeries
def LengthQuotientLeOfPowSMul : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] (M : Type) [AddCommGroup M]
    [Module O M] [Module.Free O M] [Module.Finite O M] (ℓ : O) (e e' : ℕ) (FFs J : Submodule O M),
    Ideal.span {ℓ ^ e} • FFs ≤ J → Ideal.span {ℓ ^ e'} • (⊤ : Submodule O M) ≤ J →
    Module.length O (M ⧸ J) ≤
      Module.length O (M ⧸ (FFs ⊔ Ideal.span {ℓ ^ e'} • (⊤ : Submodule O M))) +
        ((Module.finrank O M * e : ℕ) : ℕ∞) * Module.length O (O ⧸ Ideal.span {ℓ})
def CancelQ : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] (a : O) (η b : ℕ) (g : PowerSeries O),
    (X : PowerSeries O) ^ η * g ∈ Ideal.span {C a, (X : PowerSeries O) ^ (b + η)} →
      g ∈ Ideal.span {C a, (X : PowerSeries O) ^ b}
def CancelC : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] (a : O) (v t b : ℕ) (g : PowerSeries O), a ≠ 0 → v ≤ t →
    C (a ^ v) * g ∈ Ideal.span {C (a ^ t), (X : PowerSeries O) ^ b} →
      g ∈ Ideal.span {C (a ^ (t - v)), (X : PowerSeries O) ^ b}
def TruncZero : Prop :=
  ∀ (R : Type) [CommRing R] (u π₀ q : R) (ℓ M η y : ℕ), M ≤ y → η ≤ (ℓ - 1) * y →
    (u * π₀ * q ^ (ℓ - 1)) ^ y ∈ Ideal.span {π₀ ^ M * q ^ η}
end Formalism.TruncatedSeriesCounting.R9


