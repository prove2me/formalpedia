-- Prove2me | Definitions.hex_68.hex_e9.Def_Formalism_DistinguishedUnitIdeals_AprimeCuts
-- name    : Formalism_DistinguishedUnitIdeals_AprimeCuts
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T19:42:38.409366+00:00
-- url     : https://prove2.me/theorems/68e916cb-9a99-4faf-b826-a2ab0e7b4f68
-- title:
--   Aprime Cuts
-- statement:
--   Definitions and structural lemmas for Aprime Cuts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/AprimeCuts.lean

import Mathlib
import Definitions.hex_26.hex_00.Def_Formalism_DistinguishedUnitIdeals_Statement
import Definitions.hex_3f.hex_27.Def_Formalism_TruncatedSeriesCounting_AprimeArith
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
def AprimeCuts : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ℓ : ℕ, 11 ≤ ℓ →
    ∀ (n j : ℕ) [NeZero n] (size : ZMod n → ℕ) (b w S η : ℕ) (rr : ℝ),
      1 ≤ j → j + 1 ≤ n →
      (∀ i, (b ≤ size i ∧ size i ≤ b + η) ∨ size i ≤ w) →
      C * ((j : ℝ) + 1) * ((w + S + η : ℕ) + 1 : ℝ) ≤ b →
      (∀ a : ZMod n, (b ≤ size a ∧ size a ≤ b + η) → ∀ k : ℕ, 1 ≤ k → k ≤ j →
        (b ≤ size (a - k) ∧ size (a - k) ≤ b + η) →
        ∀ k' : ℕ, 1 ≤ k' → k' ≤ j → ¬ (b ≤ size (a - k - k') ∧ size (a - k - k') ≤ b + η)) →
      rr ≤ 20 * (((w + S + η : ℕ) : ℝ) / ℓ + ((b + η + S : ℕ) : ℝ) / ((ℓ : ℝ) - 1) ^ (j + 1) +
        Real.logb ℓ (b + η + S : ℕ) + 1) →
      ∃ (cuts : Finset (ZMod n)) (ell : ZMod n → ℕ), cuts.Nonempty ∧
        ∀ c ∈ cuts,
          (∀ k : ℕ, 1 ≤ k → k ≤ j → ¬ (b ≤ size (c + k) ∧ size (c + k) ≤ b + η)) ∧
          j ≤ ell c ∧ ell c ≤ 3 * j + 1 ∧ c - (ell c : ZMod n) ∈ cuts ∧
          (∀ k : ℕ, 1 ≤ k → k < ell c → c - k ∉ cuts) ∧
          ((Finset.range (ell c)).filter
            (fun k : ℕ => b ≤ size (c - (k : ZMod n)) ∧ size (c - (k : ZMod n)) ≤ b + η)).card ≤ 2 ∧
          (∀ k : ℕ, k < ell c → (b ≤ size (c - k) ∧ size (c - k) ≤ b + η) →
            max (w + S + η) 1 < size (c - k)) ∧
          (∀ k k' : ℕ, k < ell c → k' < k →
            (b ≤ size (c - k) ∧ size (c - k) ≤ b + η) →
            (b ≤ size (c - k') ∧ size (c - k') ≤ b + η) →
            (size (c - k') : ℝ) < ℓ * size (c - k) ∧ (size (c - k') : ℝ) ≤ ℓ * size (c - k) / 2 ∧
            Formalism.TruncatedSeriesCounting.WachCoordinates.a0E ℓ (max (w + S + η) 1) (b + η + S) j (3 * j + 1) rr <
              (size (c - k) : ℝ) / 2)
end Formalism.ExponentWindows


