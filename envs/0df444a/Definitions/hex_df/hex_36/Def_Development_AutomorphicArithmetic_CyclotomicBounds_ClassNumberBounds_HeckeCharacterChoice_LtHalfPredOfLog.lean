-- Prove2me | Definitions.hex_df.hex_36.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_LtHalfPredOfLog
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_LtHalfPredOfLog
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T12:59:12.189687+00:00
-- url     : https://prove2.me/theorems/df36f5a0-fd9d-4265-832a-3b1abe48e4d5
-- title:
--   Lt Half Pred Of Log
-- statement:
--   Definitions and structural lemmas for Lt Half Pred Of Log, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/LtHalfPredOfLog.lean

import Definitions.hex_5d.hex_b8.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_OddRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace KStar.Choice
structure RootData (S L : Finset ℕ) (ν o : ℕ → ℕ) : Prop where
  prime_small : ∀ l ∈ S, l.Prime
  nu_two : 0 < ν 2
  one_lt : ∀ l, l.Prime → ν l = 0 → 1 < o l
  unramified : ∀ l, l.Prime → l ≠ 2 → l ∉ S → l ∉ L → ν l = 0 ∧ o l = l - 1
  large : ∀ l ∈ L, ν l = 0 ∧ (l - 1) / 2 ≤ o l
  small : ∀ l ∈ S, o l ∣ l - 1
example : RootData {2} ∅ (fun l => if l = 2 then 1 else 0) (fun l => l - 1) where
  prime_small := by simp [Nat.prime_two]
  nu_two := by simp
  one_lt := fun l hl h => by
    have h2 : l ≠ 2 := by rintro rfl; simp at h
    have := hl.two_le; omega
  unramified := fun l _ h _ _ => by simp [h]
  large := by simp
  small := by simp
end KStar.Choice


