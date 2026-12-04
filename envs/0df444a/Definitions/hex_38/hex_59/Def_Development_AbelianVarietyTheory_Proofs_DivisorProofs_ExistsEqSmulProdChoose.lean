-- Prove2me | Definitions.hex_38.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSmulProdChoose
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSmulProdChoose
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T21:10:19.117409+00:00
-- url     : https://prove2.me/theorems/38591f29-c5d6-5044-ba01-e589550501e0
-- title:
--   Exists Eq Smul Prod Choose
-- statement:
--   Definitions and structural lemmas for Exists Eq Smul Prod Choose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
namespace GlobalTheory.SymCocycleMV
variable {p : ℕ} [hp : Fact p.Prime] {M : Type} [AddCommGroup M] {d : ℕ}
def IsSym (n : Fin d →₀ ℕ) (c : (Fin d →₀ ℕ) → M) : Prop := ∀ a, a ≤ n → c a = c (n - a)
def IsRel (n : Fin d →₀ ℕ) (c : (Fin d →₀ ℕ) → M) : Prop :=
  ∀ a b, a ≠ 0 → b ≠ 0 → a + b ≤ n → a + b ≠ n →
    (∏ i, Nat.choose ((a + b : Fin d →₀ ℕ) i) (a i)) • c (a + b) =
      (∏ i, Nat.choose ((n - a : Fin d →₀ ℕ) i) (b i)) • c a
end GlobalTheory.SymCocycleMV


