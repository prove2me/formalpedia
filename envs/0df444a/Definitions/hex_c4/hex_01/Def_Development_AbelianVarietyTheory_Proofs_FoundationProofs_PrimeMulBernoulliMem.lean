-- Prove2me | Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeMulBernoulliMem
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeMulBernoulliMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:45:51.982344+00:00
-- url     : https://prove2.me/theorems/c40152f8-7c48-47b2-990d-baed0ae6383f
-- title:
--   Prime Mul Bernoulli Mem
-- statement:
--   Definitions and structural lemmas for Prime Mul Bernoulli Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeMulBernoulliMem.lean

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
namespace GlobalTheory.EisCong
variable {K : Type} [Field K] [CharZero K]
def pInt (p : ℕ) [Fact p.Prime] (K : Type) [Field K] : Subring K where
  carrier := {x | ∃ D : ℕ, ¬ p ∣ D ∧ IsIntegral ℤ ((D : K) * x)}
  mul_mem' := by
    rintro x y ⟨D, hD, hx⟩ ⟨E, hE, hy⟩
    refine ⟨D * E, fun h => ((Fact.out : p.Prime).dvd_mul.1 h).elim hD hE, ?_⟩
    have : ((D * E : ℕ) : K) * (x * y) = ((D : K) * x) * ((E : K) * y) := by push_cast; ring
    rw [this]; exact hx.mul hy
  one_mem' := ⟨1, (Fact.out : p.Prime).not_dvd_one, by simpa using isIntegral_one⟩
  add_mem' := by
    rintro x y ⟨D, hD, hx⟩ ⟨E, hE, hy⟩
    refine ⟨D * E, fun h => ((Fact.out : p.Prime).dvd_mul.1 h).elim hD hE, ?_⟩
    have : ((D * E : ℕ) : K) * (x + y) = (E : K) * ((D : K) * x) + (D : K) * ((E : K) * y) := by
      push_cast; ring
    rw [this]
    exact ((isIntegral_natCast E).mul hx).add ((isIntegral_natCast D).mul hy)
  zero_mem' := ⟨1, (Fact.out : p.Prime).not_dvd_one, by simpa using isIntegral_zero⟩
  neg_mem' := by
    rintro x ⟨D, hD, hx⟩
    exact ⟨D, hD, by rw [mul_neg]; exact hx.neg⟩
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.EisCong


