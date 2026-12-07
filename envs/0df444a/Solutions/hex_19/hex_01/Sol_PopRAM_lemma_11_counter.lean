-- Prove2me | solution 1 for PopRAM.lemma_11_counter
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:58:13.998499+00:00
-- url     : https://prove2.me/submissions/97913534-6f71-4a89-9071-194a6e2ce163

import Mathlib
import Definitions.hex_e2.hex_0f.Def_PopRAM_Countdown


open PopRAM

theorem popram_ofNat_succ_sub_one (w n : ℕ) :
    BitVec.ofNat w (n + 1) - 1 = BitVec.ofNat w n := by
  simp [BitVec.ofNat_add]

theorem popram_zero_sub_one (w : ℕ) : BitVec.ofNat w 0 - 1 = BitVec.allOnes w := by
  simp [BitVec.neg_one_eq_allOnes]

theorem popram_toInt_ofNat (w n : ℕ) (hw : 1 ≤ w) (hn : n < 2 ^ (w - 1)) :
    (BitVec.ofNat w n).toInt = n := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hlt : n < 2 ^ w := by omega
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, if_pos (by omega)]

theorem popram_allOnes_toInt (w : ℕ) (hw : 1 ≤ w) : (BitVec.allOnes w).toInt = -1 := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  simp

theorem popram_iter (w v k : ℕ) (hk : k ≤ v) :
    (fun x : BitVec w => x - 1)^[k] (BitVec.ofNat w v) = BitVec.ofNat w (v - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have : v - k = (v - (k + 1)) + 1 := by omega
    rw [this, popram_ofNat_succ_sub_one]

theorem popram_countdown (w : ℕ) (hw : 1 ≤ w) (k : ℕ) (hk : k < 2 ^ (w - 1)) :
    ∀ (f a d : ℕ), k + 1 ≤ f →
    countdown f (BitVec.ofNat w k) a d = (a + k, d + k + 1, BitVec.allOnes w) := by
  induction k with
  | zero =>
    intro f a d hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [countdown, popram_zero_sub_one, popram_allOnes_toInt w hw]
    simp
  | succ k ih =>
    intro f a d hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [countdown, popram_ofNat_succ_sub_one, popram_toInt_ofNat w k hw (by omega)]
    simp only [Nat.cast_nonneg, if_true]
    rw [ih (by omega) f (a + 1) (d + 1) (by omega)]
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, trivial⟩

theorem solution (w v : ℕ) (hw : 1 ≤ w) (hv : v < 2 ^ (w - 1)) :
    countdown (2 ^ w) (BitVec.ofNat w v) 0 0 = (v, v + 1, BitVec.allOnes w) ∧
    (BitVec.allOnes w).toInt = -1 ∧ v + 1 ≤ 2 ^ (w - 1) ∧
    ∀ j ≤ v + 1, ((fun x : BitVec w => x - 1)^[j] (BitVec.ofNat w v)).toInt = (v : ℤ) - j := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  refine ⟨?_, popram_allOnes_toInt w hw, by omega, ?_⟩
  · rw [popram_countdown w hw v hv (2 ^ w) 0 0 (by omega)]
    simp
  · intro j hj
    rcases Nat.lt_or_ge j (v + 1) with h | h
    · rw [popram_iter w v j (by omega), popram_toInt_ofNat w _ hw (by omega)]
      push_cast [show j ≤ v by omega]; ring
    · obtain rfl : j = v + 1 := by omega
      rw [Function.iterate_succ_apply', popram_iter w v v le_rfl, Nat.sub_self,
        popram_zero_sub_one, popram_allOnes_toInt w hw]
      push_cast; ring
