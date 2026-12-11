-- Prove2me | solution 1 for YoungMultichainReciprocity.shiftSum_pascal_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:46:31.05094+00:00
-- url     : https://prove2.me/submissions/ebd50bee-0ed9-4890-8233-dc745e1c06de

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84
import Theorems.hex_59.hex_5c.Thm_YoungMultichainReciprocity_choose_zero

open YoungMultichainReciprocity

theorem solution (m : Nat) (hm : 1 ≤ m) :
    ∀ t : Nat, t ≤ m →
      2 * shiftSumAux m (t + 1) =
        4 * halfBinomSumAux m t + 2 * choose (m - 1 + t) t * 2 ^ (m - t) + shiftSumAux m t := by
  intro t ht
  induction t with
  | zero =>
    simp [shiftSumAux, halfBinomSumAux, choose_zero]
  | succ k ih =>
    have hk : k ≤ m := by omega
    have hih := ih hk
    unfold shiftSumAux
    -- Expand 2 * (shiftSumAux m (k+1) + choose (m + k + 1) (k + 1) * 2^(m - (k + 1)))
    have hpow : 2 ^ (m - k) = 2 * 2 ^ (m - (k + 1)) := by
      have hexp : m - k = (m - (k + 1)) + 1 := by omega
      rw [hexp, Nat.pow_succ, Nat.mul_comm]
    have hpow2 : 2 ^ (m - k) = 2 * 2 ^ (m - 1 - k) := by
      have hexp : m - k = (m - 1 - k) + 1 := by omega
      rw [hexp, Nat.pow_succ, Nat.mul_comm]
    have hpascal : choose (m + (k + 1)) (k + 1) = choose (m + k) k + choose (m + k) (k + 1) := by
      have hmk : m + (k + 1) = (m + k) + 1 := by omega
      rw [hmk]; rfl
    have hmk1 : m - 1 + (k + 1) = m + k := by omega
    unfold halfBinomSumAux
    rw [hmk1, hpascal]
    -- Now everything is pure linear arithmetic + hih + hpow + hpow2!
    have hA : 2 * ((choose (m + k) k + choose (m + k) (k + 1)) * 2 ^ (m - (k + 1)))
        = choose (m + k) k * 2 ^ (m - k) + 2 * choose (m + k) (k + 1) * 2 ^ (m - (k + 1)) := by
      rw [Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc 2 (choose (m + k) k) _,
          Nat.mul_comm 2 (choose (m + k) k), Nat.mul_assoc (choose (m + k) k) 2 _, ← hpow,
          ← Nat.mul_assoc 2 (choose (m + k) (k + 1)) _]
    have hB : 4 * (choose (m - 1 + k) k * 2 ^ (m - 1 - k))
        = 2 * choose (m - 1 + k) k * 2 ^ (m - k) := by
      calc
        4 * (choose (m - 1 + k) k * 2 ^ (m - 1 - k))
          = (2 * 2) * (choose (m - 1 + k) k * 2 ^ (m - 1 - k)) := rfl
        _ = 2 * (2 * (choose (m - 1 + k) k * 2 ^ (m - 1 - k))) := Nat.mul_assoc _ _ _
        _ = 2 * (choose (m - 1 + k) k * (2 * 2 ^ (m - 1 - k))) := by
              rw [← Nat.mul_assoc 2 (choose (m - 1 + k) k) _,
                  Nat.mul_comm 2 (choose (m - 1 + k) k), Nat.mul_assoc]
        _ = 2 * (choose (m - 1 + k) k * 2 ^ (m - k)) := by rw [← hpow2]
        _ = 2 * choose (m - 1 + k) k * 2 ^ (m - k) := (Nat.mul_assoc _ _ _).symm
    have hstep_s : shiftSumAux m (k + 1) = shiftSumAux m k + choose (m + k) k * 2 ^ (m - k) := rfl
    rw [Nat.mul_add, hA, Nat.mul_add, hB]
    omega
