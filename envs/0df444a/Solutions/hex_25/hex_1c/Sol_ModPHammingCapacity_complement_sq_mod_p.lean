-- Prove2me | solution 1 for ModPHammingCapacity.complement_sq_mod_p
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:18:07.808599+00:00
-- url     : https://prove2.me/submissions/7b6e0fc7-a5ac-4cbc-8d62-0cea930d06b8

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem solution (p n d : Nat) (hpn : n % p = 0) (hdn : d ≤ n) :
    ((n - d) * (n - d)) % p = (d * d) % p := by
  have h1 : (((n - d : Nat) : Int) * ((n - d : Nat) : Int)) % (p : Int) =
      (((d : Int) * (d : Int))) % (p : Int) := by
    have hsub : ((n - d : Nat) : Int) = (n : Int) - (d : Int) := Int.ofNat_sub hdn
    rw [hsub]
    have hnp : (n : Int) % (p : Int) = 0 := by exact_mod_cast hpn
    have hmod_nd : ((n : Int) - (d : Int)) % (p : Int) = (-(d : Int)) % (p : Int) := by
      have : (n : Int) - (d : Int) = (n : Int) + (-(d : Int)) := by omega
      rw [this, Int.add_emod, hnp, Int.zero_add, Int.emod_emod]
    rw [Int.mul_emod, hmod_nd, ← Int.mul_emod]
    have hneg : (-(d : Int)) * (-(d : Int)) = (d : Int) * (d : Int) := Int.neg_mul_neg d d
    rw [hneg]
  exact_mod_cast h1
