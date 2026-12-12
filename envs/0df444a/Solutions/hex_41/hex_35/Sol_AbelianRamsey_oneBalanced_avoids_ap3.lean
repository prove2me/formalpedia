-- Prove2me | solution 1 for AbelianRamsey.oneBalanced_avoids_ap3
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:22:09.389009+00:00
-- url     : https://prove2.me/submissions/88a20441-c4bc-4aa8-a500-9b07b757270c

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution {S : Nat → Nat} {n : Nat} (hbal : IsCBalanced S n 1) :
    ¬ HasAbAntiPower3 S n := by
  rintro ⟨m, i, hm, hn, h₁₂, h₂₃, h₁₃⟩
  have hi : i + m ≤ n := by omega
  have hj : (i + m) + m ≤ n := by omega
  have hk : (i + 2 * m) + m ≤ n := by omega
  have h₁ := hbal m i (i + m) hm hi hj
  have h₂ := hbal m (i + m) i hm hj hi
  have h₃ := hbal m i (i + 2 * m) hm hi hk
  have h₄ := hbal m (i + 2 * m) i hm hk hi
  have h₅ := hbal m (i + m) (i + 2 * m) hm hj hk
  have h₆ := hbal m (i + 2 * m) (i + m) hm hk hj
  omega
