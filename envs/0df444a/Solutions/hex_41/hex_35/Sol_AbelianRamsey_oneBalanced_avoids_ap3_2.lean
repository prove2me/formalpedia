-- Prove2me | solution 2 for AbelianRamsey.oneBalanced_avoids_ap3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:24:46.799477+00:00
-- url     : https://prove2.me/submissions/a0056ebe-ae03-4556-bfef-e2d2d0f11818

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution {S : Nat → Nat} {n : Nat} (hbal : IsCBalanced S n 1) :
    ¬ HasAbAntiPower3 S n := by
  rintro ⟨m, i, hm, hlen, h12, h23, h13⟩
  have hle1 : blockWt S i m ≤ blockWt S (i + m) m + 1 := hbal m i (i + m) hm (by omega) (by omega)
  have hle2 : blockWt S (i + m) m ≤ blockWt S i m + 1 := hbal m (i + m) i hm (by omega) (by omega)
  have hle3 : blockWt S (i + 2 * m) m ≤ blockWt S i m + 1 := hbal m (i + 2 * m) i hm (by omega) (by omega)
  have hle4 : blockWt S i m ≤ blockWt S (i + 2 * m) m + 1 := hbal m i (i + 2 * m) hm (by omega) (by omega)
  have hle5 : blockWt S (i + 2 * m) m ≤ blockWt S (i + m) m + 1 := hbal m (i + 2 * m) (i + m) hm (by omega) (by omega)
  have hle6 : blockWt S (i + m) m ≤ blockWt S (i + 2 * m) m + 1 := hbal m (i + m) (i + 2 * m) hm (by omega) (by omega)
  omega
