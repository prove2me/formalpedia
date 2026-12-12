-- Prove2me | solution 1 for BealCycle20.n7_mod43_and_mod127_all_k_kill
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:10:35.857932+00:00
-- url     : https://prove2.me/submissions/18311e6f-7a78-41e6-9bcc-4f3a20605da0

import Definitions.hex_84.hex_91.Def_BealCycle20_8648PY

open BealCycle20

theorem solution :
    -- Mod 43 characterization of 14th and 7th powers:
    (allUpTo 43 fun x =>
      let rx := pow14Mod x 43
      rx == 0 || pow3Mod rx 43 == 1) = true ∧
    (allUpTo 43 fun z =>
      let wz := pow7Mod z 43
      wz == 0 || pow6Mod wz 43 == 1) = true ∧
    -- Mod 43 kills j in {1, 2, 3, 4, 6} (inverses of 13^j mod 43 are 10, 14, 11, 24, 35):
    (13 * 10) % 43 = 1 ∧ (13 ^ 2 * 14) % 43 = 1 ∧ (13 ^ 3 * 11) % 43 = 1 ∧
    (13 ^ 4 * 24) % 43 = 1 ∧ (13 ^ 6 * 35) % 43 = 1 ∧
    checkNoSol14Mod43 10 = true ∧
    checkNoSol14Mod43 14 = true ∧
    checkNoSol14Mod43 11 = true ∧
    checkNoSol14Mod43 24 = true ∧
    checkNoSol14Mod43 35 = true ∧
    -- Mod 127 kills j = 5 (13^5 % 127 = 72, inverse 30):
    (allUpTo127 fun x =>
      let rx := pow14Mod x 127
      rx == 0 || pow9Mod rx 127 == 1) = true ∧
    (allUpTo127 fun z =>
      let wz := pow7Mod z 127
      wz == 0 || pow18Mod wz 127 == 1) = true ∧
    (72 * 30) % 127 = 1 ∧
    (13 ^ 5) % 127 = 72 ∧
    (allUpTo127 fun a =>
      if !(a == 0 || pow9Mod a 127 == 1) then true
      else allUpTo127 fun b =>
        if !(b == 0 || pow9Mod b 127 == 1) then true
        else if a == 0 && b == 0 then true
        else
          let w := (((a + b) % 127) * 30) % 127
          w != 0 && pow18Mod w 127 != 1) = true := by
  decide
