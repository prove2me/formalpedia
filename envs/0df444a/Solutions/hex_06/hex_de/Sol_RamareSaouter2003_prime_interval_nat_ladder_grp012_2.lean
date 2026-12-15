-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp012
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:46.722743+00:00
-- url     : https://prove2.me/submissions/13cb38fe-f11f-4f35-86c0-1abc20c7a75d

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_4c.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00551
import Theorems.hex_51.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00552
import Theorems.hex_78.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00553
import Theorems.hex_bb.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00554
import Theorems.hex_1b.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00555
import Theorems.hex_17.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00556
import Theorems.hex_9e.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00557
import Theorems.hex_b3.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00558
import Theorems.hex_59.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00559
import Theorems.hex_c4.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00560
import Theorems.hex_b7.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00561
import Theorems.hex_62.hex_2e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00562
import Theorems.hex_8b.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00563
import Theorems.hex_0e.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00564
import Theorems.hex_0f.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00565
import Theorems.hex_db.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00566
import Theorems.hex_0c.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00567
import Theorems.hex_31.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00568
import Theorems.hex_09.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00569
import Theorems.hex_75.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00570
import Theorems.hex_c1.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00571
import Theorems.hex_bc.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00572
import Theorems.hex_97.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00573
import Theorems.hex_be.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00574
import Theorems.hex_28.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00575
import Theorems.hex_f8.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00576
import Theorems.hex_16.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00577
import Theorems.hex_95.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00578
import Theorems.hex_71.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00579
import Theorems.hex_d6.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00580
import Theorems.hex_ac.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00581
import Theorems.hex_58.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00582
import Theorems.hex_72.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00583
import Theorems.hex_6e.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00584
import Theorems.hex_de.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00585
import Theorems.hex_e5.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00586
import Theorems.hex_a9.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00587
import Theorems.hex_17.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00588
import Theorems.hex_9e.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00589
import Theorems.hex_d5.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00590
import Theorems.hex_1b.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00591
import Theorems.hex_21.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00592
import Theorems.hex_a7.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00593
import Theorems.hex_b7.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00594
import Theorems.hex_0d.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00595
import Theorems.hex_44.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00596
import Theorems.hex_c0.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00597
import Theorems.hex_1c.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00598
import Theorems.hex_80.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00599
import Theorems.hex_d9.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00600

theorem solution (n : Nat)
    (hn : 36137549639 < n) (hupper : n <= 40472556721) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_38242283221 : n ≤ 38242283221 then
    if h_37132620563 : n ≤ 37132620563 then
      if h_36631629637 : n ≤ 36631629637 then
        if h_36383731861 : n ≤ 36383731861 then
          if h_36219420511 : n ≤ 36219420511 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00551 n (by omega) (by omega)
          else
            if h_36301481093 : n ≤ 36301481093 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00552 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00553 n (by omega) (by omega)
        else
          if h_36466173223 : n ≤ 36466173223 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00554 n (by omega) (by omega)
          else
            if h_36548805659 : n ≤ 36548805659 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00555 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00556 n (by omega) (by omega)
      else
        if h_36881255161 : n ≤ 36881255161 then
          if h_36714645553 : n ≤ 36714645553 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00557 n (by omega) (by omega)
          else
            if h_36797853923 : n ≤ 36797853923 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00558 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00559 n (by omega) (by omega)
        else
          if h_36964849699 : n ≤ 36964849699 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00560 n (by omega) (by omega)
          else
            if h_37048637957 : n ≤ 37048637957 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00561 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00562 n (by omega) (by omega)
    else
      if h_37640621573 : n ≤ 37640621573 then
        if h_37385738449 : n ≤ 37385738449 then
          if h_37216797707 : n ≤ 37216797707 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00563 n (by omega) (by omega)
          else
            if h_37301170271 : n ≤ 37301170271 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00564 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00565 n (by omega) (by omega)
        else
          if h_37470502759 : n ≤ 37470502759 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00566 n (by omega) (by omega)
          else
            if h_37555463651 : n ≤ 37555463651 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00567 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00568 n (by omega) (by omega)
      else
        if h_37897282201 : n ≤ 37897282201 then
          if h_37725976993 : n ≤ 37725976993 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00569 n (by omega) (by omega)
          else
            if h_37811530391 : n ≤ 37811530391 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00570 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00571 n (by omega) (by omega)
        else
          if h_38069382971 : n ≤ 38069382971 then
            if h_37983232873 : n ≤ 37983232873 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00572 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00573 n (by omega) (by omega)
          else
            if h_38155732931 : n ≤ 38155732931 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00574 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00575 n (by omega) (by omega)
  else
    if h_39296686267 : n ≤ 39296686267 then
      if h_38765818561 : n ≤ 38765818561 then
        if h_38503140787 : n ≤ 38503140787 then
          if h_38329034329 : n ≤ 38329034329 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00576 n (by omega) (by omega)
          else
            if h_38415986617 : n ≤ 38415986617 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00577 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00578 n (by omega) (by omega)
        else
          if h_38590497191 : n ≤ 38590497191 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00579 n (by omega) (by omega)
          else
            if h_38678056303 : n ≤ 38678056303 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00580 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00581 n (by omega) (by omega)
      else
        if h_39030329363 : n ≤ 39030329363 then
          if h_38853784547 : n ≤ 38853784547 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00582 n (by omega) (by omega)
          else
            if h_38941954687 : n ≤ 38941954687 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00583 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00584 n (by omega) (by omega)
        else
          if h_39118909153 : n ≤ 39118909153 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00585 n (by omega) (by omega)
          else
            if h_39207694639 : n ≤ 39207694639 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00586 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00587 n (by omega) (by omega)
    else
      if h_39834991639 : n ≤ 39834991639 then
        if h_39564902653 : n ≤ 39564902653 then
          if h_39385884451 : n ≤ 39385884451 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00588 n (by omega) (by omega)
          else
            if h_39475289759 : n ≤ 39475289759 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00589 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00590 n (by omega) (by omega)
        else
          if h_39654723601 : n ≤ 39654723601 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00591 n (by omega) (by omega)
          else
            if h_39744753077 : n ≤ 39744753077 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00592 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00593 n (by omega) (by omega)
      else
        if h_40106966359 : n ≤ 40106966359 then
          if h_39925439717 : n ≤ 39925439717 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00594 n (by omega) (by omega)
          else
            if h_40016097761 : n ≤ 40016097761 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00595 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00596 n (by omega) (by omega)
        else
          if h_40289337433 : n ≤ 40289337433 then
            if h_40198046113 : n ≤ 40198046113 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00597 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00598 n (by omega) (by omega)
          else
            if h_40380840793 : n ≤ 40380840793 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00599 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00600 n (by omega) (by omega)
