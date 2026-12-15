-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp092
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:55.015555+00:00
-- url     : https://prove2.me/submissions/f1eaff6e-61e8-431f-aff0-215c78d1fa86

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_b8.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04551
import Theorems.hex_e5.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04552
import Theorems.hex_03.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04553
import Theorems.hex_d7.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04554
import Theorems.hex_ba.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04555
import Theorems.hex_85.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04556
import Theorems.hex_93.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04557
import Theorems.hex_ba.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04558
import Theorems.hex_59.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04559
import Theorems.hex_63.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04560
import Theorems.hex_45.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04561
import Theorems.hex_50.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04562
import Theorems.hex_9f.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04563
import Theorems.hex_fb.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04564
import Theorems.hex_90.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04565
import Theorems.hex_81.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04566
import Theorems.hex_d8.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04567
import Theorems.hex_15.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04568
import Theorems.hex_b1.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04569
import Theorems.hex_4f.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04570
import Theorems.hex_fd.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04571
import Theorems.hex_86.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04572
import Theorems.hex_26.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04573
import Theorems.hex_59.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04574
import Theorems.hex_90.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04575
import Theorems.hex_35.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04576
import Theorems.hex_03.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04577
import Theorems.hex_9b.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04578
import Theorems.hex_71.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04579
import Theorems.hex_dc.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04580
import Theorems.hex_68.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04581
import Theorems.hex_ad.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04582
import Theorems.hex_01.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04583
import Theorems.hex_15.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04584
import Theorems.hex_5f.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04585
import Theorems.hex_55.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04586
import Theorems.hex_fa.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04587
import Theorems.hex_24.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04588
import Theorems.hex_15.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04589
import Theorems.hex_c6.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04590
import Theorems.hex_95.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04591
import Theorems.hex_37.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04592
import Theorems.hex_b2.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04593
import Theorems.hex_9e.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04594
import Theorems.hex_45.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04595
import Theorems.hex_d3.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04596
import Theorems.hex_24.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04597
import Theorems.hex_15.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04598
import Theorems.hex_58.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04599
import Theorems.hex_f8.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04600

theorem solution (n : Nat)
    (hn : 872308179808937 < n) (hupper : n <= 1004703773149963) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_936168310532621 : n ≤ 936168310532621 then
    if h_902399661834943 : n ≤ 902399661834943 then
      if h_887227108458991 : n ≤ 887227108458991 then
        if h_879735753946513 : n ≤ 879735753946513 then
          if h_874777561629077 : n ≤ 874777561629077 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04551 n (by omega) (by omega)
          else
            if h_877253633132131 : n ≤ 877253633132131 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04552 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04553 n (by omega) (by omega)
        else
          if h_882226135795391 : n ≤ 882226135795391 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04554 n (by omega) (by omega)
          else
            if h_884723904370667 : n ≤ 884723904370667 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04555 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04556 n (by omega) (by omega)
      else
        if h_894782349659567 : n ≤ 894782349659567 then
          if h_889737547447607 : n ≤ 889737547447607 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04557 n (by omega) (by omega)
          else
            if h_892256553108917 : n ≤ 892256553108917 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04558 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04559 n (by omega) (by omega)
        else
          if h_897314770786817 : n ≤ 897314770786817 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04560 n (by omega) (by omega)
          else
            if h_899852209591789 : n ≤ 899852209591789 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04561 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04562 n (by omega) (by omega)
    else
      if h_917831116216873 : n ≤ 917831116216873 then
        if h_910082442466891 : n ≤ 910082442466891 then
          if h_904952276794781 : n ≤ 904952276794781 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04563 n (by omega) (by omega)
          else
            if h_907513981643747 : n ≤ 907513981643747 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04564 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04565 n (by omega) (by omega)
        else
          if h_912657495738029 : n ≤ 912657495738029 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04566 n (by omega) (by omega)
          else
            if h_915240300370657 : n ≤ 915240300370657 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04567 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04568 n (by omega) (by omega)
      else
        if h_925645008668363 : n ≤ 925645008668363 then
          if h_920427898975063 : n ≤ 920427898975063 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04569 n (by omega) (by omega)
          else
            if h_923031694886911 : n ≤ 923031694886911 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04570 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04571 n (by omega) (by omega)
        else
          if h_930890406410329 : n ≤ 930890406410329 then
            if h_928265490715141 : n ≤ 928265490715141 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04572 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04573 n (by omega) (by omega)
          else
            if h_933525875073131 : n ≤ 933525875073131 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04574 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04575 n (by omega) (by omega)
  else
    if h_968461408968881 : n ≤ 968461408968881 then
      if h_952176643298653 : n ≤ 952176643298653 then
        if h_944138243752577 : n ≤ 944138243752577 then
          if h_938817790534537 : n ≤ 938817790534537 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04576 n (by omega) (by omega)
          else
            if h_941473591160929 : n ≤ 941473591160929 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04577 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04578 n (by omega) (by omega)
        else
          if h_946810294239871 : n ≤ 946810294239871 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04579 n (by omega) (by omega)
          else
            if h_949488582979331 : n ≤ 949488582979331 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04580 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04581 n (by omega) (by omega)
      else
        if h_960283885264597 : n ≤ 960283885264597 then
          if h_954871654459447 : n ≤ 954871654459447 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04582 n (by omega) (by omega)
          else
            if h_957574371617077 : n ≤ 957574371617077 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04583 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04584 n (by omega) (by omega)
        else
          if h_963000950294879 : n ≤ 963000950294879 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04585 n (by omega) (by omega)
          else
            if h_965727323177857 : n ≤ 965727323177857 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04586 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04587 n (by omega) (by omega)
    else
      if h_985027424899279 : n ≤ 985027424899279 then
        if h_976709166523591 : n ≤ 976709166523591 then
          if h_971203036257451 : n ≤ 971203036257451 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04588 n (by omega) (by omega)
          else
            if h_973952221184893 : n ≤ 973952221184893 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04589 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04590 n (by omega) (by omega)
        else
          if h_979474328755301 : n ≤ 979474328755301 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04591 n (by omega) (by omega)
          else
            if h_982246782919079 : n ≤ 982246782919079 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04592 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04593 n (by omega) (by omega)
      else
        if h_993412472896771 : n ≤ 993412472896771 then
          if h_987813630566251 : n ≤ 987813630566251 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04594 n (by omega) (by omega)
          else
            if h_990608052157769 : n ≤ 990608052157769 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04595 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04596 n (by omega) (by omega)
        else
          if h_999040537990787 : n ≤ 999040537990787 then
            if h_996222118698361 : n ≤ 996222118698361 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04597 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04598 n (by omega) (by omega)
          else
            if h_1001867305296461 : n ≤ 1001867305296461 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04599 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04600 n (by omega) (by omega)
