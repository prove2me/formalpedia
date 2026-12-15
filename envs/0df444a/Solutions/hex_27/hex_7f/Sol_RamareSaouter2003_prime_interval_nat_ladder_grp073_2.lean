-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp073
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:13:33.459133+00:00
-- url     : https://prove2.me/submissions/5cd4d452-cbbe-432a-a93d-71dd221d27d3

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_2b.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03601
import Theorems.hex_6a.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03602
import Theorems.hex_89.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03603
import Theorems.hex_c2.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03604
import Theorems.hex_c1.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03605
import Theorems.hex_ad.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03606
import Theorems.hex_1a.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03607
import Theorems.hex_c6.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03608
import Theorems.hex_4f.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03609
import Theorems.hex_14.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03610
import Theorems.hex_8f.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03611
import Theorems.hex_e4.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03612
import Theorems.hex_73.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03613
import Theorems.hex_8a.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03614
import Theorems.hex_fb.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03615
import Theorems.hex_a6.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03616
import Theorems.hex_4d.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03617
import Theorems.hex_d7.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03618
import Theorems.hex_0d.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03619
import Theorems.hex_bc.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03620
import Theorems.hex_11.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03621
import Theorems.hex_c2.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03622
import Theorems.hex_69.hex_b2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03623
import Theorems.hex_88.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03624
import Theorems.hex_94.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03625
import Theorems.hex_cd.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03626
import Theorems.hex_d7.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03627
import Theorems.hex_d2.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03628
import Theorems.hex_67.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03629
import Theorems.hex_a3.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03630
import Theorems.hex_ea.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03631
import Theorems.hex_70.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03632
import Theorems.hex_a5.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03633
import Theorems.hex_1b.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03634
import Theorems.hex_39.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03635
import Theorems.hex_25.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03636
import Theorems.hex_dd.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03637
import Theorems.hex_18.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03638
import Theorems.hex_db.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03639
import Theorems.hex_c6.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03640
import Theorems.hex_7c.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03641
import Theorems.hex_b0.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03642
import Theorems.hex_9f.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03643
import Theorems.hex_7c.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03644
import Theorems.hex_52.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03645
import Theorems.hex_76.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03646
import Theorems.hex_52.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03647
import Theorems.hex_9b.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03648
import Theorems.hex_60.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03649
import Theorems.hex_81.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03650

theorem solution (n : Nat)
    (hn : 66860666865847 < n) (hupper : n <= 75655853035559) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_71122435181953 : n ≤ 71122435181953 then
    if h_68873466587267 : n ≤ 68873466587267 then
      if h_67859604371089 : n ≤ 67859604371089 then
        if h_67358283837239 : n ≤ 67358283837239 then
          if h_67026129375871 : n ≤ 67026129375871 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03601 n (by omega) (by omega)
          else
            if h_67192001361827 : n ≤ 67192001361827 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03602 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03603 n (by omega) (by omega)
        else
          if h_67524977817953 : n ≤ 67524977817953 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03604 n (by omega) (by omega)
          else
            if h_67692084322361 : n ≤ 67692084322361 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03605 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03606 n (by omega) (by omega)
      else
        if h_68364656031491 : n ≤ 68364656031491 then
          if h_68027538987829 : n ≤ 68027538987829 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03607 n (by omega) (by omega)
          else
            if h_68195889198457 : n ≤ 68195889198457 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03608 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03609 n (by omega) (by omega)
        else
          if h_68533840517911 : n ≤ 68533840517911 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03610 n (by omega) (by omega)
          else
            if h_68703443691217 : n ≤ 68703443691217 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03611 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03612 n (by omega) (by omega)
    else
      if h_69902476498787 : n ≤ 69902476498787 then
        if h_69386064015017 : n ≤ 69386064015017 then
          if h_69043910245601 : n ≤ 69043910245601 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03613 n (by omega) (by omega)
          else
            if h_69214775706997 : n ≤ 69214775706997 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03614 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03615 n (by omega) (by omega)
        else
          if h_69557776216571 : n ≤ 69557776216571 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03616 n (by omega) (by omega)
          else
            if h_69729913360673 : n ≤ 69729913360673 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03617 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03618 n (by omega) (by omega)
      else
        if h_70422732432307 : n ≤ 70422732432307 then
          if h_70075466684953 : n ≤ 70075466684953 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03619 n (by omega) (by omega)
          else
            if h_70248884976373 : n ≤ 70248884976373 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03620 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03621 n (by omega) (by omega)
        else
          if h_70771719088589 : n ≤ 70771719088589 then
            if h_70597010114801 : n ≤ 70597010114801 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03622 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03623 n (by omega) (by omega)
          else
            if h_70946860421029 : n ≤ 70946860421029 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03624 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03625 n (by omega) (by omega)
  else
    if h_73263532847633 : n ≤ 73263532847633 then
      if h_72185046001121 : n ≤ 72185046001121 then
        if h_71651770775791 : n ≤ 71651770775791 then
          if h_71298444444163 : n ≤ 71298444444163 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03626 n (by omega) (by omega)
          else
            if h_71474889282707 : n ≤ 71474889282707 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03627 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03628 n (by omega) (by omega)
        else
          if h_71829090003919 : n ≤ 71829090003919 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03629 n (by omega) (by omega)
          else
            if h_72006848050387 : n ≤ 72006848050387 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03630 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03631 n (by omega) (by omega)
      else
        if h_72722290178467 : n ≤ 72722290178467 then
          if h_72363684944783 : n ≤ 72363684944783 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03632 n (by omega) (by omega)
          else
            if h_72542765972641 : n ≤ 72542765972641 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03633 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03634 n (by omega) (by omega)
        else
          if h_72902258659717 : n ≤ 72902258659717 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03635 n (by omega) (by omega)
          else
            if h_73082672515373 : n ≤ 73082672515373 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03636 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03637 n (by omega) (by omega)
    else
      if h_74358132919409 : n ≤ 74358132919409 then
        if h_73808803767871 : n ≤ 73808803767871 then
          if h_73444840761667 : n ≤ 73444840761667 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03638 n (by omega) (by omega)
          else
            if h_73626597364927 : n ≤ 73626597364927 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03639 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03640 n (by omega) (by omega)
        else
          if h_73991461083571 : n ≤ 73991461083571 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03641 n (by omega) (by omega)
          else
            if h_74174570427733 : n ≤ 74174570427733 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03642 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03643 n (by omega) (by omega)
      else
        if h_74911550506453 : n ≤ 74911550506453 then
          if h_74542149679841 : n ≤ 74542149679841 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03644 n (by omega) (by omega)
          else
            if h_74726621833181 : n ≤ 74726621833181 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03645 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03646 n (by omega) (by omega)
        else
          if h_75282781934441 : n ≤ 75282781934441 then
            if h_75096936829283 : n ≤ 75096936829283 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03647 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03648 n (by omega) (by omega)
          else
            if h_75469086957067 : n ≤ 75469086957067 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03649 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03650 n (by omega) (by omega)
