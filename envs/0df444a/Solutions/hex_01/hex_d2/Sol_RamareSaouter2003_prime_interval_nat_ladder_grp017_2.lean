-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp017
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:46.672473+00:00
-- url     : https://prove2.me/submissions/149f2cc8-bd06-4366-9ea2-1b56d7387941

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_c2.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00801
import Theorems.hex_ee.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00802
import Theorems.hex_f3.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00803
import Theorems.hex_54.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00804
import Theorems.hex_62.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00805
import Theorems.hex_4f.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00806
import Theorems.hex_eb.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00807
import Theorems.hex_48.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00808
import Theorems.hex_99.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00809
import Theorems.hex_24.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00810
import Theorems.hex_8a.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00811
import Theorems.hex_95.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00812
import Theorems.hex_a9.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00813
import Theorems.hex_16.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00814
import Theorems.hex_fd.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00815
import Theorems.hex_76.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00816
import Theorems.hex_a2.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00817
import Theorems.hex_eb.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00818
import Theorems.hex_a5.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00819
import Theorems.hex_fb.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00820
import Theorems.hex_a0.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00821
import Theorems.hex_92.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00822
import Theorems.hex_22.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00823
import Theorems.hex_50.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00824
import Theorems.hex_e7.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00825
import Theorems.hex_41.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00826
import Theorems.hex_72.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00827
import Theorems.hex_5d.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00828
import Theorems.hex_bd.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00829
import Theorems.hex_49.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00830
import Theorems.hex_17.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00831
import Theorems.hex_cc.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00832
import Theorems.hex_15.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00833
import Theorems.hex_b9.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00834
import Theorems.hex_8c.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00835
import Theorems.hex_22.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00836
import Theorems.hex_3e.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00837
import Theorems.hex_4a.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00838
import Theorems.hex_30.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00839
import Theorems.hex_18.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00840
import Theorems.hex_1e.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00841
import Theorems.hex_e0.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00842
import Theorems.hex_da.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00843
import Theorems.hex_ee.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00844
import Theorems.hex_36.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00845
import Theorems.hex_f1.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00846
import Theorems.hex_0c.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00847
import Theorems.hex_39.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00848
import Theorems.hex_0c.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00849
import Theorems.hex_d3.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00850

theorem solution (n : Nat)
    (hn : 63861919811 < n) (hupper : n <= 71627919427) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_67631043563 : n ≤ 67631043563 then
    if h_65643531917 : n ≤ 65643531917 then
      if h_64746460393 : n ≤ 64746460393 then
        if h_64302634919 : n ≤ 64302634919 then
          if h_64008480589 : n ≤ 64008480589 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00801 n (by omega) (by omega)
          else
            if h_64155385381 : n ≤ 64155385381 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00802 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00803 n (by omega) (by omega)
        else
          if h_64450230043 : n ≤ 64450230043 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00804 n (by omega) (by omega)
          else
            if h_64598171593 : n ≤ 64598171593 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00805 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00806 n (by omega) (by omega)
      else
        if h_65193418489 : n ≤ 65193418489 then
          if h_64895097193 : n ≤ 64895097193 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00807 n (by omega) (by omega)
          else
            if h_65044082951 : n ≤ 65044082951 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00808 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00809 n (by omega) (by omega)
        else
          if h_65343104579 : n ≤ 65343104579 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00810 n (by omega) (by omega)
          else
            if h_65493142111 : n ≤ 65493142111 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00811 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00812 n (by omega) (by omega)
    else
      if h_66553315909 : n ≤ 66553315909 then
        if h_66096823417 : n ≤ 66096823417 then
          if h_65794274879 : n ≤ 65794274879 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00813 n (by omega) (by omega)
          else
            if h_65945371781 : n ≤ 65945371781 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00814 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00815 n (by omega) (by omega)
        else
          if h_66248630807 : n ≤ 66248630807 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00816 n (by omega) (by omega)
          else
            if h_66400794697 : n ≤ 66400794697 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00817 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00818 n (by omega) (by omega)
      else
        if h_67013032523 : n ≤ 67013032523 then
          if h_66706195421 : n ≤ 66706195421 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00819 n (by omega) (by omega)
          else
            if h_66859433983 : n ≤ 66859433983 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00820 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00821 n (by omega) (by omega)
        else
          if h_67321312951 : n ≤ 67321312951 then
            if h_67166991907 : n ≤ 67166991907 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00822 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00823 n (by omega) (by omega)
          else
            if h_67475996551 : n ≤ 67475996551 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00824 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00825 n (by omega) (by omega)
  else
    if h_69520274137 : n ≤ 69520274137 then
      if h_68569006511 : n ≤ 68569006511 then
        if h_68098373869 : n ≤ 68098373869 then
          if h_67786454881 : n ≤ 67786454881 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00826 n (by omega) (by omega)
          else
            if h_67942231369 : n ≤ 67942231369 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00827 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00828 n (by omega) (by omega)
        else
          if h_68254883321 : n ≤ 68254883321 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00829 n (by omega) (by omega)
          else
            if h_68411760559 : n ≤ 68411760559 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00830 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00831 n (by omega) (by omega)
      else
        if h_69042965207 : n ≤ 69042965207 then
          if h_68726621983 : n ≤ 68726621983 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00832 n (by omega) (by omega)
          else
            if h_68884607933 : n ≤ 68884607933 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00833 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00834 n (by omega) (by omega)
        else
          if h_69201694769 : n ≤ 69201694769 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00835 n (by omega) (by omega)
          else
            if h_69360797459 : n ≤ 69360797459 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00836 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00837 n (by omega) (by omega)
    else
      if h_70485039307 : n ≤ 70485039307 then
        if h_70000957339 : n ≤ 70000957339 then
          if h_69680125789 : n ≤ 69680125789 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00838 n (by omega) (by omega)
          else
            if h_69840353161 : n ≤ 69840353161 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00839 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00840 n (by omega) (by omega)
        else
          if h_70161939157 : n ≤ 70161939157 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00841 n (by omega) (by omega)
          else
            if h_70323299489 : n ≤ 70323299489 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00842 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00843 n (by omega) (by omega)
      else
        if h_70972544581 : n ≤ 70972544581 then
          if h_70647159487 : n ≤ 70647159487 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00844 n (by omega) (by omega)
          else
            if h_70809660931 : n ≤ 70809660931 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00845 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00846 n (by omega) (by omega)
        else
          if h_71299462109 : n ≤ 71299462109 then
            if h_71135811343 : n ≤ 71135811343 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00847 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00848 n (by omega) (by omega)
          else
            if h_71463497797 : n ≤ 71463497797 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00849 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00850 n (by omega) (by omega)
