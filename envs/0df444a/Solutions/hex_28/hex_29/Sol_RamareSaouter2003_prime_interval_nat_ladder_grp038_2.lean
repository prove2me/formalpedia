-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp038
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:24.031934+00:00
-- url     : https://prove2.me/submissions/7457cd17-a2a1-43a9-9628-4e478b3ea4c4

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_86.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01851
import Theorems.hex_d8.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01852
import Theorems.hex_b6.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01853
import Theorems.hex_43.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01854
import Theorems.hex_eb.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01855
import Theorems.hex_f4.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01856
import Theorems.hex_1c.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01857
import Theorems.hex_67.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01858
import Theorems.hex_73.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01859
import Theorems.hex_0c.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01860
import Theorems.hex_21.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01861
import Theorems.hex_c5.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01862
import Theorems.hex_54.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01863
import Theorems.hex_4d.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01864
import Theorems.hex_ee.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01865
import Theorems.hex_a0.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01866
import Theorems.hex_f3.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01867
import Theorems.hex_9e.hex_d4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01868
import Theorems.hex_3d.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01869
import Theorems.hex_a2.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01870
import Theorems.hex_ec.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01871
import Theorems.hex_c2.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01872
import Theorems.hex_79.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01873
import Theorems.hex_61.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01874
import Theorems.hex_9c.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01875
import Theorems.hex_04.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01876
import Theorems.hex_f8.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01877
import Theorems.hex_c3.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01878
import Theorems.hex_9c.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01879
import Theorems.hex_5f.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01880
import Theorems.hex_5e.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01881
import Theorems.hex_66.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01882
import Theorems.hex_14.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01883
import Theorems.hex_af.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01884
import Theorems.hex_c5.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01885
import Theorems.hex_57.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01886
import Theorems.hex_8c.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01887
import Theorems.hex_56.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01888
import Theorems.hex_fb.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01889
import Theorems.hex_91.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01890
import Theorems.hex_e9.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01891
import Theorems.hex_f2.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01892
import Theorems.hex_f7.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01893
import Theorems.hex_49.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01894
import Theorems.hex_ef.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01895
import Theorems.hex_8c.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01896
import Theorems.hex_54.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01897
import Theorems.hex_04.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01898
import Theorems.hex_4d.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01899
import Theorems.hex_0b.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01900

theorem solution (n : Nat)
    (hn : 857157375181 < n) (hupper : n <= 973153707433) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_913299015833 : n ≤ 913299015833 then
    if h_883657015271 : n ≤ 883657015271 then
      if h_870305416633 : n ≤ 870305416633 then
        if h_863706147929 : n ≤ 863706147929 then
          if h_859334712947 : n ≤ 859334712947 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01851 n (by omega) (by omega)
          else
            if h_861517632361 : n ≤ 861517632361 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01852 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01853 n (by omega) (by omega)
        else
          if h_865900274177 : n ≤ 865900274177 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01854 n (by omega) (by omega)
          else
            if h_868100025571 : n ≤ 868100025571 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01855 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01856 n (by omega) (by omega)
      else
        if h_876955573639 : n ≤ 876955573639 then
          if h_872516461919 : n ≤ 872516461919 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01857 n (by omega) (by omega)
          else
            if h_874733176061 : n ≤ 874733176061 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01858 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01859 n (by omega) (by omega)
        else
          if h_879183669601 : n ≤ 879183669601 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01860 n (by omega) (by omega)
          else
            if h_881417478583 : n ≤ 881417478583 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01861 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01862 n (by omega) (by omega)
    else
      if h_897215351453 : n ≤ 897215351453 then
        if h_890410140469 : n ≤ 890410140469 then
          if h_885902294593 : n ≤ 885902294593 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01863 n (by omega) (by omega)
          else
            if h_888153331379 : n ≤ 888153331379 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01864 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01865 n (by omega) (by omega)
        else
          if h_892672736899 : n ≤ 892672736899 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01866 n (by omega) (by omega)
          else
            if h_894941135533 : n ≤ 894941135533 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01867 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01868 n (by omega) (by omega)
      else
        if h_904073053517 : n ≤ 904073053517 then
          if h_899495399701 : n ≤ 899495399701 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01869 n (by omega) (by omega)
          else
            if h_901781295271 : n ≤ 901781295271 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01870 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01871 n (by omega) (by omega)
        else
          if h_908674218271 : n ≤ 908674218271 then
            if h_906370689431 : n ≤ 906370689431 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01872 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01873 n (by omega) (by omega)
          else
            if h_910983655343 : n ≤ 910983655343 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01874 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01875 n (by omega) (by omega)
  else
    if h_941550992647 : n ≤ 941550992647 then
      if h_927316432927 : n ≤ 927316432927 then
        if h_920280791713 : n ≤ 920280791713 then
          if h_915620315171 : n ≤ 915620315171 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01876 n (by omega) (by omega)
          else
            if h_917947568647 : n ≤ 917947568647 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01877 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01878 n (by omega) (by omega)
        else
          if h_922619999731 : n ≤ 922619999731 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01879 n (by omega) (by omega)
          else
            if h_924965208257 : n ≤ 924965208257 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01880 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01881 n (by omega) (by omega)
      else
        if h_934406359111 : n ≤ 934406359111 then
          if h_929673689177 : n ≤ 929673689177 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01882 n (by omega) (by omega)
          else
            if h_932036992709 : n ≤ 932036992709 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01883 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01884 n (by omega) (by omega)
        else
          if h_936781804081 : n ≤ 936781804081 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01885 n (by omega) (by omega)
          else
            if h_939163343281 : n ≤ 939163343281 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01886 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01887 n (by omega) (by omega)
    else
      if h_956006089711 : n ≤ 956006089711 then
        if h_948750759839 : n ≤ 948750759839 then
          if h_943944767999 : n ≤ 943944767999 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01888 n (by omega) (by omega)
          else
            if h_946344685043 : n ≤ 946344685043 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01889 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01890 n (by omega) (by omega)
        else
          if h_951163008109 : n ≤ 951163008109 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01891 n (by omega) (by omega)
          else
            if h_953581446127 : n ≤ 953581446127 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01892 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01893 n (by omega) (by omega)
      else
        if h_963317415173 : n ≤ 963317415173 then
          if h_958436955043 : n ≤ 958436955043 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01894 n (by omega) (by omega)
          else
            if h_960874058161 : n ≤ 960874058161 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01895 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01896 n (by omega) (by omega)
        else
          if h_968222955937 : n ≤ 968222955937 then
            if h_965767042411 : n ≤ 965767042411 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01897 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01898 n (by omega) (by omega)
          else
            if h_970685172217 : n ≤ 970685172217 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01899 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01900 n (by omega) (by omega)
