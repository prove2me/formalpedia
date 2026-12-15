-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp099
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:54.156639+00:00
-- url     : https://prove2.me/submissions/211e76f3-a95b-4214-a877-8f2a7b0e4e49

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_fa.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04901
import Theorems.hex_eb.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04902
import Theorems.hex_03.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04903
import Theorems.hex_84.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04904
import Theorems.hex_3f.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04905
import Theorems.hex_ee.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04906
import Theorems.hex_a4.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04907
import Theorems.hex_5d.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04908
import Theorems.hex_04.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04909
import Theorems.hex_8d.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04910
import Theorems.hex_7b.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04911
import Theorems.hex_3a.hex_2e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04912
import Theorems.hex_5e.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04913
import Theorems.hex_2b.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04914
import Theorems.hex_9c.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04915
import Theorems.hex_73.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04916
import Theorems.hex_c1.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04917
import Theorems.hex_2b.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04918
import Theorems.hex_ca.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04919
import Theorems.hex_e5.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04920
import Theorems.hex_72.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04921
import Theorems.hex_69.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04922
import Theorems.hex_47.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04923
import Theorems.hex_92.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04924
import Theorems.hex_17.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04925
import Theorems.hex_b4.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04926
import Theorems.hex_50.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04927
import Theorems.hex_22.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04928
import Theorems.hex_a4.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04929
import Theorems.hex_7a.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04930
import Theorems.hex_f2.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04931
import Theorems.hex_59.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04932
import Theorems.hex_aa.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04933
import Theorems.hex_df.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04934
import Theorems.hex_b2.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04935
import Theorems.hex_03.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04936
import Theorems.hex_36.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04937
import Theorems.hex_59.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04938
import Theorems.hex_ce.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04939
import Theorems.hex_49.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04940
import Theorems.hex_cd.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04941
import Theorems.hex_3c.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04942
import Theorems.hex_ef.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04943
import Theorems.hex_9b.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04944
import Theorems.hex_d1.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04945
import Theorems.hex_c0.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04946
import Theorems.hex_74.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04947
import Theorems.hex_c4.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04948
import Theorems.hex_4c.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04949
import Theorems.hex_bd.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04950

theorem solution (n : Nat)
    (hn : 2345869641159829 < n) (hupper : n <= 2701984647071959) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_2517646750880171 : n ≤ 2517646750880171 then
    if h_2426809703535983 : n ≤ 2426809703535983 then
      if h_2385992614753841 : n ≤ 2385992614753841 then
        if h_2365846527192761 : n ≤ 2365846527192761 then
          if h_2352508552559941 : n ≤ 2352508552559941 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04901 n (by omega) (by omega)
          else
            if h_2359168990663231 : n ≤ 2359168990663231 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04902 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04903 n (by omega) (by omega)
        else
          if h_2372541097622737 : n ≤ 2372541097622737 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04904 n (by omega) (by omega)
          else
            if h_2379258398097923 : n ≤ 2379258398097923 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04905 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04906 n (by omega) (by omega)
      else
        if h_2406315750704053 : n ≤ 2406315750704053 then
          if h_2392747896369653 : n ≤ 2392747896369653 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04907 n (by omega) (by omega)
          else
            if h_2399522423347747 : n ≤ 2399522423347747 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04908 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04909 n (by omega) (by omega)
        else
          if h_2413128601569131 : n ≤ 2413128601569131 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04910 n (by omega) (by omega)
          else
            if h_2419959643433693 : n ≤ 2419959643433693 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04911 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04912 n (by omega) (by omega)
    else
      if h_2468320329063619 : n ≤ 2468320329063619 then
        if h_2447480099880251 : n ≤ 2447480099880251 then
          if h_2433680493758023 : n ≤ 2433680493758023 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04913 n (by omega) (by omega)
          else
            if h_2440570480056977 : n ≤ 2440570480056977 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04914 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04915 n (by omega) (by omega)
        else
          if h_2454408208827139 : n ≤ 2454408208827139 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04916 n (by omega) (by omega)
          else
            if h_2461354539575341 : n ≤ 2461354539575341 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04917 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04918 n (by omega) (by omega)
      else
        if h_2489342505380567 : n ≤ 2489342505380567 then
          if h_2475308299241797 : n ≤ 2475308299241797 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04919 n (by omega) (by omega)
          else
            if h_2482315312934731 : n ≤ 2482315312934731 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04920 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04921 n (by omega) (by omega)
        else
          if h_2503454215643027 : n ≤ 2503454215643027 then
            if h_2496389729470859 : n ≤ 2496389729470859 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04922 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04923 n (by omega) (by omega)
          else
            if h_2510539106014943 : n ≤ 2510539106014943 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04924 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04925 n (by omega) (by omega)
  else
    if h_2604496621192091 : n ≤ 2604496621192091 then
      if h_2560705827018973 : n ≤ 2560705827018973 then
        if h_2539082885162171 : n ≤ 2539082885162171 then
          if h_2524773085937693 : n ≤ 2524773085937693 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04926 n (by omega) (by omega)
          else
            if h_2531914727385431 : n ≤ 2531914727385431 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04927 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04928 n (by omega) (by omega)
        else
          if h_2546270858632981 : n ≤ 2546270858632981 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04929 n (by omega) (by omega)
          else
            if h_2553476875140431 : n ≤ 2553476875140431 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04930 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04931 n (by omega) (by omega)
      else
        if h_2582508263504467 : n ≤ 2582508263504467 then
          if h_2567955641836811 : n ≤ 2567955641836811 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04932 n (by omega) (by omega)
          else
            if h_2575224632154407 : n ≤ 2575224632154407 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04933 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04934 n (by omega) (by omega)
        else
          if h_2589817863281911 : n ≤ 2589817863281911 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04935 n (by omega) (by omega)
          else
            if h_2597144309092391 : n ≤ 2597144309092391 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04936 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04937 n (by omega) (by omega)
    else
      if h_2649048596925529 : n ≤ 2649048596925529 then
        if h_2626678949607157 : n ≤ 2626678949607157 then
          if h_2611870060452839 : n ≤ 2611870060452839 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04938 n (by omega) (by omega)
          else
            if h_2619264359603909 : n ≤ 2619264359603909 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04939 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04940 n (by omega) (by omega)
        else
          if h_2634115724013031 : n ≤ 2634115724013031 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04941 n (by omega) (by omega)
          else
            if h_2641571231413159 : n ≤ 2641571231413159 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04942 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04943 n (by omega) (by omega)
      else
        if h_2671606964215373 : n ≤ 2671606964215373 then
          if h_2656547769416549 : n ≤ 2656547769416549 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04944 n (by omega) (by omega)
          else
            if h_2664064871834543 : n ≤ 2664064871834543 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04945 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04946 n (by omega) (by omega)
        else
          if h_2686752879500891 : n ≤ 2686752879500891 then
            if h_2679168928273949 : n ≤ 2679168928273949 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04947 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04948 n (by omega) (by omega)
          else
            if h_2694358658770673 : n ≤ 2694358658770673 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04949 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04950 n (by omega) (by omega)
