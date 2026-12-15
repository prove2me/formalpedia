-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp159
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:01.278708+00:00
-- url     : https://prove2.me/submissions/ebcffc45-0994-43f5-8328-d64310ab5126

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_6c.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07885
import Theorems.hex_d5.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07886
import Theorems.hex_54.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07887
import Theorems.hex_7b.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07888
import Theorems.hex_45.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07889
import Theorems.hex_d7.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07890
import Theorems.hex_9c.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07891
import Theorems.hex_6b.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07892
import Theorems.hex_aa.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07893
import Theorems.hex_c4.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07894
import Theorems.hex_5d.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07895
import Theorems.hex_49.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07896
import Theorems.hex_b2.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07897
import Theorems.hex_33.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07898
import Theorems.hex_86.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07899
import Theorems.hex_b1.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07900
import Theorems.hex_77.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07901
import Theorems.hex_e3.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07902
import Theorems.hex_32.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07903
import Theorems.hex_aa.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07904
import Theorems.hex_3d.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07905
import Theorems.hex_f7.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07906
import Theorems.hex_43.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07907
import Theorems.hex_fa.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07908
import Theorems.hex_de.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07909
import Theorems.hex_1f.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07910
import Theorems.hex_78.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07911
import Theorems.hex_9a.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07912
import Theorems.hex_e9.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07913
import Theorems.hex_e2.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07914
import Theorems.hex_d5.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07915
import Theorems.hex_39.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07916
import Theorems.hex_d7.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07917
import Theorems.hex_8b.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07918
import Theorems.hex_3a.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07919
import Theorems.hex_41.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07920
import Theorems.hex_81.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07921
import Theorems.hex_de.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07922
import Theorems.hex_61.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07923
import Theorems.hex_08.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07924
import Theorems.hex_d5.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07925
import Theorems.hex_66.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07926
import Theorems.hex_2d.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07927
import Theorems.hex_75.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07928
import Theorems.hex_08.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07929
import Theorems.hex_73.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07930
import Theorems.hex_17.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07931
import Theorems.hex_91.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07932
import Theorems.hex_0f.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07933

theorem solution (n : Nat)
    (hn : 10816557704663328019 < n) (hupper : n <= 12423819217158574193) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_11575989636431613179 : n ≤ 11575989636431613179 then
    if h_11189833385870506039 : n ≤ 11189833385870506039 then
      if h_11001612276196946519 : n ≤ 11001612276196946519 then
        if h_10908692654410059337 : n ≤ 10908692654410059337 then
          if h_10847182438417416677 : n ≤ 10847182438417416677 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07885 n (by omega) (by omega)
          else
            if h_10877894060030258953 : n ≤ 10877894060030258953 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07886 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07887 n (by omega) (by omega)
        else
          if h_10939578426316599529 : n ≤ 10939578426316599529 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07888 n (by omega) (by omega)
          else
            if h_10970551375453184687 : n ≤ 10970551375453184687 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07889 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07890 n (by omega) (by omega)
      else
        if h_11095323770793968011 : n ≤ 11095323770793968011 then
          if h_11032761210325921501 : n ≤ 11032761210325921501 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07891 n (by omega) (by omega)
          else
            if h_11063998303936923311 : n ≤ 11063998303936923311 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07892 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07893 n (by omega) (by omega)
        else
          if h_11126737778913780433 : n ≤ 11126737778913780433 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07894 n (by omega) (by omega)
          else
            if h_11158240976409686479 : n ≤ 11158240976409686479 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07895 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07896 n (by omega) (by omega)
    else
      if h_11381274208299825779 : n ≤ 11381274208299825779 then
        if h_11285148183592271983 : n ≤ 11285148183592271983 then
          if h_11221515196416632179 : n ≤ 11221515196416632179 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07897 n (by omega) (by omega)
          else
            if h_11253286685240948129 : n ≤ 11253286685240948129 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07898 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07899 n (by omega) (by omega)
        else
          if h_11317099902537442807 : n ≤ 11317099902537442807 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07900 n (by omega) (by omega)
          else
            if h_11349142087656104383 : n ≤ 11349142087656104383 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07901 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07902 n (by omega) (by omega)
      else
        if h_11478219034790463359 : n ≤ 11478219034790463359 then
          if h_11413497921831418607 : n ≤ 11413497921831418607 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07903 n (by omega) (by omega)
          else
            if h_11445812697752893283 : n ≤ 11445812697752893283 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07904 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07905 n (by omega) (by omega)
        else
          if h_11510717323544654791 : n ≤ 11510717323544654791 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07906 n (by omega) (by omega)
          else
            if h_11543307509705489911 : n ≤ 11543307509705489911 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07907 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07908 n (by omega) (by omega)
  else
    if h_11975473730315685059 : n ≤ 11975473730315685059 then
      if h_11774037544125691547 : n ≤ 11774037544125691547 then
        if h_11674593615738689003 : n ≤ 11674593615738689003 then
          if h_11608764819202722649 : n ≤ 11608764819202722649 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07909 n (by omega) (by omega)
          else
            if h_11641632744265080047 : n ≤ 11641632744265080047 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07910 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07911 n (by omega) (by omega)
        else
          if h_11707647917184459599 : n ≤ 11707647917184459599 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07912 n (by omega) (by omega)
          else
            if h_11740795806729650939 : n ≤ 11740795806729650939 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07913 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07914 n (by omega) (by omega)
      else
        if h_11874328575701731873 : n ≤ 11874328575701731873 then
          if h_11807373377111810899 : n ≤ 11807373377111810899 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07915 n (by omega) (by omega)
          else
            if h_11840803670157143821 : n ≤ 11840803670157143821 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07916 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07917 n (by omega) (by omega)
        else
          if h_11907948273575589449 : n ≤ 11907948273575589449 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07918 n (by omega) (by omega)
          else
            if h_11941663234644516973 : n ≤ 11941663234644516973 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07919 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07920 n (by omega) (by omega)
    else
      if h_12180355836877149431 : n ≤ 12180355836877149431 then
        if h_12077480404887213473 : n ≤ 12077480404887213473 then
          if h_12009379838150775841 : n ≤ 12009379838150775841 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07921 n (by omega) (by omega)
          else
            if h_12043381928242464967 : n ≤ 12043381928242464967 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07922 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07923 n (by omega) (by omega)
        else
          if h_12111675389824346711 : n ≤ 12111675389824346711 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07924 n (by omega) (by omega)
          else
            if h_12145966906716801097 : n ≤ 12145966906716801097 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07925 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07926 n (by omega) (by omega)
      else
        if h_12284107308567224803 : n ≤ 12284107308567224803 then
          if h_12214841981738606543 : n ≤ 12214841981738606543 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07927 n (by omega) (by omega)
          else
            if h_12249425792769958033 : n ≤ 12249425792769958033 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07928 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07929 n (by omega) (by omega)
        else
          if h_12353765865222523061 : n ≤ 12353765865222523061 then
            if h_12318887389413421967 : n ≤ 12318887389413421967 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07930 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07931 n (by omega) (by omega)
          else
            if h_12388743169836437323 : n ≤ 12388743169836437323 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07932 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07933 n (by omega) (by omega)
