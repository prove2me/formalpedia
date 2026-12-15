-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp079
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:13:32.385845+00:00
-- url     : https://prove2.me/submissions/b56e0503-4253-4eae-b3ba-9ff00c3be3d0

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_34.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03901
import Theorems.hex_11.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03902
import Theorems.hex_ae.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03903
import Theorems.hex_39.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03904
import Theorems.hex_03.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03905
import Theorems.hex_fb.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03906
import Theorems.hex_1d.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03907
import Theorems.hex_9a.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03908
import Theorems.hex_f2.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03909
import Theorems.hex_27.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03910
import Theorems.hex_5a.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03911
import Theorems.hex_3d.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03912
import Theorems.hex_ef.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03913
import Theorems.hex_b7.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03914
import Theorems.hex_5d.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03915
import Theorems.hex_e2.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03916
import Theorems.hex_5c.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03917
import Theorems.hex_f3.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03918
import Theorems.hex_ff.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03919
import Theorems.hex_bb.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03920
import Theorems.hex_59.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03921
import Theorems.hex_36.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03922
import Theorems.hex_db.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03923
import Theorems.hex_c3.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03924
import Theorems.hex_37.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03925
import Theorems.hex_b1.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03926
import Theorems.hex_26.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03927
import Theorems.hex_f9.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03928
import Theorems.hex_3d.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03929
import Theorems.hex_9e.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03930
import Theorems.hex_96.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03931
import Theorems.hex_53.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03932
import Theorems.hex_75.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03933
import Theorems.hex_ce.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03934
import Theorems.hex_3e.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03935
import Theorems.hex_a2.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03936
import Theorems.hex_b9.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03937
import Theorems.hex_b8.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03938
import Theorems.hex_ea.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03939
import Theorems.hex_3a.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03940
import Theorems.hex_92.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03941
import Theorems.hex_9c.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03942
import Theorems.hex_d5.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03943
import Theorems.hex_9d.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03944
import Theorems.hex_38.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03945
import Theorems.hex_8d.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03946
import Theorems.hex_aa.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03947
import Theorems.hex_72.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03948
import Theorems.hex_66.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03949
import Theorems.hex_50.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03950

theorem solution (n : Nat)
    (hn : 140346528528637 < n) (hupper : n <= 160082286934001) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_149292794017519 : n ≤ 149292794017519 then
    if h_144571575434417 : n ≤ 144571575434417 then
      if h_142443387828799 : n ≤ 142443387828799 then
        if h_141391071124151 : n ≤ 141391071124151 then
          if h_140693849157907 : n ≤ 140693849157907 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03901 n (by omega) (by omega)
          else
            if h_141042029314099 : n ≤ 141042029314099 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03902 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03903 n (by omega) (by omega)
        else
          if h_141740976720731 : n ≤ 141740976720731 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03904 n (by omega) (by omega)
          else
            if h_142091748241241 : n ≤ 142091748241241 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03905 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03906 n (by omega) (by omega)
      else
        if h_143503536502061 : n ≤ 143503536502061 then
          if h_142795897631561 : n ≤ 142795897631561 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03907 n (by omega) (by omega)
          else
            if h_143149279802917 : n ≤ 143149279802917 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03908 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03909 n (by omega) (by omega)
        else
          if h_143858669893153 : n ≤ 143858669893153 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03910 n (by omega) (by omega)
          else
            if h_144214682145503 : n ≤ 144214682145503 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03911 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03912 n (by omega) (by omega)
    else
      if h_146731559408717 : n ≤ 146731559408717 then
        if h_145647563349781 : n ≤ 145647563349781 then
          if h_144929351940017 : n ≤ 144929351940017 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03913 n (by omega) (by omega)
          else
            if h_145288013848093 : n ≤ 145288013848093 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03914 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03915 n (by omega) (by omega)
        else
          if h_146008002641621 : n ≤ 146008002641621 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03916 n (by omega) (by omega)
          else
            if h_146369333925253 : n ≤ 146369333925253 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03917 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03918 n (by omega) (by omega)
      else
        if h_147823623213533 : n ≤ 147823623213533 then
          if h_147094681304803 : n ≤ 147094681304803 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03919 n (by omega) (by omega)
          else
            if h_147458701831783 : n ≤ 147458701831783 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03920 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03921 n (by omega) (by omega)
        else
          if h_148556239402037 : n ≤ 148556239402037 then
            if h_148189447678781 : n ≤ 148189447678781 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03922 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03923 n (by omega) (by omega)
          else
            if h_148924020557971 : n ≤ 148924020557971 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03924 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03925 n (by omega) (by omega)
  else
    if h_154315249920389 : n ≤ 154315249920389 then
      if h_151730929985827 : n ≤ 151730929985827 then
        if h_150455563560979 : n ≤ 150455563560979 then
          if h_149662562660561 : n ≤ 149662562660561 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03926 n (by omega) (by omega)
          else
            if h_150033271988491 : n ≤ 150033271988491 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03927 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03928 n (by omega) (by omega)
        else
          if h_150879383940347 : n ≤ 150879383940347 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03929 n (by omega) (by omega)
          else
            if h_151304488474829 : n ≤ 151304488474829 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03930 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03931 n (by omega) (by omega)
      else
        if h_153017591148691 : n ≤ 153017591148691 then
          if h_152158662695867 : n ≤ 152158662695867 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03932 n (by omega) (by omega)
          else
            if h_152587713643303 : n ≤ 152587713643303 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03933 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03934 n (by omega) (by omega)
        else
          if h_153448048400681 : n ≤ 153448048400681 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03935 n (by omega) (by omega)
          else
            if h_153880798099921 : n ≤ 153880798099921 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03936 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03937 n (by omega) (by omega)
    else
      if h_156948702271541 : n ≤ 156948702271541 then
        if h_155625473242649 : n ≤ 155625473242649 then
          if h_154750811665949 : n ≤ 154750811665949 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03938 n (by omega) (by omega)
          else
            if h_155187709885067 : n ≤ 155187709885067 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03939 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03940 n (by omega) (by omega)
        else
          if h_156065302933627 : n ≤ 156065302933627 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03941 n (by omega) (by omega)
          else
            if h_156506302691969 : n ≤ 156506302691969 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03942 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03943 n (by omega) (by omega)
      else
        if h_158283445391993 : n ≤ 158283445391993 then
          if h_157392152498479 : n ≤ 157392152498479 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03944 n (by omega) (by omega)
          else
            if h_157837308998903 : n ≤ 157837308998903 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03945 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03946 n (by omega) (by omega)
        else
          if h_159179905299071 : n ≤ 159179905299071 then
            if h_158731094813999 : n ≤ 158731094813999 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03947 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03948 n (by omega) (by omega)
          else
            if h_159630411144641 : n ≤ 159630411144641 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03949 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03950 n (by omega) (by omega)
