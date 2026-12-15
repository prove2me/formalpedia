-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp097
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:54.837758+00:00
-- url     : https://prove2.me/submissions/d028bb92-d992-49dd-985b-04d3b5517bcc

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_24.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04801
import Theorems.hex_1d.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04802
import Theorems.hex_b7.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04803
import Theorems.hex_7c.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04804
import Theorems.hex_50.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04805
import Theorems.hex_7b.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04806
import Theorems.hex_0b.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04807
import Theorems.hex_b2.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04808
import Theorems.hex_f9.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04809
import Theorems.hex_82.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04810
import Theorems.hex_53.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04811
import Theorems.hex_7b.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04812
import Theorems.hex_90.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04813
import Theorems.hex_e7.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04814
import Theorems.hex_70.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04815
import Theorems.hex_37.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04816
import Theorems.hex_d2.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04817
import Theorems.hex_20.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04818
import Theorems.hex_2b.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04819
import Theorems.hex_bd.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04820
import Theorems.hex_57.hex_d4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04821
import Theorems.hex_62.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04822
import Theorems.hex_dc.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04823
import Theorems.hex_a9.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04824
import Theorems.hex_91.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04825
import Theorems.hex_d5.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04826
import Theorems.hex_9d.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04827
import Theorems.hex_5d.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04828
import Theorems.hex_b1.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04829
import Theorems.hex_cc.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04830
import Theorems.hex_de.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04831
import Theorems.hex_c5.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04832
import Theorems.hex_5a.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04833
import Theorems.hex_6b.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04834
import Theorems.hex_b6.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04835
import Theorems.hex_f4.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04836
import Theorems.hex_b2.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04837
import Theorems.hex_3c.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04838
import Theorems.hex_57.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04839
import Theorems.hex_2e.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04840
import Theorems.hex_74.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04841
import Theorems.hex_06.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04842
import Theorems.hex_c3.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04843
import Theorems.hex_6c.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04844
import Theorems.hex_ee.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04845
import Theorems.hex_93.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04846
import Theorems.hex_e3.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04847
import Theorems.hex_51.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04848
import Theorems.hex_35.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04849
import Theorems.hex_0f.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04850

theorem solution (n : Nat)
    (hn : 1768250287586501 < n) (hupper : n <= 2036672748741173) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_1897725041145617 : n ≤ 1897725041145617 then
    if h_1829257856578409 : n ≤ 1829257856578409 then
      if h_1798496494670459 : n ≤ 1798496494670459 then
        if h_1783306869011153 : n ≤ 1783306869011153 then
          if h_1773254729559527 : n ≤ 1773254729559527 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04801 n (by omega) (by omega)
          else
            if h_1778274676801501 : n ≤ 1778274676801501 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04802 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04803 n (by omega) (by omega)
        else
          if h_1788355647698909 : n ≤ 1788355647698909 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04804 n (by omega) (by omega)
          else
            if h_1793419015528073 : n ≤ 1793419015528073 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04805 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04806 n (by omega) (by omega)
      else
        if h_1813814503154443 : n ≤ 1813814503154443 then
          if h_1803588202717307 : n ≤ 1803588202717307 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04807 n (by omega) (by omega)
          else
            if h_1808693571041893 : n ≤ 1808693571041893 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04808 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04809 n (by omega) (by omega)
        else
          if h_1818948388522571 : n ≤ 1818948388522571 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04810 n (by omega) (by omega)
          else
            if h_1824094223495743 : n ≤ 1824094223495743 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04811 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04812 n (by omega) (by omega)
    else
      if h_1860543772318753 : n ≤ 1860543772318753 then
        if h_1844835567471269 : n ≤ 1844835567471269 then
          if h_1834436579637107 : n ≤ 1834436579637107 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04813 n (by omega) (by omega)
          else
            if h_1839629743137619 : n ≤ 1839629743137619 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04814 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04815 n (by omega) (by omega)
        else
          if h_1850056154174251 : n ≤ 1850056154174251 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04816 n (by omega) (by omega)
          else
            if h_1855291521914179 : n ≤ 1855291521914179 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04817 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04818 n (by omega) (by omega)
      else
        if h_1876387444428463 : n ≤ 1876387444428463 then
          if h_1865810624184011 : n ≤ 1865810624184011 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04819 n (by omega) (by omega)
          else
            if h_1871093047800377 : n ≤ 1871093047800377 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04820 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04821 n (by omega) (by omega)
        else
          if h_1887027350747743 : n ≤ 1887027350747743 then
            if h_1881699734718161 : n ≤ 1881699734718161 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04822 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04823 n (by omega) (by omega)
          else
            if h_1892368326627601 : n ≤ 1892368326627601 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04824 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04825 n (by omega) (by omega)
  else
    if h_1963193984825839 : n ≤ 1963193984825839 then
      if h_1930179573114229 : n ≤ 1930179573114229 then
        if h_1913880593767847 : n ≤ 1913880593767847 then
          if h_1903095171058009 : n ≤ 1903095171058009 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04826 n (by omega) (by omega)
          else
            if h_1908479441496977 : n ≤ 1908479441496977 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04827 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04828 n (by omega) (by omega)
        else
          if h_1919298401015857 : n ≤ 1919298401015857 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04829 n (by omega) (by omega)
          else
            if h_1924730624094827 : n ≤ 1924730624094827 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04830 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04831 n (by omega) (by omega)
      else
        if h_1946617457941987 : n ≤ 1946617457941987 then
          if h_1935643790778547 : n ≤ 1935643790778547 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04832 n (by omega) (by omega)
          else
            if h_1941123487588777 : n ≤ 1941123487588777 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04833 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04834 n (by omega) (by omega)
        else
          if h_1952128560828079 : n ≤ 1952128560828079 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04835 n (by omega) (by omega)
          else
            if h_1957651611491347 : n ≤ 1957651611491347 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04836 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04837 n (by omega) (by omega)
    else
      if h_1996770486259763 : n ≤ 1996770486259763 then
        if h_1979911630160923 : n ≤ 1979911630160923 then
          if h_1968749337790643 : n ≤ 1968749337790643 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04838 n (by omega) (by omega)
          else
            if h_1974321875015507 : n ≤ 1974321875015507 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04839 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04840 n (by omega) (by omega)
        else
          if h_1985512850001539 : n ≤ 1985512850001539 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04841 n (by omega) (by omega)
          else
            if h_1991133139711801 : n ≤ 1991133139711801 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04842 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04843 n (by omega) (by omega)
      else
        if h_2013775486978679 : n ≤ 2013775486978679 then
          if h_2002423769061979 : n ≤ 2002423769061979 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04844 n (by omega) (by omega)
          else
            if h_2008091314417247 : n ≤ 2008091314417247 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04845 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04846 n (by omega) (by omega)
        else
          if h_2025191691891869 : n ≤ 2025191691891869 then
            if h_2019475510722409 : n ≤ 2019475510722409 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04847 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04848 n (by omega) (by omega)
          else
            if h_2030925416379329 : n ≤ 2030925416379329 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04849 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04850 n (by omega) (by omega)
