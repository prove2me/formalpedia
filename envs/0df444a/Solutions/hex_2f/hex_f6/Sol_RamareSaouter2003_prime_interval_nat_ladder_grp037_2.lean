-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp037
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:25.015827+00:00
-- url     : https://prove2.me/submissions/13dac3e3-be2a-47c0-b37c-25b603193024

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_bb.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01801
import Theorems.hex_e3.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01802
import Theorems.hex_9b.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01803
import Theorems.hex_79.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01804
import Theorems.hex_18.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01805
import Theorems.hex_55.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01806
import Theorems.hex_78.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01807
import Theorems.hex_30.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01808
import Theorems.hex_05.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01809
import Theorems.hex_f7.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01810
import Theorems.hex_79.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01811
import Theorems.hex_18.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01812
import Theorems.hex_eb.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01813
import Theorems.hex_06.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01814
import Theorems.hex_2b.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01815
import Theorems.hex_9b.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01816
import Theorems.hex_57.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01817
import Theorems.hex_26.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01818
import Theorems.hex_94.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01819
import Theorems.hex_ee.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01820
import Theorems.hex_2a.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01821
import Theorems.hex_7f.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01822
import Theorems.hex_fb.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01823
import Theorems.hex_c9.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01824
import Theorems.hex_c5.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01825
import Theorems.hex_f3.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01826
import Theorems.hex_0f.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01827
import Theorems.hex_8d.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01828
import Theorems.hex_12.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01829
import Theorems.hex_a0.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01830
import Theorems.hex_16.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01831
import Theorems.hex_f3.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01832
import Theorems.hex_5c.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01833
import Theorems.hex_60.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01834
import Theorems.hex_d2.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01835
import Theorems.hex_ed.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01836
import Theorems.hex_b7.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01837
import Theorems.hex_ea.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01838
import Theorems.hex_60.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01839
import Theorems.hex_73.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01840
import Theorems.hex_da.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01841
import Theorems.hex_97.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01842
import Theorems.hex_08.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01843
import Theorems.hex_cd.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01844
import Theorems.hex_fc.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01845
import Theorems.hex_93.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01846
import Theorems.hex_2d.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01847
import Theorems.hex_97.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01848
import Theorems.hex_eb.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01849
import Theorems.hex_cf.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01850

theorem solution (n : Nat)
    (hn : 755098777861 < n) (hupper : n <= 857157375181) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_804496505083 : n ≤ 804496505083 then
    if h_778415650919 : n ≤ 778415650919 then
      if h_766667763227 : n ≤ 766667763227 then
        if h_760861080517 : n ≤ 760861080517 then
          if h_757014635473 : n ≤ 757014635473 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01801 n (by omega) (by omega)
          else
            if h_758935398811 : n ≤ 758935398811 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01802 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01803 n (by omega) (by omega)
        else
          if h_762791693347 : n ≤ 762791693347 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01804 n (by omega) (by omega)
          else
            if h_764727250003 : n ≤ 764727250003 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01805 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01806 n (by omega) (by omega)
      else
        if h_772519170803 : n ≤ 772519170803 then
          if h_768613245901 : n ≤ 768613245901 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01807 n (by omega) (by omega)
          else
            if h_770563710803 : n ≤ 770563710803 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01808 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01809 n (by omega) (by omega)
        else
          if h_774479638873 : n ≤ 774479638873 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01810 n (by omega) (by omega)
          else
            if h_776445127897 : n ≤ 776445127897 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01811 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01812 n (by omega) (by omega)
    else
      if h_790345232543 : n ≤ 790345232543 then
        if h_784357553779 : n ≤ 784357553779 then
          if h_780391220867 : n ≤ 780391220867 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01813 n (by omega) (by omega)
          else
            if h_782371850857 : n ≤ 782371850857 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01814 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01815 n (by omega) (by omega)
        else
          if h_786348343031 : n ≤ 786348343031 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01816 n (by omega) (by omega)
          else
            if h_788344231627 : n ≤ 788344231627 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01817 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01818 n (by omega) (by omega)
      else
        if h_796379043311 : n ≤ 796379043311 then
          if h_792351359411 : n ≤ 792351359411 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01819 n (by omega) (by omega)
          else
            if h_794362625213 : n ≤ 794362625213 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01820 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01821 n (by omega) (by omega)
        else
          if h_800427389533 : n ≤ 800427389533 then
            if h_798400626973 : n ≤ 798400626973 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01822 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01823 n (by omega) (by omega)
          else
            if h_802459344397 : n ≤ 802459344397 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01824 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01825 n (by omega) (by omega)
  else
    if h_829353415063 : n ≤ 829353415063 then
      if h_816829545913 : n ≤ 816829545913 then
        if h_810639356369 : n ≤ 810639356369 then
          if h_806538884971 : n ≤ 806538884971 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01826 n (by omega) (by omega)
          else
            if h_808586497561 : n ≤ 808586497561 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01827 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01828 n (by omega) (by omega)
        else
          if h_812697474959 : n ≤ 812697474959 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01829 n (by omega) (by omega)
          else
            if h_814760866949 : n ≤ 814760866949 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01830 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01831 n (by omega) (by omega)
      else
        if h_823067441743 : n ≤ 823067441743 then
          if h_818903525569 : n ≤ 818903525569 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01832 n (by omega) (by omega)
          else
            if h_820982819641 : n ≤ 820982819641 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01833 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01834 n (by omega) (by omega)
        else
          if h_825157405847 : n ≤ 825157405847 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01835 n (by omega) (by omega)
          else
            if h_827252725643 : n ≤ 827252725643 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01836 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01837 n (by omega) (by omega)
    else
      if h_842071092491 : n ≤ 842071092491 then
        if h_835687839713 : n ≤ 835687839713 then
          if h_831459487907 : n ≤ 831459487907 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01838 n (by omega) (by omega)
          else
            if h_833570958149 : n ≤ 833570958149 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01839 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01840 n (by omega) (by omega)
        else
          if h_837810146603 : n ≤ 837810146603 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01841 n (by omega) (by omega)
          else
            if h_839937892853 : n ≤ 839937892853 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01842 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01843 n (by omega) (by omega)
      else
        if h_848503553197 : n ≤ 848503553197 then
          if h_844209759691 : n ≤ 844209759691 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01844 n (by omega) (by omega)
          else
            if h_846353908553 : n ≤ 846353908553 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01845 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01846 n (by omega) (by omega)
        else
          if h_852819387011 : n ≤ 852819387011 then
            if h_850658707957 : n ≤ 850658707957 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01847 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01848 n (by omega) (by omega)
          else
            if h_854985604663 : n ≤ 854985604663 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01849 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01850 n (by omega) (by omega)
