-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp139
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:20.131389+00:00
-- url     : https://prove2.me/submissions/25b2e928-cd2f-4383-a5a7-a5bbf4fefe49

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_d6.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06901
import Theorems.hex_a0.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06902
import Theorems.hex_35.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06903
import Theorems.hex_e7.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06904
import Theorems.hex_75.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06905
import Theorems.hex_e5.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06906
import Theorems.hex_7b.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06907
import Theorems.hex_f2.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06908
import Theorems.hex_d0.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06909
import Theorems.hex_56.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06910
import Theorems.hex_f3.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06911
import Theorems.hex_38.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06912
import Theorems.hex_08.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06913
import Theorems.hex_e6.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06914
import Theorems.hex_60.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06915
import Theorems.hex_b6.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06916
import Theorems.hex_6c.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06917
import Theorems.hex_7e.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06918
import Theorems.hex_05.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06919
import Theorems.hex_c4.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06920
import Theorems.hex_46.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06921
import Theorems.hex_51.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06922
import Theorems.hex_2a.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06923
import Theorems.hex_30.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06924
import Theorems.hex_64.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06925
import Theorems.hex_42.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06926
import Theorems.hex_31.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06927
import Theorems.hex_15.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06928
import Theorems.hex_19.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06929
import Theorems.hex_70.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06930
import Theorems.hex_67.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06931
import Theorems.hex_ce.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06932
import Theorems.hex_f0.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06933
import Theorems.hex_e6.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06934
import Theorems.hex_88.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06935
import Theorems.hex_6c.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06936
import Theorems.hex_85.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06937
import Theorems.hex_15.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06938
import Theorems.hex_b0.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06939
import Theorems.hex_cf.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06940
import Theorems.hex_4f.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06941
import Theorems.hex_e2.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06942
import Theorems.hex_ca.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06943
import Theorems.hex_97.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06944
import Theorems.hex_73.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06945
import Theorems.hex_30.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06946
import Theorems.hex_dd.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06947
import Theorems.hex_1a.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06948
import Theorems.hex_cf.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06949
import Theorems.hex_e6.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06950

theorem solution (n : Nat)
    (hn : 669672189073886627 < n) (hupper : n <= 771356764495307657) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_718718300983128293 : n ≤ 718718300983128293 then
    if h_692782032476824867 : n ≤ 692782032476824867 then
      if h_681129119489376373 : n ≤ 681129119489376373 then
        if h_675376320722271653 : n ≤ 675376320722271653 then
          if h_671568213461369723 : n ≤ 671568213461369723 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06901 n (by omega) (by omega)
          else
            if h_673469608258425791 : n ≤ 673469608258425791 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06902 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06903 n (by omega) (by omega)
        else
          if h_677288511840573419 : n ≤ 677288511840573419 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06904 n (by omega) (by omega)
          else
            if h_679206122431679411 : n ≤ 679206122431679411 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06905 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06906 n (by omega) (by omega)
      else
        if h_686930852965540957 : n ≤ 686930852965540957 then
          if h_683057587143412903 : n ≤ 683057587143412903 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06907 n (by omega) (by omega)
          else
            if h_684991508776141913 : n ≤ 684991508776141913 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06908 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06909 n (by omega) (by omega)
        else
          if h_688875765605731579 : n ≤ 688875765605731579 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06910 n (by omega) (by omega)
          else
            if h_690826152141119173 : n ≤ 690826152141119173 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06911 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06912 n (by omega) (by omega)
    else
      if h_704634219214608821 : n ≤ 704634219214608821 then
        if h_698683088862491899 : n ≤ 698683088862491899 then
          if h_694743478351687703 : n ≤ 694743478351687703 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06913 n (by omega) (by omega)
          else
            if h_696710508248847601 : n ≤ 696710508248847601 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06914 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06915 n (by omega) (by omega)
        else
          if h_700661241966379571 : n ≤ 700661241966379571 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06916 n (by omega) (by omega)
          else
            if h_702644909097444343 : n ≤ 702644909097444343 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06917 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06918 n (by omega) (by omega)
      else
        if h_710636227291113581 : n ≤ 710636227291113581 then
          if h_706629249944142089 : n ≤ 706629249944142089 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06919 n (by omega) (by omega)
          else
            if h_708629915843868899 : n ≤ 708629915843868899 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06920 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06921 n (by omega) (by omega)
        else
          if h_714665778563730319 : n ≤ 714665778563730319 then
            if h_712648150530545003 : n ≤ 712648150530545003 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06922 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06923 n (by omega) (by omega)
          else
            if h_716689148929014137 : n ≤ 716689148929014137 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06924 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06925 n (by omega) (by omega)
  else
    if h_743520674148754141 : n ≤ 743520674148754141 then
      if h_731014320544315573 : n ≤ 731014320544315573 then
        if h_724840249009950001 : n ≤ 724840249009950001 then
          if h_720753185792563057 : n ≤ 720753185792563057 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06926 n (by omega) (by omega)
          else
            if h_722793810759381083 : n ≤ 722793810759381083 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06927 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06928 n (by omega) (by omega)
        else
          if h_726892472118669613 : n ≤ 726892472118669613 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06929 n (by omega) (by omega)
          else
            if h_728950504506859259 : n ≤ 728950504506859259 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06930 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06931 n (by omega) (by omega)
      else
        if h_737241031363899103 : n ≤ 737241031363899103 then
          if h_733084035341302699 : n ≤ 733084035341302699 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06932 n (by omega) (by omega)
          else
            if h_735159620359502941 : n ≤ 735159620359502941 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06933 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06934 n (by omega) (by omega)
        else
          if h_739328373501848441 : n ≤ 739328373501848441 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06935 n (by omega) (by omega)
          else
            if h_741421544005418543 : n ≤ 741421544005418543 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06936 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06937 n (by omega) (by omega)
    else
      if h_756240986073273277 : n ≤ 756240986073273277 then
        if h_749853793498004609 : n ≤ 749853793498004609 then
          if h_745625773166987017 : n ≤ 745625773166987017 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06938 n (by omega) (by omega)
          else
            if h_747736819158684673 : n ≤ 747736819158684673 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06939 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06940 n (by omega) (by omega)
        else
          if h_751976821563866399 : n ≤ 751976821563866399 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06941 n (by omega) (by omega)
          else
            if h_754105884912626219 : n ≤ 754105884912626219 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06942 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06943 n (by omega) (by omega)
      else
        if h_762682598916742201 : n ≤ 762682598916742201 then
          if h_758382132577816547 : n ≤ 758382132577816547 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06944 n (by omega) (by omega)
          else
            if h_760529316281221843 : n ≤ 760529316281221843 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06945 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06946 n (by omega) (by omega)
        else
          if h_767007428918094757 : n ≤ 767007428918094757 then
            if h_764841974296670833 : n ≤ 764841974296670833 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06947 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06948 n (by omega) (by omega)
          else
            if h_769179000245042159 : n ≤ 769179000245042159 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06949 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06950 n (by omega) (by omega)
