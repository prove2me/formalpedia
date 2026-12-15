-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp056
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:08.02675+00:00
-- url     : https://prove2.me/submissions/d8160ee3-734e-477b-b340-9cc6986d0e1b

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_12.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02751
import Theorems.hex_95.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02752
import Theorems.hex_d8.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02753
import Theorems.hex_00.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02754
import Theorems.hex_b3.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02755
import Theorems.hex_aa.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02756
import Theorems.hex_db.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02757
import Theorems.hex_29.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02758
import Theorems.hex_04.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02759
import Theorems.hex_04.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02760
import Theorems.hex_a2.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02761
import Theorems.hex_f7.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02762
import Theorems.hex_35.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02763
import Theorems.hex_84.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02764
import Theorems.hex_4b.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02765
import Theorems.hex_d1.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02766
import Theorems.hex_45.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02767
import Theorems.hex_06.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02768
import Theorems.hex_2a.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02769
import Theorems.hex_36.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02770
import Theorems.hex_5e.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02771
import Theorems.hex_b1.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02772
import Theorems.hex_25.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02773
import Theorems.hex_32.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02774
import Theorems.hex_61.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02775
import Theorems.hex_9c.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02776
import Theorems.hex_e1.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02777
import Theorems.hex_d1.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02778
import Theorems.hex_57.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02779
import Theorems.hex_51.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02780
import Theorems.hex_75.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02781
import Theorems.hex_85.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02782
import Theorems.hex_ec.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02783
import Theorems.hex_3d.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02784
import Theorems.hex_be.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02785
import Theorems.hex_c1.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02786
import Theorems.hex_70.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02787
import Theorems.hex_28.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02788
import Theorems.hex_5c.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02789
import Theorems.hex_8a.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02790
import Theorems.hex_f6.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02791
import Theorems.hex_d1.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02792
import Theorems.hex_c3.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02793
import Theorems.hex_5c.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02794
import Theorems.hex_24.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02795
import Theorems.hex_af.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02796
import Theorems.hex_e9.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02797
import Theorems.hex_42.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02798
import Theorems.hex_a0.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02799
import Theorems.hex_67.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02800

theorem solution (n : Nat)
    (hn : 8179930630579 < n) (hupper : n <= 9255959571041) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_8701327899161 : n ≤ 8701327899161 then
    if h_8426182467809 : n ≤ 8426182467809 then
      if h_8302143582763 : n ≤ 8302143582763 then
        if h_8240810554297 : n ≤ 8240810554297 then
          if h_8200173800633 : n ≤ 8200173800633 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02751 n (by omega) (by omega)
          else
            if h_8220467067193 : n ≤ 8220467067193 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02752 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02753 n (by omega) (by omega)
        else
          if h_8261204386157 : n ≤ 8261204386157 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02754 n (by omega) (by omega)
          else
            if h_8281648687313 : n ≤ 8281648687313 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02755 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02756 n (by omega) (by omega)
      else
        if h_8363933088139 : n ≤ 8363933088139 then
          if h_8322689197657 : n ≤ 8322689197657 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02757 n (by omega) (by omega)
          else
            if h_8343285657571 : n ≤ 8343285657571 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02758 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02759 n (by omega) (by omega)
        else
          if h_8384631615653 : n ≤ 8384631615653 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02760 n (by omega) (by omega)
          else
            if h_8405381366593 : n ≤ 8405381366593 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02761 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02762 n (by omega) (by omega)
    else
      if h_8552074566521 : n ≤ 8552074566521 then
        if h_8488895144531 : n ≤ 8488895144531 then
          if h_8447035046257 : n ≤ 8447035046257 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02763 n (by omega) (by omega)
          else
            if h_8467939229261 : n ≤ 8467939229261 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02764 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02765 n (by omega) (by omega)
        else
          if h_8509902920269 : n ≤ 8509902920269 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02766 n (by omega) (by omega)
          else
            if h_8530962684721 : n ≤ 8530962684721 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02767 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02768 n (by omega) (by omega)
      else
        if h_8615724207263 : n ≤ 8615724207263 then
          if h_8573238694543 : n ≤ 8573238694543 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02769 n (by omega) (by omega)
          else
            if h_8594455198229 : n ≤ 8594455198229 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02770 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02771 n (by omega) (by omega)
        else
          if h_8658420260953 : n ≤ 8658420260953 then
            if h_8637045851321 : n ≤ 8637045851321 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02772 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02773 n (by omega) (by omega)
          else
            if h_8679847566623 : n ≤ 8679847566623 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02774 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02775 n (by omega) (by omega)
  else
    if h_8963276084263 : n ≤ 8963276084263 then
      if h_8831330831711 : n ≤ 8831330831711 then
        if h_8766088372253 : n ≤ 8766088372253 then
          if h_8722861389691 : n ≤ 8722861389691 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02776 n (by omega) (by omega)
          else
            if h_8744448170177 : n ≤ 8744448170177 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02777 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02778 n (by omega) (by omega)
        else
          if h_8787782128129 : n ≤ 8787782128129 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02779 n (by omega) (by omega)
          else
            if h_8809529570327 : n ≤ 8809529570327 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02780 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02781 n (by omega) (by omega)
      else
        if h_8897058864341 : n ≤ 8897058864341 then
          if h_8853186045463 : n ≤ 8853186045463 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02782 n (by omega) (by omega)
          else
            if h_8875095345041 : n ≤ 8875095345041 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02783 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02784 n (by omega) (by omega)
        else
          if h_8919076737643 : n ≤ 8919076737643 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02785 n (by omega) (by omega)
          else
            if h_8941149099361 : n ≤ 8941149099361 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02786 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02787 n (by omega) (by omega)
    else
      if h_9097192675973 : n ≤ 9097192675973 then
        if h_9029986132151 : n ≤ 9029986132151 then
          if h_8985457827653 : n ≤ 8985457827653 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02788 n (by omega) (by omega)
          else
            if h_9007694464991 : n ≤ 9007694464991 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02789 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02790 n (by omega) (by omega)
        else
          if h_9052332965213 : n ≤ 9052332965213 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02791 n (by omega) (by omega)
          else
            if h_9074735100917 : n ≤ 9074735100917 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02792 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02793 n (by omega) (by omega)
      else
        if h_9164899410883 : n ≤ 9164899410883 then
          if h_9119705827513 : n ≤ 9119705827513 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02794 n (by omega) (by omega)
          else
            if h_9142274693197 : n ≤ 9142274693197 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02795 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02796 n (by omega) (by omega)
        else
          if h_9210316955507 : n ≤ 9210316955507 then
            if h_9187580118869 : n ≤ 9187580118869 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02797 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02798 n (by omega) (by omega)
          else
            if h_9233110059731 : n ≤ 9233110059731 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02799 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02800 n (by omega) (by omega)
