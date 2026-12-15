-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp013
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:46.94133+00:00
-- url     : https://prove2.me/submissions/1b82cfc4-70c3-4f34-9676-755d91650fb7

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_5b.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00601
import Theorems.hex_3f.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00602
import Theorems.hex_71.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00603
import Theorems.hex_ed.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00604
import Theorems.hex_2f.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00605
import Theorems.hex_1e.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00606
import Theorems.hex_18.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00607
import Theorems.hex_43.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00608
import Theorems.hex_16.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00609
import Theorems.hex_a7.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00610
import Theorems.hex_84.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00611
import Theorems.hex_71.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00612
import Theorems.hex_bb.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00613
import Theorems.hex_ad.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00614
import Theorems.hex_d4.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00615
import Theorems.hex_3f.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00616
import Theorems.hex_38.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00617
import Theorems.hex_f3.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00618
import Theorems.hex_a2.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00619
import Theorems.hex_5e.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00620
import Theorems.hex_37.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00621
import Theorems.hex_b0.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00622
import Theorems.hex_ab.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00623
import Theorems.hex_c1.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00624
import Theorems.hex_e4.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00625
import Theorems.hex_aa.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00626
import Theorems.hex_c8.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00627
import Theorems.hex_79.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00628
import Theorems.hex_60.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00629
import Theorems.hex_5e.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00630
import Theorems.hex_68.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00631
import Theorems.hex_7b.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00632
import Theorems.hex_91.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00633
import Theorems.hex_0c.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00634
import Theorems.hex_12.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00635
import Theorems.hex_43.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00636
import Theorems.hex_fa.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00637
import Theorems.hex_43.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00638
import Theorems.hex_74.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00639
import Theorems.hex_de.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00640
import Theorems.hex_77.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00641
import Theorems.hex_b5.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00642
import Theorems.hex_d6.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00643
import Theorems.hex_c3.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00644
import Theorems.hex_1a.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00645
import Theorems.hex_22.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00646
import Theorems.hex_7e.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00647
import Theorems.hex_ca.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00648
import Theorems.hex_23.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00649
import Theorems.hex_4a.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00650

theorem solution (n : Nat)
    (hn : 40472556721 < n) (hupper : n <= 45340845131) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_42836031331 : n ≤ 42836031331 then
    if h_41589911371 : n ≤ 41589911371 then
      if h_41027344093 : n ≤ 41027344093 then
        if h_40748984833 : n ≤ 40748984833 then
          if h_40564485697 : n ≤ 40564485697 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00601 n (by omega) (by omega)
          else
            if h_40656628223 : n ≤ 40656628223 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00602 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00603 n (by omega) (by omega)
        else
          if h_40841555981 : n ≤ 40841555981 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00604 n (by omega) (by omega)
          else
            if h_40934342257 : n ≤ 40934342257 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00605 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00606 n (by omega) (by omega)
      else
        if h_41307648337 : n ≤ 41307648337 then
          if h_41120561969 : n ≤ 41120561969 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00607 n (by omega) (by omega)
          else
            if h_41213996573 : n ≤ 41213996573 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00608 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00609 n (by omega) (by omega)
        else
          if h_41401517719 : n ≤ 41401517719 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00610 n (by omega) (by omega)
          else
            if h_41495605219 : n ≤ 41495605219 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00611 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00612 n (by omega) (by omega)
    else
      if h_42160370477 : n ≤ 42160370477 then
        if h_41874147437 : n ≤ 41874147437 then
          if h_41684436853 : n ≤ 41684436853 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00613 n (by omega) (by omega)
          else
            if h_41779182017 : n ≤ 41779182017 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00614 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00615 n (by omega) (by omega)
        else
          if h_41969333669 : n ≤ 41969333669 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00616 n (by omega) (by omega)
          else
            if h_42064741127 : n ≤ 42064741127 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00617 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00618 n (by omega) (by omega)
      else
        if h_42448594759 : n ≤ 42448594759 then
          if h_42256222187 : n ≤ 42256222187 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00619 n (by omega) (by omega)
          else
            if h_42352296773 : n ≤ 42352296773 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00620 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00621 n (by omega) (by omega)
        else
          if h_42641863049 : n ≤ 42641863049 then
            if h_42545116643 : n ≤ 42545116643 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00622 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00623 n (by omega) (by omega)
          else
            if h_42738834443 : n ≤ 42738834443 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00624 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00625 n (by omega) (by omega)
  else
    if h_44020182641 : n ≤ 44020182641 then
      if h_43423979041 : n ≤ 43423979041 then
        if h_43128980539 : n ≤ 43128980539 then
          if h_42933454331 : n ≤ 42933454331 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00626 n (by omega) (by omega)
          else
            if h_43031103781 : n ≤ 43031103781 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00627 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00628 n (by omega) (by omega)
        else
          if h_43227084937 : n ≤ 43227084937 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00629 n (by omega) (by omega)
          else
            if h_43325417591 : n ≤ 43325417591 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00630 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00631 n (by omega) (by omega)
      else
        if h_43721041477 : n ≤ 43721041477 then
          if h_43522769777 : n ≤ 43522769777 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00632 n (by omega) (by omega)
          else
            if h_43621790437 : n ≤ 43621790437 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00633 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00634 n (by omega) (by omega)
        else
          if h_43820523497 : n ≤ 43820523497 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00635 n (by omega) (by omega)
          else
            if h_43920237043 : n ≤ 43920237043 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00636 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00637 n (by omega) (by omega)
    else
      if h_44624760161 : n ≤ 44624760161 then
        if h_44321417113 : n ≤ 44321417113 then
          if h_44120360789 : n ≤ 44120360789 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00638 n (by omega) (by omega)
          else
            if h_44220772087 : n ≤ 44220772087 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00639 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00640 n (by omega) (by omega)
        else
          if h_44422296469 : n ≤ 44422296469 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00641 n (by omega) (by omega)
          else
            if h_44523410629 : n ≤ 44523410629 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00642 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00643 n (by omega) (by omega)
      else
        if h_44930226811 : n ≤ 44930226811 then
          if h_44726345693 : n ≤ 44726345693 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00644 n (by omega) (by omega)
          else
            if h_44828167729 : n ≤ 44828167729 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00645 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00646 n (by omega) (by omega)
        else
          if h_45135058433 : n ≤ 45135058433 then
            if h_45032523511 : n ≤ 45032523511 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00647 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00648 n (by omega) (by omega)
          else
            if h_45237832121 : n ≤ 45237832121 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00649 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00650 n (by omega) (by omega)
