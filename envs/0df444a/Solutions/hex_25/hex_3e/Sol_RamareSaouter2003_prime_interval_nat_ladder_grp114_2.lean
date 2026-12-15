-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp114
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:35.196952+00:00
-- url     : https://prove2.me/submissions/56d23055-60ed-416c-b774-70f0bb303af7

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_3a.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05651
import Theorems.hex_b3.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05652
import Theorems.hex_c9.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05653
import Theorems.hex_10.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05654
import Theorems.hex_90.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05655
import Theorems.hex_8d.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05656
import Theorems.hex_e1.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05657
import Theorems.hex_64.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05658
import Theorems.hex_fc.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05659
import Theorems.hex_5a.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05660
import Theorems.hex_ad.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05661
import Theorems.hex_31.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05662
import Theorems.hex_35.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05663
import Theorems.hex_97.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05664
import Theorems.hex_79.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05665
import Theorems.hex_0f.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05666
import Theorems.hex_07.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05667
import Theorems.hex_df.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05668
import Theorems.hex_9d.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05669
import Theorems.hex_d3.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05670
import Theorems.hex_51.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05671
import Theorems.hex_53.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05672
import Theorems.hex_d1.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05673
import Theorems.hex_2a.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05674
import Theorems.hex_9d.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05675
import Theorems.hex_f5.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05676
import Theorems.hex_ad.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05677
import Theorems.hex_e3.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05678
import Theorems.hex_af.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05679
import Theorems.hex_0d.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05680
import Theorems.hex_b2.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05681
import Theorems.hex_78.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05682
import Theorems.hex_34.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05683
import Theorems.hex_9a.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05684
import Theorems.hex_67.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05685
import Theorems.hex_27.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05686
import Theorems.hex_a5.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05687
import Theorems.hex_9c.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05688
import Theorems.hex_99.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05689
import Theorems.hex_61.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05690
import Theorems.hex_b3.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05691
import Theorems.hex_1c.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05692
import Theorems.hex_d1.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05693
import Theorems.hex_c9.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05694
import Theorems.hex_53.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05695
import Theorems.hex_86.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05696
import Theorems.hex_ce.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05697
import Theorems.hex_63.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05698
import Theorems.hex_8f.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05699
import Theorems.hex_dd.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05700

theorem solution (n : Nat)
    (hn : 19546801688263991 < n) (hupper : n <= 22514638705499333) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_20978319526421281 : n ≤ 20978319526421281 then
    if h_20221300935097027 : n ≤ 20221300935097027 then
      if h_19881188618355593 : n ≤ 19881188618355593 then
        if h_19713282072196927 : n ≤ 19713282072196927 then
          if h_19602136438093087 : n ≤ 19602136438093087 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05651 n (by omega) (by omega)
          else
            if h_19657635784990811 : n ≤ 19657635784990811 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05652 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05653 n (by omega) (by omega)
        else
          if h_19769096170899961 : n ≤ 19769096170899961 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05654 n (by omega) (by omega)
          else
            if h_19825058710698379 : n ≤ 19825058710698379 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05655 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05656 n (by omega) (by omega)
      else
        if h_20050515759717791 : n ≤ 20050515759717791 then
          if h_19937474972223761 : n ≤ 19937474972223761 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05657 n (by omega) (by omega)
          else
            if h_19993913283652267 : n ≤ 19993913283652267 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05658 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05659 n (by omega) (by omega)
        else
          if h_20107283033558801 : n ≤ 20107283033558801 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05660 n (by omega) (by omega)
          else
            if h_20164212075525251 : n ≤ 20164212075525251 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05661 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05662 n (by omega) (by omega)
    else
      if h_20567239402278281 : n ≤ 20567239402278281 then
        if h_20393531258303459 : n ≤ 20393531258303459 then
          if h_20278550811043589 : n ≤ 20278550811043589 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05663 n (by omega) (by omega)
          else
            if h_20335955767711369 : n ≤ 20335955767711369 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05664 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05665 n (by omega) (by omega)
        else
          if h_20451268788167311 : n ≤ 20451268788167311 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05666 n (by omega) (by omega)
          else
            if h_20509172441596103 : n ≤ 20509172441596103 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05667 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05668 n (by omega) (by omega)
      else
        if h_20742421601100253 : n ≤ 20742421601100253 then
          if h_20625470018560679 : n ≤ 20625470018560679 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05669 n (by omega) (by omega)
          else
            if h_20683862627694373 : n ≤ 20683862627694373 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05670 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05671 n (by omega) (by omega)
        else
          if h_20860040916136963 : n ≤ 20860040916136963 then
            if h_20801147287365157 : n ≤ 20801147287365157 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05672 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05673 n (by omega) (by omega)
          else
            if h_20919094453188229 : n ≤ 20919094453188229 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05674 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05675 n (by omega) (by omega)
  else
    if h_21702195394721087 : n ≤ 21702195394721087 then
      if h_21337178250681971 : n ≤ 21337178250681971 then
        if h_21156973832831261 : n ≤ 21156973832831261 then
          if h_21037712151193063 : n ≤ 21037712151193063 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05676 n (by omega) (by omega)
          else
            if h_21097260472256923 : n ≤ 21097260472256923 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05677 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05678 n (by omega) (by omega)
        else
          if h_21216869463116801 : n ≤ 21216869463116801 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05679 n (by omega) (by omega)
          else
            if h_21276937296842609 : n ≤ 21276937296842609 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05680 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05681 n (by omega) (by omega)
      else
        if h_21518911406756749 : n ≤ 21518911406756749 then
          if h_21397580132948339 : n ≤ 21397580132948339 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05682 n (by omega) (by omega)
          else
            if h_21458159969522671 : n ≤ 21458159969522671 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05683 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05684 n (by omega) (by omega)
        else
          if h_21579832447084739 : n ≤ 21579832447084739 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05685 n (by omega) (by omega)
          else
            if h_21640927867826431 : n ≤ 21640927867826431 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05686 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05687 n (by omega) (by omega)
    else
      if h_22073462662446179 : n ≤ 22073462662446179 then
        if h_21887038339588291 : n ≤ 21887038339588291 then
          if h_21763636264026511 : n ≤ 21763636264026511 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05688 n (by omega) (by omega)
          else
            if h_21825254991964903 : n ≤ 21825254991964903 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05689 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05690 n (by omega) (by omega)
        else
          if h_21949002357372901 : n ≤ 21949002357372901 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05691 n (by omega) (by omega)
          else
            if h_22011142370912459 : n ≤ 22011142370912459 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05692 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05693 n (by omega) (by omega)
      else
        if h_22261462045155413 : n ≤ 22261462045155413 then
          if h_22135958513506697 : n ≤ 22135958513506697 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05694 n (by omega) (by omega)
          else
            if h_22198630029694609 : n ≤ 22198630029694609 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05695 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05696 n (by omega) (by omega)
        else
          if h_22387691414583973 : n ≤ 22387691414583973 then
            if h_22324490740884347 : n ≤ 22324490740884347 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05697 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05698 n (by omega) (by omega)
          else
            if h_22451076159471919 : n ≤ 22451076159471919 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05699 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05700 n (by omega) (by omega)
