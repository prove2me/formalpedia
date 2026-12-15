-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp134
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:20.712827+00:00
-- url     : https://prove2.me/submissions/d507f248-4812-41ee-a7a8-8be21a83a692

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_9d.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06651
import Theorems.hex_b3.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06652
import Theorems.hex_64.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06653
import Theorems.hex_df.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06654
import Theorems.hex_c7.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06655
import Theorems.hex_a6.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06656
import Theorems.hex_5a.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06657
import Theorems.hex_ea.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06658
import Theorems.hex_a1.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06659
import Theorems.hex_30.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06660
import Theorems.hex_90.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06661
import Theorems.hex_ea.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06662
import Theorems.hex_3f.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06663
import Theorems.hex_ca.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06664
import Theorems.hex_72.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06665
import Theorems.hex_b1.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06666
import Theorems.hex_ec.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06667
import Theorems.hex_93.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06668
import Theorems.hex_97.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06669
import Theorems.hex_d5.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06670
import Theorems.hex_f6.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06671
import Theorems.hex_9b.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06672
import Theorems.hex_25.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06673
import Theorems.hex_c2.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06674
import Theorems.hex_b4.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06675
import Theorems.hex_50.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06676
import Theorems.hex_f7.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06677
import Theorems.hex_4c.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06678
import Theorems.hex_cb.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06679
import Theorems.hex_cb.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06680
import Theorems.hex_98.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06681
import Theorems.hex_c9.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06682
import Theorems.hex_88.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06683
import Theorems.hex_39.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06684
import Theorems.hex_94.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06685
import Theorems.hex_1f.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06686
import Theorems.hex_e3.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06687
import Theorems.hex_ef.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06688
import Theorems.hex_37.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06689
import Theorems.hex_db.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06690
import Theorems.hex_04.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06691
import Theorems.hex_91.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06692
import Theorems.hex_72.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06693
import Theorems.hex_df.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06694
import Theorems.hex_c1.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06695
import Theorems.hex_38.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06696
import Theorems.hex_0a.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06697
import Theorems.hex_e7.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06698
import Theorems.hex_ba.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06699
import Theorems.hex_8b.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06700

theorem solution (n : Nat)
    (hn : 330290864187526579 < n) (hupper : n <= 380443069540112779) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_354481160936760631 : n ≤ 354481160936760631 then
    if h_341689010116495267 : n ≤ 341689010116495267 then
      if h_335941587521895731 : n ≤ 335941587521895731 then
        if h_333104244493161469 : n ≤ 333104244493161469 then
          if h_331226002529764409 : n ≤ 331226002529764409 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06651 n (by omega) (by omega)
          else
            if h_332163787160264119 : n ≤ 332163787160264119 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06652 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06653 n (by omega) (by omega)
        else
          if h_334047363103219903 : n ≤ 334047363103219903 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06654 n (by omega) (by omega)
          else
            if h_334993147202083217 : n ≤ 334993147202083217 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06655 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06656 n (by omega) (by omega)
      else
        if h_338803122630926087 : n ≤ 338803122630926087 then
          if h_336892740676131971 : n ≤ 336892740676131971 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06657 n (by omega) (by omega)
          else
            if h_337846582253798161 : n ≤ 337846582253798161 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06658 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06659 n (by omega) (by omega)
        else
          if h_339762374515825159 : n ≤ 339762374515825159 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06660 n (by omega) (by omega)
          else
            if h_340724333112657587 : n ≤ 340724333112657587 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06661 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06662 n (by omega) (by omega)
    else
      if h_347534660303554727 : n ≤ 347534660303554727 then
        if h_344599413368805671 : n ≤ 344599413368805671 then
          if h_342656351461826483 : n ≤ 342656351461826483 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06663 n (by omega) (by omega)
          else
            if h_343626502254193049 : n ≤ 343626502254193049 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06664 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06665 n (by omega) (by omega)
        else
          if h_345575063541587137 : n ≤ 345575063541587137 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06666 n (by omega) (by omega)
          else
            if h_346553462397606859 : n ≤ 346553462397606859 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06667 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06668 n (by omega) (by omega)
      else
        if h_350494939267038481 : n ≤ 350494939267038481 then
          if h_348518637308304091 : n ≤ 348518637308304091 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06669 n (by omega) (by omega)
          else
            if h_349505393412913909 : n ≤ 349505393412913909 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06670 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06671 n (by omega) (by omega)
        else
          if h_352482384617126243 : n ≤ 352482384617126243 then
            if h_351487242772197211 : n ≤ 351487242772197211 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06672 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06673 n (by omega) (by omega)
          else
            if h_353480355341597123 : n ≤ 353480355341597123 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06674 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06675 n (by omega) (by omega)
  else
    if h_366714043719068429 : n ≤ 366714043719068429 then
      if h_360545718861934387 : n ≤ 360545718861934387 then
        if h_357500567590544177 : n ≤ 357500567590544177 then
          if h_355484788440936689 : n ≤ 355484788440936689 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06676 n (by omega) (by omega)
          else
            if h_356491241378960411 : n ≤ 356491241378960411 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06677 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06678 n (by omega) (by omega)
        else
          if h_358512749300149693 : n ≤ 358512749300149693 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06679 n (by omega) (by omega)
          else
            if h_359527785286787203 : n ≤ 359527785286787203 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06680 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06681 n (by omega) (by omega)
      else
        if h_363616828403474293 : n ≤ 363616828403474293 then
          if h_361566533374365797 : n ≤ 361566533374365797 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06682 n (by omega) (by omega)
          else
            if h_362590238538837553 : n ≤ 362590238538837553 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06683 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06684 n (by omega) (by omega)
        else
          if h_364646298239846057 : n ≤ 364646298239846057 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06685 n (by omega) (by omega)
          else
            if h_365678715782913107 : n ≤ 365678715782913107 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06686 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06687 n (by omega) (by omega)
    else
      if h_372987809570218949 : n ≤ 372987809570218949 then
        if h_369837668266121383 : n ≤ 369837668266121383 then
          if h_367752318476620751 : n ≤ 367752318476620751 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06688 n (by omega) (by omega)
          else
            if h_368793524660235397 : n ≤ 368793524660235397 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06689 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06690 n (by omega) (by omega)
        else
          if h_370884770252613413 : n ≤ 370884770252613413 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06691 n (by omega) (by omega)
          else
            if h_371934781888962233 : n ≤ 371934781888962233 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06692 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06693 n (by omega) (by omega)
      else
        if h_376164871600714333 : n ≤ 376164871600714333 then
          if h_374043836413522619 : n ≤ 374043836413522619 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06694 n (by omega) (by omega)
          else
            if h_375102857831310899 : n ≤ 375102857831310899 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06695 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06696 n (by omega) (by omega)
        else
          if h_378297919971067703 : n ≤ 378297919971067703 then
            if h_377229902457888853 : n ≤ 377229902457888853 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06697 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06698 n (by omega) (by omega)
          else
            if h_379368983378744077 : n ≤ 379368983378744077 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06699 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06700 n (by omega) (by omega)
