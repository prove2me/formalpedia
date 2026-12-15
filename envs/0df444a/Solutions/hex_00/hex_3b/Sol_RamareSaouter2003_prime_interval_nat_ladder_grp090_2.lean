-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp090
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:54.945081+00:00
-- url     : https://prove2.me/submissions/b4d7e3eb-12fa-4c38-b370-3b17d48daacc

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_2f.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04451
import Theorems.hex_67.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04452
import Theorems.hex_e6.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04453
import Theorems.hex_d7.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04454
import Theorems.hex_49.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04455
import Theorems.hex_b1.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04456
import Theorems.hex_a4.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04457
import Theorems.hex_82.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04458
import Theorems.hex_f7.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04459
import Theorems.hex_28.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04460
import Theorems.hex_cc.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04461
import Theorems.hex_f0.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04462
import Theorems.hex_42.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04463
import Theorems.hex_aa.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04464
import Theorems.hex_70.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04465
import Theorems.hex_ad.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04466
import Theorems.hex_6c.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04467
import Theorems.hex_8b.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04468
import Theorems.hex_47.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04469
import Theorems.hex_03.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04470
import Theorems.hex_55.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04471
import Theorems.hex_fd.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04472
import Theorems.hex_f0.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04473
import Theorems.hex_ae.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04474
import Theorems.hex_9e.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04475
import Theorems.hex_7b.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04476
import Theorems.hex_74.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04477
import Theorems.hex_9b.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04478
import Theorems.hex_9d.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04479
import Theorems.hex_d9.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04480
import Theorems.hex_09.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04481
import Theorems.hex_38.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04482
import Theorems.hex_5d.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04483
import Theorems.hex_e4.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04484
import Theorems.hex_49.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04485
import Theorems.hex_9a.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04486
import Theorems.hex_3b.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04487
import Theorems.hex_8a.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04488
import Theorems.hex_8c.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04489
import Theorems.hex_80.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04490
import Theorems.hex_37.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04491
import Theorems.hex_85.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04492
import Theorems.hex_17.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04493
import Theorems.hex_da.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04494
import Theorems.hex_81.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04495
import Theorems.hex_df.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04496
import Theorems.hex_56.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04497
import Theorems.hex_2d.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04498
import Theorems.hex_74.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04499
import Theorems.hex_0e.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04500

theorem solution (n : Nat)
    (hn : 657550128634237 < n) (hupper : n <= 757347815694311) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_705689033366561 : n ≤ 705689033366561 then
    if h_680231144196589 : n ≤ 680231144196589 then
      if h_668796093236429 : n ≤ 668796093236429 then
        if h_663147852135959 : n ≤ 663147852135959 then
          if h_659410747083917 : n ≤ 659410747083917 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04451 n (by omega) (by omega)
          else
            if h_661276718691749 : n ≤ 661276718691749 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04452 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04453 n (by omega) (by omega)
        else
          if h_665025393611309 : n ≤ 665025393611309 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04454 n (by omega) (by omega)
          else
            if h_666907964778689 : n ≤ 666907964778689 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04455 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04456 n (by omega) (by omega)
      else
        if h_674488438408487 : n ≤ 674488438408487 then
          if h_670687820958679 : n ≤ 670687820958679 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04457 n (by omega) (by omega)
          else
            if h_672584661142799 : n ≤ 672584661142799 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04458 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04459 n (by omega) (by omega)
        else
          if h_676397142281239 : n ≤ 676397142281239 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04460 n (by omega) (by omega)
          else
            if h_678310991475517 : n ≤ 678310991475517 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04461 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04462 n (by omega) (by omega)
    else
      if h_691863758315633 : n ≤ 691863758315633 then
        if h_686022970584613 : n ≤ 686022970584613 then
          if h_682156831341329 : n ≤ 682156831341329 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04463 n (by omega) (by omega)
          else
            if h_684086284323671 : n ≤ 684086284323671 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04464 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04465 n (by omega) (by omega)
        else
          if h_687964858961377 : n ≤ 687964858961377 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04466 n (by omega) (by omega)
          else
            if h_689912433138697 : n ≤ 689912433138697 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04467 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04468 n (by omega) (by omega)
      else
        if h_697755509661011 : n ≤ 697755509661011 then
          if h_693822634969463 : n ≤ 693822634969463 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04469 n (by omega) (by omega)
          else
            if h_695786865731819 : n ≤ 695786865731819 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04470 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04471 n (by omega) (by omega)
        else
          if h_701711473449989 : n ≤ 701711473449989 then
            if h_699730637849939 : n ≤ 699730637849939 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04472 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04473 n (by omega) (by omega)
          else
            if h_703696963888949 : n ≤ 703696963888949 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04474 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04475 n (by omega) (by omega)
  else
    if h_730032959953789 : n ≤ 730032959953789 then
      if h_717757741525739 : n ≤ 717757741525739 then
        if h_711698298050477 : n ≤ 711698298050477 then
          if h_707685671291591 : n ≤ 707685671291591 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04476 n (by omega) (by omega)
          else
            if h_709689075577673 : n ≤ 709689075577673 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04477 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04478 n (by omega) (by omega)
        else
          if h_713712551592167 : n ≤ 713712551592167 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04479 n (by omega) (by omega)
          else
            if h_715731362558519 : n ≤ 715731362558519 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04480 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04481 n (by omega) (by omega)
      else
        if h_723869130630661 : n ≤ 723869130630661 then
          if h_719789774861447 : n ≤ 719789774861447 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04482 n (by omega) (by omega)
          else
            if h_721826076828119 : n ≤ 721826076828119 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04483 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04484 n (by omega) (by omega)
        else
          if h_725918412262513 : n ≤ 725918412262513 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04485 n (by omega) (by omega)
          else
            if h_727972476713687 : n ≤ 727972476713687 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04486 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04487 n (by omega) (by omega)
    else
      if h_742513182508081 : n ≤ 742513182508081 then
        if h_736244518279859 : n ≤ 736244518279859 then
          if h_732099599166647 : n ≤ 732099599166647 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04488 n (by omega) (by omega)
          else
            if h_734168020977983 : n ≤ 734168020977983 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04489 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04490 n (by omega) (by omega)
        else
          if h_738328240340419 : n ≤ 738328240340419 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04491 n (by omega) (by omega)
          else
            if h_740418226526029 : n ≤ 740418226526029 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04492 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04493 n (by omega) (by omega)
      else
        if h_748835565324883 : n ≤ 748835565324883 then
          if h_744614972106727 : n ≤ 744614972106727 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04494 n (by omega) (by omega)
          else
            if h_746722904683451 : n ≤ 746722904683451 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04495 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04496 n (by omega) (by omega)
        else
          if h_753078898831561 : n ≤ 753078898831561 then
            if h_750954884661019 : n ≤ 750954884661019 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04497 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04498 n (by omega) (by omega)
          else
            if h_755210420666341 : n ≤ 755210420666341 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04499 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04500 n (by omega) (by omega)
