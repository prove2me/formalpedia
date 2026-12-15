-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp010
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:46.938022+00:00
-- url     : https://prove2.me/submissions/98eaa9bc-09ff-4e00-8593-67663bfa30ba

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_57.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00451
import Theorems.hex_2e.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00452
import Theorems.hex_16.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00453
import Theorems.hex_ac.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00454
import Theorems.hex_e1.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00455
import Theorems.hex_e0.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00456
import Theorems.hex_46.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00457
import Theorems.hex_28.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00458
import Theorems.hex_16.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00459
import Theorems.hex_1b.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00460
import Theorems.hex_10.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00461
import Theorems.hex_d6.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00462
import Theorems.hex_17.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00463
import Theorems.hex_59.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00464
import Theorems.hex_1c.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00465
import Theorems.hex_d8.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00466
import Theorems.hex_fe.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00467
import Theorems.hex_e0.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00468
import Theorems.hex_bb.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00469
import Theorems.hex_79.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00470
import Theorems.hex_a2.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00471
import Theorems.hex_0d.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00472
import Theorems.hex_c1.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00473
import Theorems.hex_68.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00474
import Theorems.hex_e3.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00475
import Theorems.hex_fb.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00476
import Theorems.hex_b7.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00477
import Theorems.hex_c8.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00478
import Theorems.hex_f4.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00479
import Theorems.hex_61.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00480
import Theorems.hex_66.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00481
import Theorems.hex_36.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00482
import Theorems.hex_88.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00483
import Theorems.hex_52.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00484
import Theorems.hex_73.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00485
import Theorems.hex_62.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00486
import Theorems.hex_6c.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00487
import Theorems.hex_fd.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00488
import Theorems.hex_73.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00489
import Theorems.hex_ae.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00490
import Theorems.hex_b3.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00491
import Theorems.hex_e9.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00492
import Theorems.hex_f3.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00493
import Theorems.hex_3c.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00494
import Theorems.hex_44.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00495
import Theorems.hex_94.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00496
import Theorems.hex_14.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00497
import Theorems.hex_8e.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00498
import Theorems.hex_29.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00499
import Theorems.hex_2b.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00500

theorem solution (n : Nat)
    (hn : 28838600017 < n) (hupper : n <= 32276278889) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_30506998217 : n ≤ 30506998217 then
    if h_29627212541 : n ≤ 29627212541 then
      if h_29230130057 : n ≤ 29230130057 then
        if h_29033676037 : n ≤ 29033676037 then
          if h_28903472909 : n ≤ 28903472909 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00451 n (by omega) (by omega)
          else
            if h_28968498109 : n ≤ 28968498109 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00452 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00453 n (by omega) (by omega)
        else
          if h_29099007107 : n ≤ 29099007107 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00454 n (by omega) (by omega)
          else
            if h_29164491677 : n ≤ 29164491677 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00455 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00456 n (by omega) (by omega)
      else
        if h_29427972199 : n ≤ 29427972199 then
          if h_29295922709 : n ≤ 29295922709 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00457 n (by omega) (by omega)
          else
            if h_29361869951 : n ≤ 29361869951 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00458 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00459 n (by omega) (by omega)
        else
          if h_29494229771 : n ≤ 29494229771 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00460 n (by omega) (by omega)
          else
            if h_29560643111 : n ≤ 29560643111 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00461 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00462 n (by omega) (by omega)
    else
      if h_30029929459 : n ≤ 30029929459 then
        if h_29827861507 : n ≤ 29827861507 then
          if h_29693938537 : n ≤ 29693938537 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00463 n (by omega) (by omega)
          else
            if h_29760821393 : n ≤ 29760821393 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00464 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00465 n (by omega) (by omega)
        else
          if h_29895059323 : n ≤ 29895059323 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00466 n (by omega) (by omega)
          else
            if h_29962415159 : n ≤ 29962415159 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00467 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00468 n (by omega) (by omega)
      else
        if h_30233426747 : n ≤ 30233426747 then
          if h_30097602571 : n ≤ 30097602571 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00469 n (by omega) (by omega)
          else
            if h_30165434837 : n ≤ 30165434837 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00470 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00471 n (by omega) (by omega)
        else
          if h_30369890939 : n ≤ 30369890939 then
            if h_30301578653 : n ≤ 30301578653 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00472 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00473 n (by omega) (by omega)
          else
            if h_30438364001 : n ≤ 30438364001 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00474 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00475 n (by omega) (by omega)
  else
    if h_31343324423 : n ≤ 31343324423 then
      if h_30922210169 : n ≤ 30922210169 then
        if h_30713871821 : n ≤ 30713871821 then
          if h_30575794003 : n ≤ 30575794003 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00476 n (by omega) (by omega)
          else
            if h_30644751751 : n ≤ 30644751751 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00477 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00478 n (by omega) (by omega)
        else
          if h_30783154673 : n ≤ 30783154673 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00479 n (by omega) (by omega)
          else
            if h_30852600677 : n ≤ 30852600677 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00480 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00481 n (by omega) (by omega)
      else
        if h_31132024081 : n ≤ 31132024081 then
          if h_30991983667 : n ≤ 30991983667 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00482 n (by omega) (by omega)
          else
            if h_31061921497 : n ≤ 31061921497 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00483 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00484 n (by omega) (by omega)
        else
          if h_31202291837 : n ≤ 31202291837 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00485 n (by omega) (by omega)
          else
            if h_31272725149 : n ≤ 31272725149 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00486 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00487 n (by omega) (by omega)
    else
      if h_31770424379 : n ≤ 31770424379 then
        if h_31556122069 : n ≤ 31556122069 then
          if h_31414090027 : n ≤ 31414090027 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00488 n (by omega) (by omega)
          else
            if h_31485022477 : n ≤ 31485022477 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00489 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00490 n (by omega) (by omega)
        else
          if h_31627389307 : n ≤ 31627389307 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00491 n (by omega) (by omega)
          else
            if h_31698824347 : n ≤ 31698824347 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00492 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00493 n (by omega) (by omega)
      else
        if h_31986218731 : n ≤ 31986218731 then
          if h_31842189877 : n ≤ 31842189877 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00494 n (by omega) (by omega)
          else
            if h_31914121181 : n ≤ 31914121181 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00495 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00496 n (by omega) (by omega)
        else
          if h_32130914029 : n ≤ 32130914029 then
            if h_32058482893 : n ≤ 32058482893 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00497 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00498 n (by omega) (by omega)
          else
            if h_32203512577 : n ≤ 32203512577 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00499 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00500 n (by omega) (by omega)
