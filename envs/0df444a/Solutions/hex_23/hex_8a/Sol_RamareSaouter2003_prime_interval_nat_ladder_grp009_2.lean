-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp009
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:08:11.120206+00:00
-- url     : https://prove2.me/submissions/4be5c869-e632-4261-9a79-45b4f8f8b71e

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_82.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00401
import Theorems.hex_63.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00402
import Theorems.hex_c7.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00403
import Theorems.hex_36.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00404
import Theorems.hex_f6.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00405
import Theorems.hex_6e.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00406
import Theorems.hex_0a.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00407
import Theorems.hex_61.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00408
import Theorems.hex_51.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00409
import Theorems.hex_ba.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00410
import Theorems.hex_14.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00411
import Theorems.hex_8d.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00412
import Theorems.hex_67.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00413
import Theorems.hex_4d.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00414
import Theorems.hex_94.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00415
import Theorems.hex_99.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00416
import Theorems.hex_9a.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00417
import Theorems.hex_95.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00418
import Theorems.hex_40.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00419
import Theorems.hex_48.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00420
import Theorems.hex_51.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00421
import Theorems.hex_e4.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00422
import Theorems.hex_24.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00423
import Theorems.hex_4a.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00424
import Theorems.hex_83.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00425
import Theorems.hex_e0.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00426
import Theorems.hex_e9.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00427
import Theorems.hex_5f.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00428
import Theorems.hex_07.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00429
import Theorems.hex_ba.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00430
import Theorems.hex_5d.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00431
import Theorems.hex_b8.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00432
import Theorems.hex_5c.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00433
import Theorems.hex_04.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00434
import Theorems.hex_05.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00435
import Theorems.hex_91.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00436
import Theorems.hex_51.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00437
import Theorems.hex_7f.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00438
import Theorems.hex_4a.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00439
import Theorems.hex_b4.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00440
import Theorems.hex_88.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00441
import Theorems.hex_8c.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00442
import Theorems.hex_2d.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00443
import Theorems.hex_9d.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00444
import Theorems.hex_92.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00445
import Theorems.hex_ca.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00446
import Theorems.hex_69.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00447
import Theorems.hex_e4.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00448
import Theorems.hex_d0.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00449
import Theorems.hex_04.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00450

theorem solution (n : Nat)
    (hn : 25781257687 < n) (hupper : n <= 28838600017) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_27265225847 : n ≤ 27265225847 then
    if h_26482745717 : n ≤ 26482745717 then
      if h_26129543749 : n ≤ 26129543749 then
        if h_25954790731 : n ≤ 25954790731 then
          if h_25838966957 : n ≤ 25838966957 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00401 n (by omega) (by omega)
          else
            if h_25896811253 : n ≤ 25896811253 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00402 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00403 n (by omega) (by omega)
        else
          if h_26012905753 : n ≤ 26012905753 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00404 n (by omega) (by omega)
          else
            if h_26071156637 : n ≤ 26071156637 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00405 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00406 n (by omega) (by omega)
      else
        if h_26305525723 : n ≤ 26305525723 then
          if h_26188067453 : n ≤ 26188067453 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00407 n (by omega) (by omega)
          else
            if h_26246728033 : n ≤ 26246728033 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00408 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00409 n (by omega) (by omega)
        else
          if h_26364461059 : n ≤ 26364461059 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00410 n (by omega) (by omega)
          else
            if h_26423534287 : n ≤ 26423534287 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00411 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00412 n (by omega) (by omega)
    else
      if h_26840935621 : n ≤ 26840935621 then
        if h_26661212551 : n ≤ 26661212551 then
          if h_26542095689 : n ≤ 26542095689 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00413 n (by omega) (by omega)
          else
            if h_26601584557 : n ≤ 26601584557 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00414 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00415 n (by omega) (by omega)
        else
          if h_26720980217 : n ≤ 26720980217 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00416 n (by omega) (by omega)
          else
            if h_26780887799 : n ≤ 26780887799 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00417 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00418 n (by omega) (by omega)
      else
        if h_27021923821 : n ≤ 27021923821 then
          if h_26901124039 : n ≤ 26901124039 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00419 n (by omega) (by omega)
          else
            if h_26961453223 : n ≤ 26961453223 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00420 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00421 n (by omega) (by omega)
        else
          if h_27143290249 : n ≤ 27143290249 then
            if h_27082536049 : n ≤ 27082536049 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00422 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00423 n (by omega) (by omega)
          else
            if h_27204186707 : n ≤ 27204186707 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00424 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00425 n (by omega) (by omega)
  else
    if h_28008950069 : n ≤ 28008950069 then
      if h_27634475929 : n ≤ 27634475929 then
        if h_27449202601 : n ≤ 27449202601 then
          if h_27326408017 : n ≤ 27326408017 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00426 n (by omega) (by omega)
          else
            if h_27387733423 : n ≤ 27387733423 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00427 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00428 n (by omega) (by omega)
        else
          if h_27510815833 : n ≤ 27510815833 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00429 n (by omega) (by omega)
          else
            if h_27572573503 : n ≤ 27572573503 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00430 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00431 n (by omega) (by omega)
      else
        if h_27821055239 : n ≤ 27821055239 then
          if h_27696523441 : n ≤ 27696523441 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00432 n (by omega) (by omega)
          else
            if h_27758716411 : n ≤ 27758716411 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00433 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00434 n (by omega) (by omega)
        else
          if h_27883540183 : n ≤ 27883540183 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00435 n (by omega) (by omega)
          else
            if h_27946171699 : n ≤ 27946171699 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00436 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00437 n (by omega) (by omega)
    else
      if h_28388725091 : n ≤ 28388725091 then
        if h_28198170139 : n ≤ 28198170139 then
          if h_28071875731 : n ≤ 28071875731 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00438 n (by omega) (by omega)
          else
            if h_28134948943 : n ≤ 28134948943 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00439 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00440 n (by omega) (by omega)
        else
          if h_28261539637 : n ≤ 28261539637 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00441 n (by omega) (by omega)
          else
            if h_28325057801 : n ≤ 28325057801 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00442 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00443 n (by omega) (by omega)
      else
        if h_28580624767 : n ≤ 28580624767 then
          if h_28452541727 : n ≤ 28452541727 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00444 n (by omega) (by omega)
          else
            if h_28516508221 : n ≤ 28516508221 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00445 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00446 n (by omega) (by omega)
        else
          if h_28709309903 : n ≤ 28709309903 then
            if h_28644891889 : n ≤ 28644891889 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00447 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00448 n (by omega) (by omega)
          else
            if h_28773879163 : n ≤ 28773879163 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00449 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00450 n (by omega) (by omega)
