-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp169
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:00.184272+00:00
-- url     : https://prove2.me/submissions/c9776aa1-95af-4d1c-9c0d-9f5a82dc0b9e

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_76.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08375
import Theorems.hex_f3.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08376
import Theorems.hex_ba.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08377
import Theorems.hex_c6.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08378
import Theorems.hex_ca.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08379
import Theorems.hex_cd.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08380
import Theorems.hex_d4.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08381
import Theorems.hex_d0.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08382
import Theorems.hex_42.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08383
import Theorems.hex_21.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08384
import Theorems.hex_4a.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08385
import Theorems.hex_c9.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08386
import Theorems.hex_05.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08387
import Theorems.hex_cd.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08388
import Theorems.hex_ac.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08389
import Theorems.hex_ca.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08390
import Theorems.hex_d7.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08391
import Theorems.hex_4d.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08392
import Theorems.hex_cf.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08393
import Theorems.hex_7c.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08394
import Theorems.hex_aa.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08395
import Theorems.hex_fa.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08396
import Theorems.hex_b7.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08397
import Theorems.hex_0a.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08398
import Theorems.hex_35.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08399
import Theorems.hex_ba.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08400
import Theorems.hex_cb.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08401
import Theorems.hex_31.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08402
import Theorems.hex_80.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08403
import Theorems.hex_49.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08404
import Theorems.hex_9a.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08405
import Theorems.hex_37.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08406
import Theorems.hex_58.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08407
import Theorems.hex_97.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08408
import Theorems.hex_6c.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08409
import Theorems.hex_4c.hex_b2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08410
import Theorems.hex_98.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08411
import Theorems.hex_33.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08412
import Theorems.hex_4a.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08413
import Theorems.hex_15.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08414
import Theorems.hex_2e.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08415
import Theorems.hex_73.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08416
import Theorems.hex_ad.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08417
import Theorems.hex_02.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08418
import Theorems.hex_77.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08419
import Theorems.hex_c3.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08420
import Theorems.hex_d7.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08421
import Theorems.hex_5e.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08422
import Theorems.hex_0e.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08423

theorem solution (n : Nat)
    (hn : 38490349635789503129 < n) (hupper : n <= 43382410637006540717) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_40813379352805391599 : n ≤ 40813379352805391599 then
    if h_39634848589113027163 : n ≤ 39634848589113027163 then
      if h_39058407332951149421 : n ≤ 39058407332951149421 then
        if h_38773337860615662851 : n ≤ 38773337860615662851 then
          if h_38584448825986635511 : n ≤ 38584448825986635511 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08375 n (by omega) (by omega)
          else
            if h_38678778032692599017 : n ≤ 38678778032692599017 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08376 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08377 n (by omega) (by omega)
        else
          if h_38868129107686286999 : n ≤ 38868129107686286999 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08378 n (by omega) (by omega)
          else
            if h_38963152048754478653 : n ≤ 38963152048754478653 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08379 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08380 n (by omega) (by omega)
      else
        if h_39345572572448113399 : n ≤ 39345572572448113399 then
          if h_39153895486214248403 : n ≤ 39153895486214248403 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08381 n (by omega) (by omega)
          else
            if h_39249617086261524799 : n ≤ 39249617086261524799 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08382 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08383 n (by omega) (by omega)
        else
          if h_39441762536840198861 : n ≤ 39441762536840198861 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08384 n (by omega) (by omega)
          else
            if h_39538187874182117909 : n ≤ 39538187874182117909 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08385 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08386 n (by omega) (by omega)
    else
      if h_40219797594261651997 : n ≤ 40219797594261651997 then
        if h_39926251699537070249 : n ≤ 39926251699537070249 then
          if h_39731745981059572579 : n ≤ 39731745981059572579 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08387 n (by omega) (by omega)
          else
            if h_39828880180577217061 : n ≤ 39828880180577217061 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08388 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08389 n (by omega) (by omega)
        else
          if h_40023861527571851603 : n ≤ 40023861527571851603 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08390 n (by omega) (by omega)
          else
            if h_40121709975478928231 : n ≤ 40121709975478928231 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08391 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08392 n (by omega) (by omega)
      else
        if h_40515501749235661513 : n ≤ 40515501749235661513 then
          if h_40318125064579816891 : n ≤ 40318125064579816891 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08393 n (by omega) (by omega)
          else
            if h_40416692901200432233 : n ≤ 40416692901200432233 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08394 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08395 n (by omega) (by omega)
        else
          if h_40614552152106630083 : n ≤ 40614552152106630083 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08396 n (by omega) (by omega)
          else
            if h_40713844474755259411 : n ≤ 40713844474755259411 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08397 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08398 n (by omega) (by omega)
  else
    if h_42026951936111986213 : n ≤ 42026951936111986213 then
      if h_41415721192388677861 : n ≤ 41415721192388677861 then
        if h_41113447070943391153 : n ≤ 41113447070943391153 then
          if h_40913157843966949967 : n ≤ 40913157843966949967 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08399 n (by omega) (by omega)
          else
            if h_41013180139932488819 : n ≤ 41013180139932488819 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08400 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08401 n (by omega) (by omega)
        else
          if h_41213958982678746581 : n ≤ 41213958982678746581 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08402 n (by omega) (by omega)
          else
            if h_41314716928206819541 : n ≤ 41314716928206819541 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08403 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08404 n (by omega) (by omega)
      else
        if h_41720217376422200003 : n ≤ 41720217376422200003 then
          if h_41516972134426331593 : n ≤ 41516972134426331593 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08405 n (by omega) (by omega)
          else
            if h_41618470673181004193 : n ≤ 41618470673181004193 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08406 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08407 n (by omega) (by omega)
        else
          if h_41822212583049068537 : n ≤ 41822212583049068537 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08408 n (by omega) (by omega)
          else
            if h_41924457409262324711 : n ≤ 41924457409262324711 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08409 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08410 n (by omega) (by omega)
    else
      if h_42647204542021074461 : n ≤ 42647204542021074461 then
        if h_42335942343051234641 : n ≤ 42335942343051234641 then
          if h_42129697217464066453 : n ≤ 42129697217464066453 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08411 n (by omega) (by omega)
          else
            if h_42232693844896651387 : n ≤ 42232693844896651387 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08412 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08413 n (by omega) (by omega)
        else
          if h_42439443238342581203 : n ≤ 42439443238342581203 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08414 n (by omega) (by omega)
          else
            if h_42543196993902939583 : n ≤ 42543196993902939583 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08415 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08416 n (by omega) (by omega)
      else
        if h_42960755327438478311 : n ≤ 42960755327438478311 then
          if h_42751466442396204047 : n ≤ 42751466442396204047 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08417 n (by omega) (by omega)
          else
            if h_42855983118428713867 : n ≤ 42855983118428713867 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08418 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08419 n (by omega) (by omega)
        else
          if h_43171068451578091099 : n ≤ 43171068451578091099 then
            if h_43065783562786271251 : n ≤ 43065783562786271251 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08420 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08421 n (by omega) (by omega)
          else
            if h_43276610133792111049 : n ≤ 43276610133792111049 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08422 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08423 n (by omega) (by omega)
