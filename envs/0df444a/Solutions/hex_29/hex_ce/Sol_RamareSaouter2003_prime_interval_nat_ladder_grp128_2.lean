-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp128
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:33.549294+00:00
-- url     : https://prove2.me/submissions/7c3ff718-b395-4d11-827b-54e9b2187fe6

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_64.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06351
import Theorems.hex_c1.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06352
import Theorems.hex_c0.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06353
import Theorems.hex_d5.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06354
import Theorems.hex_05.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06355
import Theorems.hex_10.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06356
import Theorems.hex_49.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06357
import Theorems.hex_98.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06358
import Theorems.hex_3f.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06359
import Theorems.hex_54.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06360
import Theorems.hex_97.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06361
import Theorems.hex_de.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06362
import Theorems.hex_f7.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06363
import Theorems.hex_29.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06364
import Theorems.hex_62.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06365
import Theorems.hex_15.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06366
import Theorems.hex_92.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06367
import Theorems.hex_06.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06368
import Theorems.hex_7d.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06369
import Theorems.hex_ef.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06370
import Theorems.hex_71.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06371
import Theorems.hex_50.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06372
import Theorems.hex_bf.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06373
import Theorems.hex_08.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06374
import Theorems.hex_de.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06375
import Theorems.hex_95.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06376
import Theorems.hex_fb.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06377
import Theorems.hex_34.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06378
import Theorems.hex_5d.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06379
import Theorems.hex_31.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06380
import Theorems.hex_bc.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06381
import Theorems.hex_94.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06382
import Theorems.hex_f4.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06383
import Theorems.hex_df.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06384
import Theorems.hex_f1.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06385
import Theorems.hex_97.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06386
import Theorems.hex_96.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06387
import Theorems.hex_4b.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06388
import Theorems.hex_b9.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06389
import Theorems.hex_c3.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06390
import Theorems.hex_8a.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06391
import Theorems.hex_10.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06392
import Theorems.hex_06.hex_d4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06393
import Theorems.hex_4b.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06394
import Theorems.hex_3d.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06395
import Theorems.hex_69.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06396
import Theorems.hex_54.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06397
import Theorems.hex_56.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06398
import Theorems.hex_cf.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06399
import Theorems.hex_1b.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06400

theorem solution (n : Nat)
    (hn : 141430315807842023 < n) (hupper : n <= 162905024672217103) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_151788379602625849 : n ≤ 151788379602625849 then
    if h_146310856631792471 : n ≤ 146310856631792471 then
      if h_143849862504596173 : n ≤ 143849862504596173 then
        if h_142634938078616723 : n ≤ 142634938078616723 then
          if h_141830734330037141 : n ≤ 141830734330037141 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06351 n (by omega) (by omega)
          else
            if h_142232242365812461 : n ≤ 142232242365812461 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06352 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06353 n (by omega) (by omega)
        else
          if h_143038777147071803 : n ≤ 143038777147071803 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06354 n (by omega) (by omega)
          else
            if h_143443752168652927 : n ≤ 143443752168652927 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06355 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06356 n (by omega) (by omega)
      else
        if h_145075155772968101 : n ≤ 145075155772968101 then
          if h_144257139433102523 : n ≤ 144257139433102523 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06357 n (by omega) (by omega)
          else
            if h_144665572506364529 : n ≤ 144665572506364529 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06358 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06359 n (by omega) (by omega)
        else
          if h_145485897074766917 : n ≤ 145485897074766917 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06360 n (by omega) (by omega)
          else
            if h_145897779757051733 : n ≤ 145897779757051733 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06361 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06362 n (by omega) (by omega)
    else
      if h_148813935683244631 : n ≤ 148813935683244631 then
        if h_147557103414624529 : n ≤ 147557103414624529 then
          if h_146725106602182893 : n ≤ 146725106602182893 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06363 n (by omega) (by omega)
          else
            if h_147140515996386763 : n ≤ 147140515996386763 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06364 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06365 n (by omega) (by omega)
        else
          if h_147974848268570927 : n ≤ 147974848268570927 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06366 n (by omega) (by omega)
          else
            if h_148393797658310593 : n ≤ 148393797658310593 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06367 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06368 n (by omega) (by omega)
      else
        if h_150081473420122351 : n ≤ 150081473420122351 then
          if h_149235269492665883 : n ≤ 149235269492665883 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06369 n (by omega) (by omega)
          else
            if h_149657796193806067 : n ≤ 149657796193806067 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06370 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06371 n (by omega) (by omega)
        else
          if h_150932514934420039 : n ≤ 150932514934420039 then
            if h_150506394305470351 : n ≤ 150506394305470351 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06372 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06373 n (by omega) (by omega)
          else
            if h_151359838582197653 : n ≤ 151359838582197653 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06374 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06375 n (by omega) (by omega)
  else
    if h_157026354408775069 : n ≤ 157026354408775069 then
      if h_154385139611323337 : n ≤ 154385139611323337 then
        if h_153081278374490339 : n ≤ 153081278374490339 then
          if h_152218115513565589 : n ≤ 152218115513565589 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06376 n (by omega) (by omega)
          else
            if h_152649090270121363 : n ≤ 152649090270121363 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06377 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06378 n (by omega) (by omega)
        else
          if h_153514674538060027 : n ≤ 153514674538060027 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06379 n (by omega) (by omega)
          else
            if h_153949319764434167 : n ≤ 153949319764434167 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06380 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06381 n (by omega) (by omega)
      else
        if h_155700140528222891 : n ≤ 155700140528222891 then
          if h_154822231994872367 : n ≤ 154822231994872367 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06382 n (by omega) (by omega)
          else
            if h_155260572595695251 : n ≤ 155260572595695251 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06383 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06384 n (by omega) (by omega)
        else
          if h_156140973116877647 : n ≤ 156140973116877647 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06385 n (by omega) (by omega)
          else
            if h_156583035839711161 : n ≤ 156583035839711161 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06386 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06387 n (by omega) (by omega)
    else
      if h_159712741468885859 : n ≤ 159712741468885859 then
        if h_158363855306283191 : n ≤ 158363855306283191 then
          if h_157470938489606099 : n ≤ 157470938489606099 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06388 n (by omega) (by omega)
          else
            if h_157916771744336537 : n ≤ 157916771744336537 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06389 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06390 n (by omega) (by omega)
        else
          if h_158812229967882457 : n ≤ 158812229967882457 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06391 n (by omega) (by omega)
          else
            if h_159261873796074481 : n ≤ 159261873796074481 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06392 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06393 n (by omega) (by omega)
      else
        if h_161073124038194723 : n ≤ 161073124038194723 then
          if h_160164910056824609 : n ≤ 160164910056824609 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06394 n (by omega) (by omega)
          else
            if h_160618383081882223 : n ≤ 160618383081882223 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06395 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06396 n (by omega) (by omega)
        else
          if h_161986496888823577 : n ≤ 161986496888823577 then
            if h_161529159724096819 : n ≤ 161529159724096819 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06397 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06398 n (by omega) (by omega)
          else
            if h_162445129481593247 : n ≤ 162445129481593247 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06399 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06400 n (by omega) (by omega)
