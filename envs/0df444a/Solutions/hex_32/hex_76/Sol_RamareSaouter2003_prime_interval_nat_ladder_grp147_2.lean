-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp147
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:19.342396+00:00
-- url     : https://prove2.me/submissions/2fcdda19-3db3-4bd6-9449-fedb2272a4ff

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_ac.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07297
import Theorems.hex_23.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07298
import Theorems.hex_91.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07299
import Theorems.hex_ff.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07300
import Theorems.hex_13.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07301
import Theorems.hex_6d.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07302
import Theorems.hex_34.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07303
import Theorems.hex_32.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07304
import Theorems.hex_3a.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07305
import Theorems.hex_92.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07306
import Theorems.hex_aa.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07307
import Theorems.hex_53.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07308
import Theorems.hex_dc.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07309
import Theorems.hex_ed.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07310
import Theorems.hex_f6.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07311
import Theorems.hex_d7.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07312
import Theorems.hex_e7.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07313
import Theorems.hex_b4.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07314
import Theorems.hex_e5.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07315
import Theorems.hex_ff.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07316
import Theorems.hex_7c.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07317
import Theorems.hex_56.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07318
import Theorems.hex_31.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07319
import Theorems.hex_0c.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07320
import Theorems.hex_7a.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07321
import Theorems.hex_e2.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07322
import Theorems.hex_77.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07323
import Theorems.hex_5e.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07324
import Theorems.hex_4d.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07325
import Theorems.hex_1c.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07326
import Theorems.hex_a4.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07327
import Theorems.hex_5f.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07328
import Theorems.hex_bc.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07329
import Theorems.hex_ee.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07330
import Theorems.hex_0c.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07331
import Theorems.hex_cb.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07332
import Theorems.hex_af.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07333
import Theorems.hex_19.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07334
import Theorems.hex_80.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07335
import Theorems.hex_e6.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07336
import Theorems.hex_9d.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07337
import Theorems.hex_cf.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07338
import Theorems.hex_e5.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07339
import Theorems.hex_82.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07340
import Theorems.hex_18.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07341
import Theorems.hex_09.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07342
import Theorems.hex_b6.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07343
import Theorems.hex_06.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07344
import Theorems.hex_a5.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07345

theorem solution (n : Nat)
    (hn : 2051624730942508333 < n) (hupper : n <= 2356479914408562661) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_2195669145254760517 : n ≤ 2195669145254760517 then
    if h_2122425292087592519 : n ≤ 2122425292087592519 then
      if h_2086724809523816857 : n ≤ 2086724809523816857 then
        if h_2069100372471414731 : n ≤ 2069100372471414731 then
          if h_2057433494882661361 : n ≤ 2057433494882661361 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07297 n (by omega) (by omega)
          else
            if h_2063258654945668357 : n ≤ 2063258654945668357 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07298 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07299 n (by omega) (by omega)
        else
          if h_2074958596237106387 : n ≤ 2074958596237106387 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07300 n (by omega) (by omega)
          else
            if h_2080833407372352587 : n ≤ 2080833407372352587 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07301 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07302 n (by omega) (by omega)
      else
        if h_2104499460421590593 : n ≤ 2104499460421590593 then
          if h_2092632950512937383 : n ≤ 2092632950512937383 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07303 n (by omega) (by omega)
          else
            if h_2098557822293793323 : n ≤ 2098557822293793323 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07304 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07305 n (by omega) (by omega)
        else
          if h_2110457935800542491 : n ≤ 2110457935800542491 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07306 n (by omega) (by omega)
          else
            if h_2116433231154202139 : n ≤ 2116433231154202139 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07307 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07308 n (by omega) (by omega)
    else
      if h_2158736695869543701 : n ≤ 2158736695869543701 then
        if h_2140503933931876837 : n ≤ 2140503933931876837 then
          if h_2128434512847605323 : n ≤ 2128434512847605323 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07309 n (by omega) (by omega)
          else
            if h_2134460708009669983 : n ≤ 2134460708009669983 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07310 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07311 n (by omega) (by omega)
        else
          if h_2146564358674668769 : n ≤ 2146564358674668769 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07312 n (by omega) (by omega)
          else
            if h_2152641904552713737 : n ≤ 2152641904552713737 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07313 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07314 n (by omega) (by omega)
      else
        if h_2177124596465099509 : n ≤ 2177124596465099509 then
          if h_2164848716123149157 : n ≤ 2164848716123149157 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07315 n (by omega) (by omega)
          else
            if h_2170978028756443847 : n ≤ 2170978028756443847 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07316 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07317 n (by omega) (by omega)
        else
          if h_2183288703869581573 : n ≤ 2183288703869581573 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07318 n (by omega) (by omega)
          else
            if h_2189470204944876437 : n ≤ 2189470204944876437 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07319 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07320 n (by omega) (by omega)
  else
    if h_2271440741335785203 : n ≤ 2271440741335785203 then
      if h_2233233667003948333 : n ≤ 2233233667003948333 then
        if h_2214371761048414883 : n ≤ 2214371761048414883 then
          if h_2201885731428918923 : n ≤ 2201885731428918923 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07321 n (by omega) (by omega)
          else
            if h_2208119946877753679 : n ≤ 2208119946877753679 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07322 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07323 n (by omega) (by omega)
        else
          if h_2220641261776254181 : n ≤ 2220641261776254181 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07324 n (by omega) (by omega)
          else
            if h_2226928549024396627 : n ≤ 2226928549024396627 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07325 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07326 n (by omega) (by omega)
      else
        if h_2252256169564224841 : n ≤ 2252256169564224841 then
          if h_2239556500522117121 : n ≤ 2239556500522117121 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07327 n (by omega) (by omega)
          else
            if h_2245897353951485141 : n ≤ 2245897353951485141 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07328 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07329 n (by omega) (by omega)
        else
          if h_2258632898333143859 : n ≤ 2258632898333143859 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07330 n (by omega) (by omega)
          else
            if h_2265027752765754437 : n ≤ 2265027752765754437 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07331 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07332 n (by omega) (by omega)
    else
      if h_2310301342825695313 : n ≤ 2310301342825695313 then
        if h_2290788697137365059 : n ≤ 2290788697137365059 then
          if h_2277871772550226129 : n ≤ 2277871772550226129 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07333 n (by omega) (by omega)
          else
            if h_2284321090328566979 : n ≤ 2284321090328566979 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07334 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07335 n (by omega) (by omega)
        else
          if h_2297274613713572707 : n ≤ 2297274613713572707 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07336 n (by omega) (by omega)
          else
            if h_2303778672309292313 : n ≤ 2303778672309292313 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07337 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07338 n (by omega) (by omega)
      else
        if h_2329980286465050781 : n ≤ 2329980286465050781 then
          if h_2316842482590597977 : n ≤ 2316842482590597977 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07339 n (by omega) (by omega)
          else
            if h_2323402148940595717 : n ≤ 2323402148940595717 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07340 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07341 n (by omega) (by omega)
        else
          if h_2343192609143381663 : n ≤ 2343192609143381663 then
            if h_2336577071880840673 : n ≤ 2336577071880840673 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07342 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07343 n (by omega) (by omega)
          else
            if h_2349826901328692593 : n ≤ 2349826901328692593 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07344 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07345 n (by omega) (by omega)
