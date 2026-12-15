-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp168
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:00.081124+00:00
-- url     : https://prove2.me/submissions/b86931de-85e8-4dd8-a74c-eaf52830062f

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_80.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08326
import Theorems.hex_77.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08327
import Theorems.hex_ae.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08328
import Theorems.hex_d5.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08329
import Theorems.hex_db.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08330
import Theorems.hex_5a.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08331
import Theorems.hex_a0.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08332
import Theorems.hex_de.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08333
import Theorems.hex_0a.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08334
import Theorems.hex_8c.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08335
import Theorems.hex_13.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08336
import Theorems.hex_a3.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08337
import Theorems.hex_38.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08338
import Theorems.hex_7a.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08339
import Theorems.hex_9c.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08340
import Theorems.hex_d7.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08341
import Theorems.hex_bd.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08342
import Theorems.hex_8e.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08343
import Theorems.hex_21.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08344
import Theorems.hex_1d.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08345
import Theorems.hex_0f.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08346
import Theorems.hex_42.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08347
import Theorems.hex_0b.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08348
import Theorems.hex_50.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08349
import Theorems.hex_83.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08350
import Theorems.hex_1f.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08351
import Theorems.hex_e9.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08352
import Theorems.hex_fa.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08353
import Theorems.hex_af.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08354
import Theorems.hex_f6.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08355
import Theorems.hex_e3.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08356
import Theorems.hex_23.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08357
import Theorems.hex_ac.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08358
import Theorems.hex_4c.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08359
import Theorems.hex_f0.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08360
import Theorems.hex_cc.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08361
import Theorems.hex_0a.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08362
import Theorems.hex_91.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08363
import Theorems.hex_56.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08364
import Theorems.hex_36.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08365
import Theorems.hex_28.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08366
import Theorems.hex_38.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08367
import Theorems.hex_2f.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08368
import Theorems.hex_b2.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08369
import Theorems.hex_96.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08370
import Theorems.hex_d5.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08371
import Theorems.hex_91.hex_b2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08372
import Theorems.hex_ed.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08373
import Theorems.hex_7a.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08374

theorem solution (n : Nat)
    (hn : 34149953953884191081 < n) (hupper : n <= 38490349635789503129) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_36211019110965740051 : n ≤ 36211019110965740051 then
    if h_35165390163046719899 : n ≤ 35165390163046719899 then
      if h_34653953957107184411 : n ≤ 34653953957107184411 then
        if h_34401031284487516147 : n ≤ 34401031284487516147 then
          if h_34233442162317985823 : n ≤ 34233442162317985823 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08326 n (by omega) (by omega)
          else
            if h_34317134348948354963 : n ≤ 34317134348948354963 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08327 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08328 n (by omega) (by omega)
        else
          if h_34485132604587298157 : n ≤ 34485132604587298157 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08329 n (by omega) (by omega)
          else
            if h_34569440201229348797 : n ≤ 34569440201229348797 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08330 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08331 n (by omega) (by omega)
      else
        if h_34908734994686732761 : n ≤ 34908734994686732761 then
          if h_34738673743481076883 : n ≤ 34738673743481076883 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08332 n (by omega) (by omega)
          else
            if h_34823600291702163941 : n ≤ 34823600291702163941 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08333 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08334 n (by omega) (by omega)
        else
          if h_34994077895241494023 : n ≤ 34994077895241494023 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08335 n (by omega) (by omega)
          else
            if h_35079629443167444139 : n ≤ 35079629443167444139 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08336 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08337 n (by omega) (by omega)
    else
      if h_35684375775850238191 : n ≤ 35684375775850238191 then
        if h_35423932099221691177 : n ≤ 35423932099221691177 then
          if h_35251359821101357001 : n ≤ 35251359821101357001 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08338 n (by omega) (by omega)
          else
            if h_35337540689963803051 : n ≤ 35337540689963803051 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08339 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08340 n (by omega) (by omega)
        else
          if h_35510534695243968161 : n ≤ 35510534695243968161 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08341 n (by omega) (by omega)
          else
            if h_35597349152943368239 : n ≤ 35597349152943368239 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08342 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08343 n (by omega) (by omega)
      else
        if h_35946732600096872629 : n ≤ 35946732600096872629 then
          if h_35771615168030104901 : n ≤ 35771615168030104901 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08344 n (by omega) (by omega)
          else
            if h_35859066606265250687 : n ≤ 35859066606265250687 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08345 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08346 n (by omega) (by omega)
        else
          if h_36034613362207440863 : n ≤ 36034613362207440863 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08347 n (by omega) (by omega)
          else
            if h_36122708133412986289 : n ≤ 36122708133412986289 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08348 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08349 n (by omega) (by omega)
  else
    if h_37287742229152126651 : n ≤ 37287742229152126651 then
      if h_36745437079804527307 : n ≤ 36745437079804527307 then
        if h_36477249448742504291 : n ≤ 36477249448742504291 then
          if h_36299545678845736943 : n ≤ 36299545678845736943 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08350 n (by omega) (by omega)
          else
            if h_36388289064595958797 : n ≤ 36388289064595958797 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08351 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08352 n (by omega) (by omega)
        else
          if h_36566427289380794879 : n ≤ 36566427289380794879 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08353 n (by omega) (by omega)
          else
            if h_36655822669571819299 : n ≤ 36655822669571819299 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08354 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08355 n (by omega) (by omega)
      else
        if h_37015596550183691117 : n ≤ 37015596550183691117 then
          if h_36835270556978257081 : n ≤ 36835270556978257081 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08356 n (by omega) (by omega)
          else
            if h_36925323271132796009 : n ≤ 36925323271132796009 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08357 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08358 n (by omega) (by omega)
        else
          if h_37106090467451529893 : n ≤ 37106090467451529893 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08359 n (by omega) (by omega)
          else
            if h_37196805440914715749 : n ≤ 37196805440914715749 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08360 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08361 n (by omega) (by omega)
    else
      if h_37838050265856722197 : n ≤ 37838050265856722197 then
        if h_37561888812432904529 : n ≤ 37561888812432904529 then
          if h_37378901531905840661 : n ≤ 37378901531905840661 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08362 n (by omega) (by omega)
          else
            if h_37470283415137392217 : n ≤ 37470283415137392217 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08363 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08364 n (by omega) (by omega)
        else
          if h_37653718318372828769 : n ≤ 37653718318372828769 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08365 n (by omega) (by omega)
          else
            if h_37745771653462941643 : n ≤ 37745771653462941643 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08366 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08367 n (by omega) (by omega)
      else
        if h_38116242021498197597 : n ≤ 38116242021498197597 then
          if h_37930553687926540051 : n ≤ 37930553687926540051 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08368 n (by omega) (by omega)
          else
            if h_38023284504698725963 : n ≤ 38023284504698725963 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08369 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08370 n (by omega) (by omega)
        else
          if h_38302839043089010909 : n ≤ 38302839043089010909 then
            if h_38209426530389696509 : n ≤ 38209426530389696509 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08371 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08372 n (by omega) (by omega)
          else
            if h_38396480037726709361 : n ≤ 38396480037726709361 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08373 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08374 n (by omega) (by omega)
