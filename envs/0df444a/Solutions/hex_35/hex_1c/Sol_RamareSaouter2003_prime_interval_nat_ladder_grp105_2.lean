-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp105
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:55.557342+00:00
-- url     : https://prove2.me/submissions/cf149de0-caaa-41ff-927d-5211244b1983

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_26.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05201
import Theorems.hex_a9.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05202
import Theorems.hex_fc.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05203
import Theorems.hex_b7.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05204
import Theorems.hex_b9.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05205
import Theorems.hex_3d.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05206
import Theorems.hex_7f.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05207
import Theorems.hex_33.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05208
import Theorems.hex_b2.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05209
import Theorems.hex_72.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05210
import Theorems.hex_53.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05211
import Theorems.hex_c2.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05212
import Theorems.hex_5c.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05213
import Theorems.hex_ce.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05214
import Theorems.hex_1a.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05215
import Theorems.hex_da.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05216
import Theorems.hex_43.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05217
import Theorems.hex_62.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05218
import Theorems.hex_ad.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05219
import Theorems.hex_8b.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05220
import Theorems.hex_04.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05221
import Theorems.hex_d9.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05222
import Theorems.hex_bf.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05223
import Theorems.hex_df.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05224
import Theorems.hex_24.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05225
import Theorems.hex_5e.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05226
import Theorems.hex_be.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05227
import Theorems.hex_41.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05228
import Theorems.hex_d5.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05229
import Theorems.hex_35.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05230
import Theorems.hex_2d.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05231
import Theorems.hex_94.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05232
import Theorems.hex_ca.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05233
import Theorems.hex_40.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05234
import Theorems.hex_c2.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05235
import Theorems.hex_bf.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05236
import Theorems.hex_50.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05237
import Theorems.hex_60.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05238
import Theorems.hex_7d.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05239
import Theorems.hex_4c.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05240
import Theorems.hex_bf.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05241
import Theorems.hex_9f.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05242
import Theorems.hex_b6.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05243
import Theorems.hex_2f.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05244
import Theorems.hex_16.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05245
import Theorems.hex_69.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05246
import Theorems.hex_ae.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05247
import Theorems.hex_90.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05248
import Theorems.hex_7b.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05249
import Theorems.hex_d7.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05250

theorem solution (n : Nat)
    (hn : 5477696691841147 < n) (hupper : n <= 6309300846480967) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_5878812857266847 : n ≤ 5878812857266847 then
    if h_5666703374560037 : n ≤ 5666703374560037 then
      if h_5571391613509879 : n ≤ 5571391613509879 then
        if h_5524345238481203 : n ≤ 5524345238481203 then
          if h_5493205354621591 : n ≤ 5493205354621591 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05201 n (by omega) (by omega)
          else
            if h_5508749447974909 : n ≤ 5508749447974909 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05202 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05203 n (by omega) (by omega)
        else
          if h_5539984654522057 : n ≤ 5539984654522057 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05204 n (by omega) (by omega)
          else
            if h_5555664366106853 : n ≤ 5555664366106853 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05205 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05206 n (by omega) (by omega)
      else
        if h_5618847800690743 : n ≤ 5618847800690743 then
          if h_5587165303968217 : n ≤ 5587165303968217 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05207 n (by omega) (by omega)
          else
            if h_5602984206450437 : n ≤ 5602984206450437 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05208 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05209 n (by omega) (by omega)
        else
          if h_5634754842240791 : n ≤ 5634754842240791 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05210 n (by omega) (by omega)
          else
            if h_5650705713797161 : n ≤ 5650705713797161 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05211 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05212 n (by omega) (by omega)
    else
      if h_5763629572098011 : n ≤ 5763629572098011 then
        if h_5714966136141209 : n ≤ 5714966136141209 then
          if h_5682746105830709 : n ≤ 5682746105830709 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05213 n (by omega) (by omega)
          else
            if h_5698833564109951 : n ≤ 5698833564109951 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05214 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05215 n (by omega) (by omega)
        else
          if h_5731144674003911 : n ≤ 5731144674003911 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05216 n (by omega) (by omega)
          else
            if h_5747365186209281 : n ≤ 5747365186209281 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05217 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05218 n (by omega) (by omega)
      else
        if h_5812715845591363 : n ≤ 5812715845591363 then
          if h_5779947047186777 : n ≤ 5779947047186777 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05219 n (by omega) (by omega)
          else
            if h_5796305094574933 : n ≤ 5796305094574933 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05220 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05221 n (by omega) (by omega)
        else
          if h_5845673757519649 : n ≤ 5845673757519649 then
            if h_5829170403374177 : n ≤ 5829170403374177 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05222 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05223 n (by omega) (by omega)
          else
            if h_5862220957213051 : n ≤ 5862220957213051 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05224 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05225 n (by omega) (by omega)
  else
    if h_6081645671724317 : n ≤ 6081645671724317 then
      if h_5979376284678977 : n ≤ 5979376284678977 then
        if h_5928881710133713 : n ≤ 5928881710133713 then
          if h_5895454316367311 : n ≤ 5895454316367311 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05226 n (by omega) (by omega)
          else
            if h_5912143128974461 : n ≤ 5912143128974461 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05227 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05228 n (by omega) (by omega)
        else
          if h_5945667700557239 : n ≤ 5945667700557239 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05229 n (by omega) (by omega)
          else
            if h_5962499811203401 : n ≤ 5962499811203401 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05230 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05231 n (by omega) (by omega)
      else
        if h_6030297589561699 : n ≤ 6030297589561699 then
          if h_5996299993964561 : n ≤ 5996299993964561 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05232 n (by omega) (by omega)
          else
            if h_6013276622483099 : n ≤ 6013276622483099 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05233 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05234 n (by omega) (by omega)
        else
          if h_6047370925927273 : n ≤ 6047370925927273 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05235 n (by omega) (by omega)
          else
            if h_6064490044896901 : n ≤ 6064490044896901 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05236 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05237 n (by omega) (by omega)
    else
      if h_6185671123801877 : n ≤ 6185671123801877 then
        if h_6133431673599827 : n ≤ 6133431673599827 then
          if h_6098861469164987 : n ≤ 6098861469164987 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05238 n (by omega) (by omega)
          else
            if h_6116126930645899 : n ≤ 6116126930645899 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05239 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05240 n (by omega) (by omega)
        else
          if h_6150797261562803 : n ≤ 6150797261562803 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05241 n (by omega) (by omega)
          else
            if h_6168207811473847 : n ≤ 6168207811473847 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05242 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05243 n (by omega) (by omega)
      else
        if h_6238353558244663 : n ≤ 6238353558244663 then
          if h_6203182753629073 : n ≤ 6203182753629073 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05244 n (by omega) (by omega)
          else
            if h_6220743580262111 : n ≤ 6220743580262111 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05245 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05246 n (by omega) (by omega)
        else
          if h_6273726767154439 : n ≤ 6273726767154439 then
            if h_6256014210815461 : n ≤ 6256014210815461 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05247 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05248 n (by omega) (by omega)
          else
            if h_6291488149303381 : n ≤ 6291488149303381 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05249 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05250 n (by omega) (by omega)
