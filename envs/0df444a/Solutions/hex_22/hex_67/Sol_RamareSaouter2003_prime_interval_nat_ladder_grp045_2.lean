-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp045
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:24.089693+00:00
-- url     : https://prove2.me/submissions/12842f86-a332-4232-a391-cc8e86068c21

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_ea.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02201
import Theorems.hex_a5.hex_2e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02202
import Theorems.hex_48.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02203
import Theorems.hex_1e.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02204
import Theorems.hex_d0.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02205
import Theorems.hex_4b.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02206
import Theorems.hex_7e.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02207
import Theorems.hex_84.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02208
import Theorems.hex_a2.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02209
import Theorems.hex_ba.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02210
import Theorems.hex_02.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02211
import Theorems.hex_31.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02212
import Theorems.hex_40.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02213
import Theorems.hex_c3.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02214
import Theorems.hex_29.hex_a4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02215
import Theorems.hex_75.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02216
import Theorems.hex_37.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02217
import Theorems.hex_45.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02218
import Theorems.hex_c3.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02219
import Theorems.hex_ce.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02220
import Theorems.hex_bd.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02221
import Theorems.hex_25.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02222
import Theorems.hex_26.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02223
import Theorems.hex_26.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02224
import Theorems.hex_27.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02225
import Theorems.hex_d1.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02226
import Theorems.hex_e3.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02227
import Theorems.hex_74.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02228
import Theorems.hex_60.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02229
import Theorems.hex_04.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02230
import Theorems.hex_b2.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02231
import Theorems.hex_b8.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02232
import Theorems.hex_cc.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02233
import Theorems.hex_c5.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02234
import Theorems.hex_86.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02235
import Theorems.hex_f8.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02236
import Theorems.hex_a7.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02237
import Theorems.hex_29.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02238
import Theorems.hex_16.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02239
import Theorems.hex_92.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02240
import Theorems.hex_0f.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02241
import Theorems.hex_3e.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02242
import Theorems.hex_ac.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02243
import Theorems.hex_0b.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02244
import Theorems.hex_91.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02245
import Theorems.hex_4d.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02246
import Theorems.hex_53.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02247
import Theorems.hex_7a.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02248
import Theorems.hex_62.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02249
import Theorems.hex_c9.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02250

theorem solution (n : Nat)
    (hn : 2082320379773 < n) (hupper : n <= 2363065123879) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_2218280052337 : n ≤ 2218280052337 then
    if h_2146514230279 : n ≤ 2146514230279 then
      if h_2114175007969 : n ≤ 2114175007969 then
        if h_2098187573597 : n ≤ 2098187573597 then
          if h_2087596139971 : n ≤ 2087596139971 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02201 n (by omega) (by omega)
          else
            if h_2092885193411 : n ≤ 2092885193411 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02202 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02203 n (by omega) (by omega)
        else
          if h_2103503313673 : n ≤ 2103503313673 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02204 n (by omega) (by omega)
          else
            if h_2108832447343 : n ≤ 2108832447343 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02205 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02206 n (by omega) (by omega)
      else
        if h_2130283589209 : n ≤ 2130283589209 then
          if h_2119531029367 : n ≤ 2119531029367 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02207 n (by omega) (by omega)
          else
            if h_2124900545179 : n ≤ 2124900545179 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02208 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02209 n (by omega) (by omega)
        else
          if h_2135680195421 : n ≤ 2135680195421 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02210 n (by omega) (by omega)
          else
            if h_2141090397769 : n ≤ 2141090397769 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02211 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02212 n (by omega) (by omega)
    else
      if h_2179345377019 : n ≤ 2179345377019 then
        if h_2162867850643 : n ≤ 2162867850643 then
          if h_2151951727069 : n ≤ 2151951727069 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02213 n (by omega) (by omega)
          else
            if h_2157402922459 : n ≤ 2157402922459 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02214 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02215 n (by omega) (by omega)
        else
          if h_2168346546143 : n ≤ 2168346546143 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02216 n (by omega) (by omega)
          else
            if h_2173839043433 : n ≤ 2173839043433 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02217 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02218 n (by omega) (by omega)
      else
        if h_2195947742909 : n ≤ 2195947742909 then
          if h_2184865581553 : n ≤ 2184865581553 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02219 n (by omega) (by omega)
          else
            if h_2190399691943 : n ≤ 2190399691943 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02220 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02221 n (by omega) (by omega)
        else
          if h_2207085806407 : n ≤ 2207085806407 then
            if h_2201509769401 : n ≤ 2201509769401 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02222 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02223 n (by omega) (by omega)
          else
            if h_2212675888919 : n ≤ 2212675888919 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02224 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02225 n (by omega) (by omega)
  else
    if h_2286641242231 : n ≤ 2286641242231 then
      if h_2252202710621 : n ≤ 2252202710621 then
        if h_2235177380441 : n ≤ 2235177380441 then
          if h_2223898331819 : n ≤ 2223898331819 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02226 n (by omega) (by omega)
          else
            if h_2229530762717 : n ≤ 2229530762717 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02227 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02228 n (by omega) (by omega)
        else
          if h_2240838220429 : n ≤ 2240838220429 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02229 n (by omega) (by omega)
          else
            if h_2246513318677 : n ≤ 2246513318677 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02230 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02231 n (by omega) (by omega)
      else
        if h_2269357007447 : n ≤ 2269357007447 then
          if h_2257906432063 : n ≤ 2257906432063 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02232 n (by omega) (by omega)
          else
            if h_2263624519049 : n ≤ 2263624519049 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02233 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02234 n (by omega) (by omega)
        else
          if h_2275103933279 : n ≤ 2275103933279 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02235 n (by omega) (by omega)
          else
            if h_2280865332799 : n ≤ 2280865332799 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02236 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02237 n (by omega) (by omega)
    else
      if h_2321603447827 : n ≤ 2321603447827 then
        if h_2304056393633 : n ≤ 2304056393633 then
          if h_2292431697883 : n ≤ 2292431697883 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02238 n (by omega) (by omega)
          else
            if h_2298236736139 : n ≤ 2298236736139 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02239 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02240 n (by omega) (by omega)
        else
          if h_2309890706917 : n ≤ 2309890706917 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02241 n (by omega) (by omega)
          else
            if h_2315739712721 : n ≤ 2315739712721 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02242 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02243 n (by omega) (by omega)
      else
        if h_2339283398077 : n ≤ 2339283398077 then
          if h_2327481949043 : n ≤ 2327481949043 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02244 n (by omega) (by omega)
          else
            if h_2333375253371 : n ≤ 2333375253371 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02245 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02246 n (by omega) (by omega)
        else
          if h_2351144356921 : n ≤ 2351144356921 then
            if h_2345206420171 : n ≤ 2345206420171 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02247 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02248 n (by omega) (by omega)
          else
            if h_2357097245681 : n ≤ 2357097245681 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02249 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02250 n (by omega) (by omega)
