-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp145
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:19.41013+00:00
-- url     : https://prove2.me/submissions/4a610d86-8856-4355-81f6-c8e189d07082

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_55.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07199
import Theorems.hex_20.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07200
import Theorems.hex_39.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07201
import Theorems.hex_4b.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07202
import Theorems.hex_7a.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07203
import Theorems.hex_cd.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07204
import Theorems.hex_00.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07205
import Theorems.hex_7b.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07206
import Theorems.hex_6a.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07207
import Theorems.hex_a0.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07208
import Theorems.hex_4e.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07209
import Theorems.hex_ab.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07210
import Theorems.hex_54.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07211
import Theorems.hex_a9.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07212
import Theorems.hex_0b.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07213
import Theorems.hex_98.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07214
import Theorems.hex_46.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07215
import Theorems.hex_48.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07216
import Theorems.hex_6d.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07217
import Theorems.hex_38.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07218
import Theorems.hex_03.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07219
import Theorems.hex_2c.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07220
import Theorems.hex_fb.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07221
import Theorems.hex_75.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07222
import Theorems.hex_ec.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07223
import Theorems.hex_79.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07224
import Theorems.hex_43.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07225
import Theorems.hex_3c.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07226
import Theorems.hex_0d.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07227
import Theorems.hex_14.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07228
import Theorems.hex_d4.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07229
import Theorems.hex_b1.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07230
import Theorems.hex_47.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07231
import Theorems.hex_f8.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07232
import Theorems.hex_67.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07233
import Theorems.hex_64.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07234
import Theorems.hex_69.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07235
import Theorems.hex_77.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07236
import Theorems.hex_a2.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07237
import Theorems.hex_13.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07238
import Theorems.hex_37.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07239
import Theorems.hex_fb.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07240
import Theorems.hex_76.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07241
import Theorems.hex_05.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07242
import Theorems.hex_45.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07243
import Theorems.hex_d2.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07244
import Theorems.hex_b6.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07245
import Theorems.hex_41.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07246
import Theorems.hex_bc.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07247

theorem solution (n : Nat)
    (hn : 1555129419536567443 < n) (hupper : n <= 1786208619689263597) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_1664314896147708947 : n ≤ 1664314896147708947 then
    if h_1608796127411746643 : n ≤ 1608796127411746643 then
      if h_1581735203262107591 : n ≤ 1581735203262107591 then
        if h_1568375869004409203 : n ≤ 1568375869004409203 then
          if h_1559532411725695061 : n ≤ 1559532411725695061 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07199 n (by omega) (by omega)
          else
            if h_1563947921001005599 : n ≤ 1563947921001005599 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07200 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07201 n (by omega) (by omega)
        else
          if h_1572816407140790269 : n ≤ 1572816407140790269 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07202 n (by omega) (by omega)
          else
            if h_1577269472085932761 : n ≤ 1577269472085932761 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07203 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07204 n (by omega) (by omega)
      else
        if h_1595208309213021299 : n ≤ 1595208309213021299 then
          if h_1586213554842589961 : n ≤ 1586213554842589961 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07205 n (by omega) (by omega)
          else
            if h_1590704545928669903 : n ≤ 1590704545928669903 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07206 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07207 n (by omega) (by omega)
        else
          if h_1599724816338037867 : n ≤ 1599724816338037867 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07208 n (by omega) (by omega)
          else
            if h_1604254046385183899 : n ≤ 1604254046385183899 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07209 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07210 n (by omega) (by omega)
    else
      if h_1636320094067588393 : n ≤ 1636320094067588393 then
        if h_1622499773540248469 : n ≤ 1622499773540248469 then
          if h_1613351086704584819 : n ≤ 1613351086704584819 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07211 n (by omega) (by omega)
          else
            if h_1617918952232553101 : n ≤ 1617918952232553101 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07212 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07213 n (by omega) (by omega)
        else
          if h_1627093535238165971 : n ≤ 1627093535238165971 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07214 n (by omega) (by omega)
          else
            if h_1631700328593609961 : n ≤ 1631700328593609961 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07215 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07216 n (by omega) (by omega)
      else
        if h_1650258061042319549 : n ≤ 1650258061042319549 then
          if h_1640952933391150133 : n ≤ 1640952933391150133 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07217 n (by omega) (by omega)
          else
            if h_1645598905535132599 : n ≤ 1645598905535132599 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07218 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07219 n (by omega) (by omega)
        else
          if h_1654930438331023837 : n ≤ 1654930438331023837 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07220 n (by omega) (by omega)
          else
            if h_1659616047557005327 : n ≤ 1659616047557005327 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07221 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07222 n (by omega) (by omega)
  else
    if h_1721749572615998407 : n ≤ 1721749572615998407 then
      if h_1692788598955354093 : n ≤ 1692788598955354093 then
        if h_1678491350248809071 : n ≤ 1678491350248809071 then
          if h_1669027074104534233 : n ≤ 1669027074104534233 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07223 n (by omega) (by omega)
          else
            if h_1673752558073636533 : n ≤ 1673752558073636533 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07224 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07225 n (by omega) (by omega)
        else
          if h_1683243600722413291 : n ≤ 1683243600722413291 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07226 n (by omega) (by omega)
          else
            if h_1688009374576052243 : n ≤ 1688009374576052243 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07227 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07228 n (by omega) (by omega)
      else
        if h_1707207692349521819 : n ≤ 1707207692349521819 then
          if h_1697581388617244891 : n ≤ 1697581388617244891 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07229 n (by omega) (by omega)
          else
            if h_1702387709524403357 : n ≤ 1702387709524403357 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07230 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07231 n (by omega) (by omega)
        else
          if h_1712041295413776937 : n ≤ 1712041295413776937 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07232 n (by omega) (by omega)
          else
            if h_1716888597559616959 : n ≤ 1716888597559616959 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07233 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07234 n (by omega) (by omega)
    else
      if h_1751205534335583467 : n ≤ 1751205534335583467 then
        if h_1736415064240270793 : n ≤ 1736415064240270793 then
          if h_1726624280942528939 : n ≤ 1726624280942528939 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07235 n (by omega) (by omega)
          else
            if h_1731512883620641621 : n ≤ 1731512883620641621 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07236 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07237 n (by omega) (by omega)
        else
          if h_1741331176924832989 : n ≤ 1741331176924832989 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07238 n (by omega) (by omega)
          else
            if h_1746261345437563133 : n ≤ 1746261345437563133 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07239 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07240 n (by omega) (by omega)
      else
        if h_1766122092409985291 : n ≤ 1766122092409985291 then
          if h_1756163661656159363 : n ≤ 1756163661656159363 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07241 n (by omega) (by omega)
          else
            if h_1761135900669375493 : n ≤ 1761135900669375493 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07242 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07243 n (by omega) (by omega)
        else
          if h_1776137011787332001 : n ≤ 1776137011787332001 then
            if h_1771122521923675223 : n ≤ 1771122521923675223 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07244 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07245 n (by omega) (by omega)
          else
            if h_1781165596792354427 : n ≤ 1781165596792354427 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07246 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07247 n (by omega) (by omega)
