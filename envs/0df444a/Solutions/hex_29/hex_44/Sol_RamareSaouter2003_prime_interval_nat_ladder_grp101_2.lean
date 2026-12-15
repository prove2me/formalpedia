-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp101
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:56.215873+00:00
-- url     : https://prove2.me/submissions/28a1c1da-2c5d-4efa-8794-a69b5f6c4549

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_2b.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05001
import Theorems.hex_a0.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05002
import Theorems.hex_ab.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05003
import Theorems.hex_5a.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05004
import Theorems.hex_91.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05005
import Theorems.hex_f6.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05006
import Theorems.hex_23.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05007
import Theorems.hex_c6.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05008
import Theorems.hex_84.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05009
import Theorems.hex_2a.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05010
import Theorems.hex_d5.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05011
import Theorems.hex_c2.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05012
import Theorems.hex_85.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05013
import Theorems.hex_83.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05014
import Theorems.hex_4a.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05015
import Theorems.hex_db.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05016
import Theorems.hex_e1.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05017
import Theorems.hex_33.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05018
import Theorems.hex_60.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05019
import Theorems.hex_e6.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05020
import Theorems.hex_d6.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05021
import Theorems.hex_84.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05022
import Theorems.hex_7c.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05023
import Theorems.hex_bd.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05024
import Theorems.hex_25.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05025
import Theorems.hex_a6.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05026
import Theorems.hex_d5.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05027
import Theorems.hex_1f.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05028
import Theorems.hex_7d.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05029
import Theorems.hex_2d.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05030
import Theorems.hex_44.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05031
import Theorems.hex_aa.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05032
import Theorems.hex_47.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05033
import Theorems.hex_21.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05034
import Theorems.hex_42.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05035
import Theorems.hex_7d.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05036
import Theorems.hex_70.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05037
import Theorems.hex_46.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05038
import Theorems.hex_92.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05039
import Theorems.hex_a3.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05040
import Theorems.hex_65.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05041
import Theorems.hex_c1.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05042
import Theorems.hex_68.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05043
import Theorems.hex_15.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05044
import Theorems.hex_a6.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05045
import Theorems.hex_44.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05046
import Theorems.hex_f9.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05047
import Theorems.hex_57.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05048
import Theorems.hex_75.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05049
import Theorems.hex_85.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05050

theorem solution (n : Nat)
    (hn : 3112164993040603 < n) (hupper : n <= 3584629562138893) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_3340060007181179 : n ≤ 3340060007181179 then
    if h_3219551679476299 : n ≤ 3219551679476299 then
      if h_3165402118287133 : n ≤ 3165402118287133 then
        if h_3138670813359293 : n ≤ 3138670813359293 then
          if h_3120976377035213 : n ≤ 3120976377035213 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05001 n (by omega) (by omega)
          else
            if h_3129812312147687 : n ≤ 3129812312147687 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05002 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05003 n (by omega) (by omega)
        else
          if h_3147556985497789 : n ≤ 3147556985497789 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05004 n (by omega) (by omega)
          else
            if h_3156466841451169 : n ≤ 3156466841451169 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05005 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05006 n (by omega) (by omega)
      else
        if h_3192361694343769 : n ≤ 3192361694343769 then
          if h_3174362078250859 : n ≤ 3174362078250859 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05007 n (by omega) (by omega)
          else
            if h_3183349150410151 : n ≤ 3183349150410151 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05008 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05009 n (by omega) (by omega)
        else
          if h_3201400217261761 : n ≤ 3201400217261761 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05010 n (by omega) (by omega)
          else
            if h_3210463415521493 : n ≤ 3210463415521493 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05011 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05012 n (by omega) (by omega)
    else
      if h_3274617111391277 : n ≤ 3274617111391277 then
        if h_3246972755879221 : n ≤ 3246972755879221 then
          if h_3228664609438531 : n ≤ 3228664609438531 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05013 n (by omega) (by omega)
          else
            if h_3237805555275689 : n ≤ 3237805555275689 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05014 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05015 n (by omega) (by omega)
        else
          if h_3256163527256249 : n ≤ 3256163527256249 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05016 n (by omega) (by omega)
          else
            if h_3265379746272883 : n ≤ 3265379746272883 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05017 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05018 n (by omega) (by omega)
      else
        if h_3302506467141121 : n ≤ 3302506467141121 then
          if h_3283887360346949 : n ≤ 3283887360346949 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05019 n (by omega) (by omega)
          else
            if h_3293182988520587 : n ≤ 3293182988520587 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05020 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05021 n (by omega) (by omega)
        else
          if h_3321228227532079 : n ≤ 3321228227532079 then
            if h_3311856243277633 : n ≤ 3311856243277633 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05022 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05023 n (by omega) (by omega)
          else
            if h_3330630999076697 : n ≤ 3330630999076697 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05024 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05025 n (by omega) (by omega)
  else
    if h_3455312018370721 : n ≤ 3455312018370721 then
      if h_3397198018424809 : n ≤ 3397198018424809 then
        if h_3368508485949041 : n ≤ 3368508485949041 then
          if h_3349515539127787 : n ≤ 3349515539127787 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05026 n (by omega) (by omega)
          else
            if h_3358998693650947 : n ≤ 3358998693650947 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05027 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05028 n (by omega) (by omega)
        else
          if h_3378045434854487 : n ≤ 3378045434854487 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05029 n (by omega) (by omega)
          else
            if h_3387609721239923 : n ≤ 3387609721239923 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05030 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05031 n (by omega) (by omega)
      else
        if h_3426131543043301 : n ≤ 3426131543043301 then
          if h_3406816207994909 : n ≤ 3406816207994909 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05032 n (by omega) (by omega)
          else
            if h_3416460738023239 : n ≤ 3416460738023239 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05033 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05034 n (by omega) (by omega)
        else
          if h_3435831488194333 : n ≤ 3435831488194333 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05035 n (by omega) (by omega)
          else
            if h_3445557475471093 : n ≤ 3445557475471093 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05036 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05037 n (by omega) (by omega)
    else
      if h_3514405686835181 : n ≤ 3514405686835181 then
        if h_3484734180442069 : n ≤ 3484734180442069 then
          if h_3465094834998983 : n ≤ 3465094834998983 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05038 n (by omega) (by omega)
          else
            if h_3474895716108361 : n ≤ 3474895716108361 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05039 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05040 n (by omega) (by omega)
        else
          if h_3494597660736629 : n ≤ 3494597660736629 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05041 n (by omega) (by omega)
          else
            if h_3504485261973739 : n ≤ 3504485261973739 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05042 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05043 n (by omega) (by omega)
      else
        if h_3544333954482221 : n ≤ 3544333954482221 then
          if h_3524349269516627 : n ≤ 3524349269516627 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05044 n (by omega) (by omega)
          else
            if h_3534327713922389 : n ≤ 3534327713922389 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05045 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05046 n (by omega) (by omega)
        else
          if h_3564425163626009 : n ≤ 3564425163626009 then
            if h_3554368410087091 : n ≤ 3554368410087091 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05047 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05048 n (by omega) (by omega)
          else
            if h_3574511430375959 : n ≤ 3574511430375959 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05049 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05050 n (by omega) (by omega)
