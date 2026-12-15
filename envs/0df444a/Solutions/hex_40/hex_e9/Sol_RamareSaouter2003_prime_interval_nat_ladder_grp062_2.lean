-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp062
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:07.259367+00:00
-- url     : https://prove2.me/submissions/5b5173c9-24d4-43cc-a558-b91150ad585e

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_10.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03051
import Theorems.hex_c6.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03052
import Theorems.hex_7c.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03053
import Theorems.hex_02.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03054
import Theorems.hex_b7.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03055
import Theorems.hex_f5.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03056
import Theorems.hex_68.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03057
import Theorems.hex_cb.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03058
import Theorems.hex_3f.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03059
import Theorems.hex_35.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03060
import Theorems.hex_45.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03061
import Theorems.hex_08.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03062
import Theorems.hex_06.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03063
import Theorems.hex_cf.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03064
import Theorems.hex_d4.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03065
import Theorems.hex_0f.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03066
import Theorems.hex_69.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03067
import Theorems.hex_09.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03068
import Theorems.hex_03.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03069
import Theorems.hex_ed.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03070
import Theorems.hex_1b.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03071
import Theorems.hex_37.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03072
import Theorems.hex_d6.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03073
import Theorems.hex_05.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03074
import Theorems.hex_37.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03075
import Theorems.hex_f1.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03076
import Theorems.hex_c4.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03077
import Theorems.hex_5f.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03078
import Theorems.hex_47.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03079
import Theorems.hex_d9.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03080
import Theorems.hex_03.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03081
import Theorems.hex_d6.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03082
import Theorems.hex_a6.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03083
import Theorems.hex_0d.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03084
import Theorems.hex_d2.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03085
import Theorems.hex_87.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03086
import Theorems.hex_90.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03087
import Theorems.hex_e6.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03088
import Theorems.hex_3b.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03089
import Theorems.hex_77.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03090
import Theorems.hex_f4.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03091
import Theorems.hex_8d.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03092
import Theorems.hex_e2.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03093
import Theorems.hex_48.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03094
import Theorems.hex_03.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03095
import Theorems.hex_71.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03096
import Theorems.hex_43.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03097
import Theorems.hex_0b.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03098
import Theorems.hex_bf.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03099
import Theorems.hex_f9.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03100

theorem solution (n : Nat)
    (hn : 17170407053213 < n) (hupper : n <= 19429088181631) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_18264866623151 : n ≤ 18264866623151 then
    if h_17687311716967 : n ≤ 17687311716967 then
      if h_17426942986637 : n ≤ 17426942986637 then
        if h_17298199466293 : n ≤ 17298199466293 then
          if h_17212899280439 : n ≤ 17212899280439 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03051 n (by omega) (by omega)
          else
            if h_17255496664727 : n ≤ 17255496664727 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03052 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03053 n (by omega) (by omega)
        else
          if h_17341007945983 : n ≤ 17341007945983 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03054 n (by omega) (by omega)
          else
            if h_17383922365387 : n ≤ 17383922365387 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03055 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03056 n (by omega) (by omega)
      else
        if h_17556644693053 : n ≤ 17556644693053 then
          if h_17470070072591 : n ≤ 17470070072591 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03057 n (by omega) (by omega)
          else
            if h_17513303886719 : n ≤ 17513303886719 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03058 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03059 n (by omega) (by omega)
        else
          if h_17600092756471 : n ≤ 17600092756471 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03060 n (by omega) (by omega)
          else
            if h_17643648342401 : n ≤ 17643648342401 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03061 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03062 n (by omega) (by omega)
    else
      if h_17951570508337 : n ≤ 17951570508337 then
        if h_17818951242853 : n ≤ 17818951242853 then
          if h_17731083146801 : n ≤ 17731083146801 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03063 n (by omega) (by omega)
          else
            if h_17774962899427 : n ≤ 17774962899427 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03064 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03065 n (by omega) (by omega)
        else
          if h_17863048445563 : n ≤ 17863048445563 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03066 n (by omega) (by omega)
          else
            if h_17907254777389 : n ≤ 17907254777389 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03067 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03068 n (by omega) (by omega)
      else
        if h_18085176805777 : n ≤ 18085176805777 then
          if h_17995995908971 : n ≤ 17995995908971 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03069 n (by omega) (by omega)
          else
            if h_18040531250773 : n ≤ 18040531250773 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03070 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03071 n (by omega) (by omega)
        else
          if h_18174799647163 : n ≤ 18174799647163 then
            if h_18129932846801 : n ≤ 18129932846801 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03072 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03073 n (by omega) (by omega)
          else
            if h_18219777481007 : n ≤ 18219777481007 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03074 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03075 n (by omega) (by omega)
  else
    if h_18814719325967 : n ≤ 18814719325967 then
      if h_18537754422853 : n ≤ 18537754422853 then
        if h_18400804657163 : n ≤ 18400804657163 then
          if h_18310067348987 : n ≤ 18310067348987 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03076 n (by omega) (by omega)
          else
            if h_18355379934739 : n ≤ 18355379934739 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03077 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03078 n (by omega) (by omega)
        else
          if h_18446341793717 : n ≤ 18446341793717 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03079 n (by omega) (by omega)
          else
            if h_18491991622669 : n ≤ 18491991622669 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03080 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03081 n (by omega) (by omega)
      else
        if h_18675723450541 : n ≤ 18675723450541 then
          if h_18583630473911 : n ≤ 18583630473911 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03082 n (by omega) (by omega)
          else
            if h_18629620056227 : n ≤ 18629620056227 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03083 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03084 n (by omega) (by omega)
        else
          if h_18721940938559 : n ≤ 18721940938559 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03085 n (by omega) (by omega)
          else
            if h_18768272802667 : n ≤ 18768272802667 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03086 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03087 n (by omega) (by omega)
    else
      if h_19095822247399 : n ≤ 19095822247399 then
        if h_18954749691961 : n ≤ 18954749691961 then
          if h_18861280792213 : n ≤ 18861280792213 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03088 n (by omega) (by omega)
          else
            if h_18907957485841 : n ≤ 18907957485841 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03089 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03090 n (by omega) (by omega)
        else
          if h_19001657696389 : n ≤ 19001657696389 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03091 n (by omega) (by omega)
          else
            if h_19048681785799 : n ≤ 19048681785799 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03092 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03093 n (by omega) (by omega)
      else
        if h_19237944748991 : n ≤ 19237944748991 then
          if h_19143079369237 : n ≤ 19143079369237 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03094 n (by omega) (by omega)
          else
            if h_19190453439977 : n ≤ 19190453439977 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03095 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03096 n (by omega) (by omega)
        else
          if h_19333280243297 : n ≤ 19333280243297 then
            if h_19285553586461 : n ≤ 19285553586461 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03097 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03098 n (by omega) (by omega)
          else
            if h_19381125010777 : n ≤ 19381125010777 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03099 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03100 n (by omega) (by omega)
