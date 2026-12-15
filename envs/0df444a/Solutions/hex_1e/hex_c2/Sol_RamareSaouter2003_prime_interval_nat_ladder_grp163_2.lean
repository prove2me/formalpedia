-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp163
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:00.701654+00:00
-- url     : https://prove2.me/submissions/b05ab0e2-cf43-4c61-ba75-32c2d29872be

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_e5.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08081
import Theorems.hex_5d.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08082
import Theorems.hex_d4.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08083
import Theorems.hex_52.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08084
import Theorems.hex_64.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08085
import Theorems.hex_91.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08086
import Theorems.hex_28.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08087
import Theorems.hex_f8.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08088
import Theorems.hex_43.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08089
import Theorems.hex_89.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08090
import Theorems.hex_a7.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08091
import Theorems.hex_77.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08092
import Theorems.hex_f1.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08093
import Theorems.hex_17.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08094
import Theorems.hex_f7.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08095
import Theorems.hex_b7.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08096
import Theorems.hex_92.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08097
import Theorems.hex_92.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08098
import Theorems.hex_f4.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08099
import Theorems.hex_7b.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08100
import Theorems.hex_a5.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08101
import Theorems.hex_b3.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08102
import Theorems.hex_5f.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08103
import Theorems.hex_f7.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08104
import Theorems.hex_e9.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08105
import Theorems.hex_82.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08106
import Theorems.hex_17.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08107
import Theorems.hex_a6.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08108
import Theorems.hex_56.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08109
import Theorems.hex_32.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08110
import Theorems.hex_3b.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08111
import Theorems.hex_7d.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08112
import Theorems.hex_e4.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08113
import Theorems.hex_bb.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08114
import Theorems.hex_9c.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08115
import Theorems.hex_6d.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08116
import Theorems.hex_1c.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08117
import Theorems.hex_ce.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08118
import Theorems.hex_4c.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08119
import Theorems.hex_fa.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08120
import Theorems.hex_86.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08121
import Theorems.hex_ab.hex_a4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08122
import Theorems.hex_8e.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08123
import Theorems.hex_f2.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08124
import Theorems.hex_a8.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08125
import Theorems.hex_4a.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08126
import Theorems.hex_c8.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08127
import Theorems.hex_28.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08128
import Theorems.hex_0d.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08129

theorem solution (n : Nat)
    (hn : 18775057895451734561 < n) (hupper : n <= 21161333045580742687) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_19908196464981721081 : n ≤ 19908196464981721081 then
    if h_19333326822782007677 : n ≤ 19333326822782007677 then
      if h_19052147378853985679 : n ≤ 19052147378853985679 then
        if h_18913095089184044599 : n ≤ 18913095089184044599 then
          if h_18820958130482208907 : n ≤ 18820958130482208907 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08081 n (by omega) (by omega)
          else
            if h_18866970141263208539 : n ≤ 18866970141263208539 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08082 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08083 n (by omega) (by omega)
        else
          if h_18959332789237009159 : n ≤ 18959332789237009159 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08084 n (by omega) (by omega)
          else
            if h_19005683588241207313 : n ≤ 19005683588241207313 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08085 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08086 n (by omega) (by omega)
      else
        if h_19192221974047128581 : n ≤ 19192221974047128581 then
          if h_19098725093069084563 : n ≤ 19098725093069084563 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08087 n (by omega) (by omega)
          else
            if h_19145416257832640681 : n ≤ 19145416257832640681 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08088 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08089 n (by omega) (by omega)
        else
          if h_19239142136050933897 : n ≤ 19239142136050933897 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08090 n (by omega) (by omega)
          else
            if h_19286176996967547851 : n ≤ 19286176996967547851 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08091 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08092 n (by omega) (by omega)
    else
      if h_19618656264385732231 : n ≤ 19618656264385732231 then
        if h_19475469053840046497 : n ≤ 19475469053840046497 then
          if h_19380592014423454669 : n ≤ 19380592014423454669 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08093 n (by omega) (by omega)
          else
            if h_19427972625769847999 : n ≤ 19427972625769847999 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08094 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08095 n (by omega) (by omega)
        else
          if h_19523081660931053659 : n ≤ 19523081660931053659 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08096 n (by omega) (by omega)
          else
            if h_19570810641821899091 : n ≤ 19570810641821899091 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08097 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08098 n (by omega) (by omega)
      else
        if h_19762895832041340943 : n ≤ 19762895832041340943 then
          if h_19666618553342051789 : n ≤ 19666618553342051789 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08099 n (by omega) (by omega)
          else
            if h_19714698364651077257 : n ≤ 19714698364651077257 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08100 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08101 n (by omega) (by omega)
        else
          if h_19811211126812544247 : n ≤ 19811211126812544247 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08102 n (by omega) (by omega)
          else
            if h_19859644589391712657 : n ≤ 19859644589391712657 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08103 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08104 n (by omega) (by omega)
  else
    if h_20500159356730455377 : n ≤ 20500159356730455377 then
      if h_20202009858562499431 : n ≤ 20202009858562499431 then
        if h_20054564902125270739 : n ≤ 20054564902125270739 then
          if h_19956866807941220207 : n ≤ 19956866807941220207 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08105 n (by omega) (by omega)
          else
            if h_20005656112839985043 : n ≤ 20005656112839985043 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08106 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08107 n (by omega) (by omega)
        else
          if h_20103593305727962651 : n ≤ 20103593305727962651 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08108 n (by omega) (by omega)
          else
            if h_20152741542781452617 : n ≤ 20152741542781452617 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08109 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08110 n (by omega) (by omega)
      else
        if h_20350538680026897061 : n ≤ 20350538680026897061 then
          if h_20251398637915821913 : n ≤ 20251398637915821913 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08111 n (by omega) (by omega)
          else
            if h_20300908062602600677 : n ≤ 20300908062602600677 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08112 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08113 n (by omega) (by omega)
        else
          if h_20400290422580983769 : n ≤ 20400290422580983769 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08114 n (by omega) (by omega)
          else
            if h_20450163819679283149 : n ≤ 20450163819679283149 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08115 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08116 n (by omega) (by omega)
    else
      if h_20802709806618792907 : n ≤ 20802709806618792907 then
        if h_20650880408147432291 : n ≤ 20650880408147432291 then
          if h_20550276950302211309 : n ≤ 20550276950302211309 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08117 n (by omega) (by omega)
          else
            if h_20600517249577703989 : n ≤ 20600517249577703989 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08118 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08119 n (by omega) (by omega)
        else
          if h_20701366676882600609 : n ≤ 20701366676882600609 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08120 n (by omega) (by omega)
          else
            if h_20751976373731321853 : n ≤ 20751976373731321853 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08121 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08122 n (by omega) (by omega)
      else
        if h_20955655284235904429 : n ≤ 20955655284235904429 then
          if h_20853567183749544679 : n ≤ 20853567183749544679 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08123 n (by omega) (by omega)
          else
            if h_20904549007018335287 : n ≤ 20904549007018335287 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08124 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08125 n (by omega) (by omega)
        else
          if h_21058243287586650287 : n ≤ 21058243287586650287 then
            if h_21006886656155514547 : n ≤ 21006886656155514547 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08126 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08127 n (by omega) (by omega)
          else
            if h_21109725463711811519 : n ≤ 21109725463711811519 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08128 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08129 n (by omega) (by omega)
