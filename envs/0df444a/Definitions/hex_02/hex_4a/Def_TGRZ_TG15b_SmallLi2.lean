-- Prove2me | Definitions.hex_02.hex_4a.Def_TGRZ_TG15b_SmallLi2
-- name    : TGRZ_TG15b_SmallLi2
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T09:11:18.451147+00:00
-- url     : https://prove2.me/theorems/024a5609-4c20-515c-9eee-1e8c4ad83ef4
-- title:
--   SmallLiouville chunk 35-69
-- statement:
--   SmallLiouville chunk: kernel-certified walk/chkStep boundaries 35..69 and chunk lemmas c_35..c_69.

import Definitions.hex_2e.hex_a6.Def_TGRZ_TG15b_SmallLi1
import Mathlib

/-!
# `|∑_{n ≤ k} λ(n)/n| log(k + 1) ≤ 0.99` for `1 ≤ k ≤ 10⁵`, checked by the kernel

`λ(n) = (−1)^{Ω(n)}`, with `Ω(n)` computed by trial division (`omTD`, proved correct). The kernel walks
`n = 1, …, 10⁵` keeping `P(k) = ∑_{n ≤ k, λ(n) = 1} ⌊10¹²/n⌋` and `Q(k)` (the same for `λ(n) = −1`),
so that `|10¹² ∑_{n ≤ k} λ(n)/n − (P(k) − Q(k))| ≤ k`, and checks
`100 (|P(k) − Q(k)| + k) u ≤ 99·10¹⁸` at every `k`, where `log(k + 1) < u/10⁶` on the chunk (`chkStep`).
The state `(P, Q)` is certified at the 105 chunk boundaries.
-/

open Finset ArithmeticFunction

namespace TernaryGoldbach.Prelim.SmallLiou

open TernaryGoldbach.Prelim (lam)
open TernaryGoldbach.Prelim.Small (chkStep log_lt_of_chk)

/-! ### `Ω` by trial division -/

/-- `Ω(m)` by trial division from `d` (`d = 2` or odd), or `none` when out of fuel. -/

theorem w_35 : walk 10375833 31074 5463781241090 5457577234813 1000 = some (5479680107524, 5473352142636) := by decide +kernel

theorem u_35 : chkStep 10375833 (10 ^ 6) 1 32075 = true := by decide +kernel

theorem w_36 : walk 10406534 32074 5479680107524 5473352142636 1000 = some (5494294775455, 5489438745023) := by decide +kernel

theorem u_36 : chkStep 10406534 (10 ^ 6) 1 33075 = true := by decide +kernel

theorem w_37 : walk 10436320 33074 5494294775455 5489438745023 1000 = some (5508974644352, 5504545586863) := by decide +kernel

theorem u_37 : chkStep 10436320 (10 ^ 6) 1 34075 = true := by decide +kernel

theorem w_38 : walk 10465245 34074 5508974644352 5504545586863 1000 = some (5523462350542, 5518982946937) := by decide +kernel

theorem u_38 : chkStep 10465245 (10 ^ 6) 1 35075 = true := by decide +kernel

theorem w_39 : walk 10493356 35074 5523462350542 5518982946937 1000 = some (5537149188953, 5533407981859) := by decide +kernel

theorem u_39 : chkStep 10493356 (10 ^ 6) 1 36075 = true := by decide +kernel

theorem w_40 : walk 10520699 36074 5537149188953 5533407981859 1000 = some (5550606590439, 5547293737069) := by decide +kernel

theorem u_40 : chkStep 10520699 (10 ^ 6) 1 37075 = true := by decide +kernel

theorem w_41 : walk 10547314 37074 5550606590439 5547293737069 1000 = some (5563353626046, 5561162065934) := by decide +kernel

theorem u_41 : chkStep 10547314 (10 ^ 6) 1 38075 = true := by decide +kernel

theorem w_42 : walk 10573239 38074 5563353626046 5561162065934 1000 = some (5576261895179, 5574179109898) := by decide +kernel

theorem u_42 : chkStep 10573239 (10 ^ 6) 1 39075 = true := by decide +kernel

theorem w_43 : walk 10598509 39074 5576261895179 5574179109898 1000 = some (5589066966226, 5586644179844) := by decide +kernel

theorem u_43 : chkStep 10598509 (10 ^ 6) 1 40075 = true := by decide +kernel

theorem w_44 : walk 10623156 40074 5589066966226 5586644179844 1000 = some (5601266905480, 5599091509268) := by decide +kernel

theorem u_44 : chkStep 10623156 (10 ^ 6) 1 41075 = true := by decide +kernel

theorem w_45 : walk 10647210 41074 5601266905480 5599091509268 1000 = some (5612984691368, 5611428088355) := by decide +kernel

theorem u_45 : chkStep 10647210 (10 ^ 6) 1 42075 = true := by decide +kernel

theorem w_46 : walk 10670699 42074 5612984691368 5611428088355 1000 = some (5624633972869, 5623268124579) := by decide +kernel

theorem u_46 : chkStep 10670699 (10 ^ 6) 1 43075 = true := by decide +kernel

theorem w_47 : walk 10693649 43074 5624633972869 5623268124579 1000 = some (5636730230544, 5634122075650) := by decide +kernel

theorem u_47 : chkStep 10693649 (10 ^ 6) 1 44075 = true := by decide +kernel

theorem w_48 : walk 10716084 44074 5636730230544 5634122075650 1000 = some (5647862581724, 5645425016455) := by decide +kernel

theorem u_48 : chkStep 10716084 (10 ^ 6) 1 45075 = true := by decide +kernel

theorem w_49 : walk 10738027 45074 5647862581724 5645425016455 1000 = some (5659556067996, 5655674504912) := by decide +kernel

theorem u_49 : chkStep 10738027 (10 ^ 6) 1 46075 = true := by decide +kernel

theorem w_50 : walk 10759498 46074 5659556067996 5655674504912 1000 = some (5670805679098, 5665896694822) := by decide +kernel

theorem u_50 : chkStep 10759498 (10 ^ 6) 1 47075 = true := by decide +kernel

theorem w_51 : walk 10780519 47074 5670805679098 5665896694822 1000 = some (5681379189779, 5676343621535) := by decide +kernel

theorem u_51 : chkStep 10780519 (10 ^ 6) 1 48075 = true := by decide +kernel

theorem w_52 : walk 10801106 48074 5681379189779 5676343621535 1000 = some (5691944625633, 5686365845803) := by decide +kernel

theorem u_52 : chkStep 10801106 (10 ^ 6) 1 49075 = true := by decide +kernel

theorem w_53 : walk 10821278 49074 5691944625633 5686365845803 1000 = some (5701367450486, 5697115365300) := by decide +kernel

theorem u_53 : chkStep 10821278 (10 ^ 6) 1 50075 = true := by decide +kernel

theorem w_54 : walk 10841051 50074 5701367450486 5697115365300 1000 = some (5711410204514, 5706846065421) := by decide +kernel

theorem u_54 : chkStep 10841051 (10 ^ 6) 1 51075 = true := by decide +kernel

theorem w_55 : walk 10860441 51074 5711410204514 5706846065421 1000 = some (5720720127124, 5716926176744) := by decide +kernel

theorem u_55 : chkStep 10860441 (10 ^ 6) 1 52075 = true := by decide +kernel

theorem w_56 : walk 10879462 52074 5720720127124 5716926176744 1000 = some (5729984623961, 5726682880766) := by decide +kernel

theorem u_56 : chkStep 10879462 (10 ^ 6) 1 53075 = true := by decide +kernel

theorem w_57 : walk 10898128 53074 5729984623961 5726682880766 1000 = some (5739372858950, 5735960783758) := by decide +kernel

theorem u_57 : chkStep 10898128 (10 ^ 6) 1 54075 = true := by decide +kernel

theorem w_58 : walk 10916452 54074 5739372858950 5735960783758 1000 = some (5748627751702, 5745029979237) := by decide +kernel

theorem u_58 : chkStep 10916452 (10 ^ 6) 1 55075 = true := by decide +kernel

theorem w_59 : walk 10934446 55074 5748627751702 5745029979237 1000 = some (5757553236946, 5754098843115) := by decide +kernel

theorem u_59 : chkStep 10934446 (10 ^ 6) 1 56075 = true := by decide +kernel

theorem w_60 : walk 10952122 56074 5757553236946 5754098843115 1000 = some (5765685961012, 5763642386784) := by decide +kernel

theorem u_60 : chkStep 10952122 (10 ^ 6) 1 57075 = true := by decide +kernel

theorem w_61 : walk 10969492 57074 5765685961012 5763642386784 1000 = some (5774232127020, 5772465457376) := by decide +kernel

theorem u_61 : chkStep 10969492 (10 ^ 6) 1 58075 = true := by decide +kernel

theorem w_62 : walk 10986564 58074 5774232127020 5772465457376 1000 = some (5782428140501, 5781342133566) := by decide +kernel

theorem u_62 : chkStep 10986564 (10 ^ 6) 1 59075 = true := by decide +kernel

theorem w_63 : walk 11003350 59074 5782428140501 5781342133566 1000 = some (5790869351332, 5789687021711) := by decide +kernel

theorem u_63 : chkStep 11003350 (10 ^ 6) 1 60075 = true := by decide +kernel

theorem w_64 : walk 11019859 60074 5790869351332 5789687021711 1000 = some (5799075356816, 5797989987529) := by decide +kernel

theorem u_64 : chkStep 11019859 (10 ^ 6) 1 61075 = true := by decide +kernel

theorem w_65 : walk 11036100 61074 5799075356816 5797989987529 1000 = some (5807050197565, 5806255992421) := by decide +kernel

theorem u_65 : chkStep 11036100 (10 ^ 6) 1 62075 = true := by decide +kernel

theorem w_66 : walk 11052081 62074 5807050197565 5806255992421 1000 = some (5815217535194, 5814069945116) := by decide +kernel

theorem u_66 : chkStep 11052081 (10 ^ 6) 1 63075 = true := by decide +kernel

theorem w_67 : walk 11067811 63074 5815217535194 5814069945116 1000 = some (5822971500530, 5822045880723) := by decide +kernel

theorem u_67 : chkStep 11067811 (10 ^ 6) 1 64075 = true := by decide +kernel

theorem w_68 : walk 11083297 64074 5822971500530 5822045880723 1000 = some (5831441896136, 5829061783156) := by decide +kernel

theorem u_68 : chkStep 11083297 (10 ^ 6) 1 65075 = true := by decide +kernel

theorem w_69 : walk 11098547 65074 5831441896136 5829061783156 1000 = some (5839050880724, 5836702923974) := by decide +kernel

theorem u_69 : chkStep 11098547 (10 ^ 6) 1 66075 = true := by decide +kernel

theorem c_35 : (Pt 32074 = 5479680107524 ∧ Qt 32074 = 5473352142636) ∧ ∀ k, 31074 < k → k ≤ 32074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_35 u_35 (by norm_num) c_34.1

theorem c_36 : (Pt 33074 = 5494294775455 ∧ Qt 33074 = 5489438745023) ∧ ∀ k, 32074 < k → k ≤ 33074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_36 u_36 (by norm_num) c_35.1

theorem c_37 : (Pt 34074 = 5508974644352 ∧ Qt 34074 = 5504545586863) ∧ ∀ k, 33074 < k → k ≤ 34074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_37 u_37 (by norm_num) c_36.1

theorem c_38 : (Pt 35074 = 5523462350542 ∧ Qt 35074 = 5518982946937) ∧ ∀ k, 34074 < k → k ≤ 35074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_38 u_38 (by norm_num) c_37.1

theorem c_39 : (Pt 36074 = 5537149188953 ∧ Qt 36074 = 5533407981859) ∧ ∀ k, 35074 < k → k ≤ 36074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_39 u_39 (by norm_num) c_38.1

theorem c_40 : (Pt 37074 = 5550606590439 ∧ Qt 37074 = 5547293737069) ∧ ∀ k, 36074 < k → k ≤ 37074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_40 u_40 (by norm_num) c_39.1

theorem c_41 : (Pt 38074 = 5563353626046 ∧ Qt 38074 = 5561162065934) ∧ ∀ k, 37074 < k → k ≤ 38074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_41 u_41 (by norm_num) c_40.1

theorem c_42 : (Pt 39074 = 5576261895179 ∧ Qt 39074 = 5574179109898) ∧ ∀ k, 38074 < k → k ≤ 39074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_42 u_42 (by norm_num) c_41.1

theorem c_43 : (Pt 40074 = 5589066966226 ∧ Qt 40074 = 5586644179844) ∧ ∀ k, 39074 < k → k ≤ 40074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_43 u_43 (by norm_num) c_42.1

theorem c_44 : (Pt 41074 = 5601266905480 ∧ Qt 41074 = 5599091509268) ∧ ∀ k, 40074 < k → k ≤ 41074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_44 u_44 (by norm_num) c_43.1

theorem c_45 : (Pt 42074 = 5612984691368 ∧ Qt 42074 = 5611428088355) ∧ ∀ k, 41074 < k → k ≤ 42074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_45 u_45 (by norm_num) c_44.1

theorem c_46 : (Pt 43074 = 5624633972869 ∧ Qt 43074 = 5623268124579) ∧ ∀ k, 42074 < k → k ≤ 43074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_46 u_46 (by norm_num) c_45.1

theorem c_47 : (Pt 44074 = 5636730230544 ∧ Qt 44074 = 5634122075650) ∧ ∀ k, 43074 < k → k ≤ 44074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_47 u_47 (by norm_num) c_46.1

theorem c_48 : (Pt 45074 = 5647862581724 ∧ Qt 45074 = 5645425016455) ∧ ∀ k, 44074 < k → k ≤ 45074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_48 u_48 (by norm_num) c_47.1

theorem c_49 : (Pt 46074 = 5659556067996 ∧ Qt 46074 = 5655674504912) ∧ ∀ k, 45074 < k → k ≤ 46074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_49 u_49 (by norm_num) c_48.1

theorem c_50 : (Pt 47074 = 5670805679098 ∧ Qt 47074 = 5665896694822) ∧ ∀ k, 46074 < k → k ≤ 47074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_50 u_50 (by norm_num) c_49.1

theorem c_51 : (Pt 48074 = 5681379189779 ∧ Qt 48074 = 5676343621535) ∧ ∀ k, 47074 < k → k ≤ 48074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_51 u_51 (by norm_num) c_50.1

theorem c_52 : (Pt 49074 = 5691944625633 ∧ Qt 49074 = 5686365845803) ∧ ∀ k, 48074 < k → k ≤ 49074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_52 u_52 (by norm_num) c_51.1

theorem c_53 : (Pt 50074 = 5701367450486 ∧ Qt 50074 = 5697115365300) ∧ ∀ k, 49074 < k → k ≤ 50074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_53 u_53 (by norm_num) c_52.1

theorem c_54 : (Pt 51074 = 5711410204514 ∧ Qt 51074 = 5706846065421) ∧ ∀ k, 50074 < k → k ≤ 51074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_54 u_54 (by norm_num) c_53.1

theorem c_55 : (Pt 52074 = 5720720127124 ∧ Qt 52074 = 5716926176744) ∧ ∀ k, 51074 < k → k ≤ 52074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_55 u_55 (by norm_num) c_54.1

theorem c_56 : (Pt 53074 = 5729984623961 ∧ Qt 53074 = 5726682880766) ∧ ∀ k, 52074 < k → k ≤ 53074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_56 u_56 (by norm_num) c_55.1

theorem c_57 : (Pt 54074 = 5739372858950 ∧ Qt 54074 = 5735960783758) ∧ ∀ k, 53074 < k → k ≤ 54074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_57 u_57 (by norm_num) c_56.1

theorem c_58 : (Pt 55074 = 5748627751702 ∧ Qt 55074 = 5745029979237) ∧ ∀ k, 54074 < k → k ≤ 55074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_58 u_58 (by norm_num) c_57.1

theorem c_59 : (Pt 56074 = 5757553236946 ∧ Qt 56074 = 5754098843115) ∧ ∀ k, 55074 < k → k ≤ 56074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_59 u_59 (by norm_num) c_58.1

theorem c_60 : (Pt 57074 = 5765685961012 ∧ Qt 57074 = 5763642386784) ∧ ∀ k, 56074 < k → k ≤ 57074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_60 u_60 (by norm_num) c_59.1

theorem c_61 : (Pt 58074 = 5774232127020 ∧ Qt 58074 = 5772465457376) ∧ ∀ k, 57074 < k → k ≤ 58074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_61 u_61 (by norm_num) c_60.1

theorem c_62 : (Pt 59074 = 5782428140501 ∧ Qt 59074 = 5781342133566) ∧ ∀ k, 58074 < k → k ≤ 59074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_62 u_62 (by norm_num) c_61.1

theorem c_63 : (Pt 60074 = 5790869351332 ∧ Qt 60074 = 5789687021711) ∧ ∀ k, 59074 < k → k ≤ 60074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_63 u_63 (by norm_num) c_62.1

theorem c_64 : (Pt 61074 = 5799075356816 ∧ Qt 61074 = 5797989987529) ∧ ∀ k, 60074 < k → k ≤ 61074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_64 u_64 (by norm_num) c_63.1

theorem c_65 : (Pt 62074 = 5807050197565 ∧ Qt 62074 = 5806255992421) ∧ ∀ k, 61074 < k → k ≤ 62074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_65 u_65 (by norm_num) c_64.1

theorem c_66 : (Pt 63074 = 5815217535194 ∧ Qt 63074 = 5814069945116) ∧ ∀ k, 62074 < k → k ≤ 63074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_66 u_66 (by norm_num) c_65.1

theorem c_67 : (Pt 64074 = 5822971500530 ∧ Qt 64074 = 5822045880723) ∧ ∀ k, 63074 < k → k ≤ 64074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_67 u_67 (by norm_num) c_66.1

theorem c_68 : (Pt 65074 = 5831441896136 ∧ Qt 65074 = 5829061783156) ∧ ∀ k, 64074 < k → k ≤ 65074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_68 u_68 (by norm_num) c_67.1

theorem c_69 : (Pt 66074 = 5839050880724 ∧ Qt 66074 = 5836702923974) ∧ ∀ k, 65074 < k → k ≤ 66074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_69 u_69 (by norm_num) c_68.1


