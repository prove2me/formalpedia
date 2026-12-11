-- Prove2me | Definitions.hex_76.hex_68.Def_TGRZ_TG15b_LioKernel3
-- name    : TGRZ_TG15b_LioKernel3
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T09:58:31.851956+00:00
-- url     : https://prove2.me/theorems/76681e65-9427-5559-aa69-0444caded7dd
-- title:
--   SmallLiouville closing chain c_78..c_103 and liouville_kernel
-- statement:
--   Closing chain of the kernel-certified Liouville grid: chunk lemmas c_78..c_103 from the parallel grid certificates and liouville_kernel, bounding |sum_{n<=k} lam(n)/n| log(k+1) <= 0.99 for 1 <= k <= 1e5.

import Definitions.hex_b5.hex_3f.Def_TGRZ_TG15b_SmallLi3
import Definitions.hex_4c.hex_53.Def_TGRZ_TG15b_Grid1
import Definitions.hex_69.hex_77.Def_TGRZ_TG15b_Grid2
import Definitions.hex_1d.hex_a0.Def_TGRZ_TG15b_Grid3
import Definitions.hex_fc.hex_e8.Def_TGRZ_TG15b_Grid4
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

theorem c_78 : (Pt 75074 = 5903186204361 ∧ Qt 75074 = 5900265656405) ∧ ∀ k, 74074 < k → k ≤ 75074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_78 u_78 (by norm_num) c_77.1

theorem c_79 : (Pt 76074 = 5909962036890 ∧ Qt 76074 = 5906721992846) ∧ ∀ k, 75074 < k → k ≤ 76074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_79 u_79 (by norm_num) c_78.1

theorem c_80 : (Pt 77074 = 5916779829389 ∧ Qt 77074 = 5912963563115) ∧ ∀ k, 76074 < k → k ≤ 77074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_80 u_80 (by norm_num) c_79.1

theorem c_81 : (Pt 78074 = 5923084697016 ∧ Qt 78074 = 5919549707470) ∧ ∀ k, 77074 < k → k ≤ 78074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_81 u_81 (by norm_num) c_80.1

theorem c_82 : (Pt 79074 = 5929677576686 ∧ Qt 79074 = 5925683774319) ∧ ∀ k, 78074 < k → k ≤ 79074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_82 u_82 (by norm_num) c_81.1

theorem c_83 : (Pt 80074 = 5935521257715 ∧ Qt 80074 = 5932407098070) ∧ ∀ k, 79074 < k → k ≤ 80074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_83 u_83 (by norm_num) c_82.1

theorem c_84 : (Pt 81074 = 5941640684728 ∧ Qt 81074 = 5938698704270) ∧ ∀ k, 80074 < k → k ≤ 81074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_84 u_84 (by norm_num) c_83.1

theorem c_85 : (Pt 82074 = 5947659991327 ∧ Qt 82074 = 5944938283513) ∧ ∀ k, 81074 < k → k ≤ 82074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_85 u_85 (by norm_num) c_84.1

theorem c_86 : (Pt 83074 = 5953581754962 ∧ Qt 83074 = 5951126943574) ∧ ∀ k, 82074 < k → k ≤ 83074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_86 u_86 (by norm_num) c_85.1

theorem c_87 : (Pt 84074 = 5959815687487 ∧ Qt 84074 = 5956858525534) ∧ ∀ k, 83074 < k → k ≤ 84074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_87 u_87 (by norm_num) c_86.1

theorem c_88 : (Pt 85074 = 5965869140879 ∧ Qt 85074 = 5962629104324) ∧ ∀ k, 84074 < k → k ≤ 85074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_88 u_88 (by norm_num) c_87.1

theorem c_89 : (Pt 86074 = 5971746416184 ∧ Qt 86074 = 5968437685630) ∧ ∀ k, 85074 < k → k ≤ 86074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_89 u_89 (by norm_num) c_88.1

theorem c_90 : (Pt 87074 = 5977255519983 ∧ Qt 87074 = 5974479455076) ∧ ∀ k, 86074 < k → k ≤ 87074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_90 u_90 (by norm_num) c_89.1

theorem c_91 : (Pt 88074 = 5982827797396 ∧ Qt 88074 = 5980326150329) ∧ ∀ k, 87074 < k → k ≤ 88074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_91 u_91 (by norm_num) c_90.1

theorem c_92 : (Pt 89074 = 5988314702858 ∧ Qt 89074 = 5986129295383) ∧ ∀ k, 88074 < k → k ≤ 89074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_92 u_92 (by norm_num) c_91.1

theorem c_93 : (Pt 90074 = 5993941043243 ∧ Qt 90074 = 5991666961955) ∧ ∀ k, 89074 < k → k ≤ 90074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_93 u_93 (by norm_num) c_92.1

theorem c_94 : (Pt 91074 = 5999527634157 ∧ Qt 91074 = 5997121117787) ∧ ∀ k, 90074 < k → k ≤ 91074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_94 u_94 (by norm_num) c_93.1

theorem c_95 : (Pt 92074 = 6004638452077 ∧ Qt 92074 = 6002930478434) ∧ ∀ k, 91074 < k → k ≤ 92074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_95 u_95 (by norm_num) c_94.1

theorem c_96 : (Pt 93074 = 6009877385589 ∧ Qt 93074 = 6008493760183) ∧ ∀ k, 92074 < k → k ≤ 93074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_96 u_96 (by norm_num) c_95.1

theorem c_97 : (Pt 94074 = 6015060107078 ∧ Qt 94074 = 6013997812007) ∧ ∀ k, 93074 < k → k ≤ 94074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_97 u_97 (by norm_num) c_96.1

theorem c_98 : (Pt 95074 = 6020219702028 ∧ Qt 95074 = 6019411989793) ∧ ∀ k, 94074 < k → k ≤ 95074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_98 u_98 (by norm_num) c_97.1

theorem c_99 : (Pt 96074 = 6025273064415 ∧ Qt 96074 = 6024821764304) ∧ ∀ k, 95074 < k → k ≤ 96074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_99 u_99 (by norm_num) c_98.1

theorem c_100 : (Pt 97074 = 6030377601779 ∧ Qt 97074 = 6030072019208) ∧ ∀ k, 96074 < k → k ≤ 97074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_100 u_100 (by norm_num) c_99.1

theorem c_101 : (Pt 98074 = 6035748635692 ∧ Qt 98074 = 6034949653808) ∧ ∀ k, 97074 < k → k ≤ 98074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_101 u_101 (by norm_num) c_100.1

theorem c_102 : (Pt 99074 = 6040992946174 ∧ Qt 99074 = 6039850041265) ∧ ∀ k, 98074 < k → k ≤ 99074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_102 u_102 (by norm_num) c_101.1

theorem c_103 : (Pt 100000 = 6045774596579 ∧ Qt 100000 = 6044371484002) ∧ ∀ k, 99074 < k → k ≤ 100000 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_103 u_103 (by norm_num) c_102.1

/-- **`|∑_{n ≤ k} λ(n)/n| log(k + 1) ≤ 0.99` for `1 ≤ k ≤ 10⁵`** (kernel-checked). -/

theorem liouville_kernel (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 10 ^ 5) :
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 := by
  by_cases h0 : k ≤ 1
  · exact c_0.2 k (by omega) h0
  by_cases h1 : k ≤ 6
  · exact c_1.2 k (by omega) h1
  by_cases h2 : k ≤ 19
  · exact c_2.2 k (by omega) h2
  by_cases h3 : k ≤ 74
  · exact c_3.2 k (by omega) h3
  by_cases h4 : k ≤ 1074
  · exact c_4.2 k (by omega) h4
  by_cases h5 : k ≤ 2074
  · exact c_5.2 k (by omega) h5
  by_cases h6 : k ≤ 3074
  · exact c_6.2 k (by omega) h6
  by_cases h7 : k ≤ 4074
  · exact c_7.2 k (by omega) h7
  by_cases h8 : k ≤ 5074
  · exact c_8.2 k (by omega) h8
  by_cases h9 : k ≤ 6074
  · exact c_9.2 k (by omega) h9
  by_cases h10 : k ≤ 7074
  · exact c_10.2 k (by omega) h10
  by_cases h11 : k ≤ 8074
  · exact c_11.2 k (by omega) h11
  by_cases h12 : k ≤ 9074
  · exact c_12.2 k (by omega) h12
  by_cases h13 : k ≤ 10074
  · exact c_13.2 k (by omega) h13
  by_cases h14 : k ≤ 11074
  · exact c_14.2 k (by omega) h14
  by_cases h15 : k ≤ 12074
  · exact c_15.2 k (by omega) h15
  by_cases h16 : k ≤ 13074
  · exact c_16.2 k (by omega) h16
  by_cases h17 : k ≤ 14074
  · exact c_17.2 k (by omega) h17
  by_cases h18 : k ≤ 15074
  · exact c_18.2 k (by omega) h18
  by_cases h19 : k ≤ 16074
  · exact c_19.2 k (by omega) h19
  by_cases h20 : k ≤ 17074
  · exact c_20.2 k (by omega) h20
  by_cases h21 : k ≤ 18074
  · exact c_21.2 k (by omega) h21
  by_cases h22 : k ≤ 19074
  · exact c_22.2 k (by omega) h22
  by_cases h23 : k ≤ 20074
  · exact c_23.2 k (by omega) h23
  by_cases h24 : k ≤ 21074
  · exact c_24.2 k (by omega) h24
  by_cases h25 : k ≤ 22074
  · exact c_25.2 k (by omega) h25
  by_cases h26 : k ≤ 23074
  · exact c_26.2 k (by omega) h26
  by_cases h27 : k ≤ 24074
  · exact c_27.2 k (by omega) h27
  by_cases h28 : k ≤ 25074
  · exact c_28.2 k (by omega) h28
  by_cases h29 : k ≤ 26074
  · exact c_29.2 k (by omega) h29
  by_cases h30 : k ≤ 27074
  · exact c_30.2 k (by omega) h30
  by_cases h31 : k ≤ 28074
  · exact c_31.2 k (by omega) h31
  by_cases h32 : k ≤ 29074
  · exact c_32.2 k (by omega) h32
  by_cases h33 : k ≤ 30074
  · exact c_33.2 k (by omega) h33
  by_cases h34 : k ≤ 31074
  · exact c_34.2 k (by omega) h34
  by_cases h35 : k ≤ 32074
  · exact c_35.2 k (by omega) h35
  by_cases h36 : k ≤ 33074
  · exact c_36.2 k (by omega) h36
  by_cases h37 : k ≤ 34074
  · exact c_37.2 k (by omega) h37
  by_cases h38 : k ≤ 35074
  · exact c_38.2 k (by omega) h38
  by_cases h39 : k ≤ 36074
  · exact c_39.2 k (by omega) h39
  by_cases h40 : k ≤ 37074
  · exact c_40.2 k (by omega) h40
  by_cases h41 : k ≤ 38074
  · exact c_41.2 k (by omega) h41
  by_cases h42 : k ≤ 39074
  · exact c_42.2 k (by omega) h42
  by_cases h43 : k ≤ 40074
  · exact c_43.2 k (by omega) h43
  by_cases h44 : k ≤ 41074
  · exact c_44.2 k (by omega) h44
  by_cases h45 : k ≤ 42074
  · exact c_45.2 k (by omega) h45
  by_cases h46 : k ≤ 43074
  · exact c_46.2 k (by omega) h46
  by_cases h47 : k ≤ 44074
  · exact c_47.2 k (by omega) h47
  by_cases h48 : k ≤ 45074
  · exact c_48.2 k (by omega) h48
  by_cases h49 : k ≤ 46074
  · exact c_49.2 k (by omega) h49
  by_cases h50 : k ≤ 47074
  · exact c_50.2 k (by omega) h50
  by_cases h51 : k ≤ 48074
  · exact c_51.2 k (by omega) h51
  by_cases h52 : k ≤ 49074
  · exact c_52.2 k (by omega) h52
  by_cases h53 : k ≤ 50074
  · exact c_53.2 k (by omega) h53
  by_cases h54 : k ≤ 51074
  · exact c_54.2 k (by omega) h54
  by_cases h55 : k ≤ 52074
  · exact c_55.2 k (by omega) h55
  by_cases h56 : k ≤ 53074
  · exact c_56.2 k (by omega) h56
  by_cases h57 : k ≤ 54074
  · exact c_57.2 k (by omega) h57
  by_cases h58 : k ≤ 55074
  · exact c_58.2 k (by omega) h58
  by_cases h59 : k ≤ 56074
  · exact c_59.2 k (by omega) h59
  by_cases h60 : k ≤ 57074
  · exact c_60.2 k (by omega) h60
  by_cases h61 : k ≤ 58074
  · exact c_61.2 k (by omega) h61
  by_cases h62 : k ≤ 59074
  · exact c_62.2 k (by omega) h62
  by_cases h63 : k ≤ 60074
  · exact c_63.2 k (by omega) h63
  by_cases h64 : k ≤ 61074
  · exact c_64.2 k (by omega) h64
  by_cases h65 : k ≤ 62074
  · exact c_65.2 k (by omega) h65
  by_cases h66 : k ≤ 63074
  · exact c_66.2 k (by omega) h66
  by_cases h67 : k ≤ 64074
  · exact c_67.2 k (by omega) h67
  by_cases h68 : k ≤ 65074
  · exact c_68.2 k (by omega) h68
  by_cases h69 : k ≤ 66074
  · exact c_69.2 k (by omega) h69
  by_cases h70 : k ≤ 67074
  · exact c_70.2 k (by omega) h70
  by_cases h71 : k ≤ 68074
  · exact c_71.2 k (by omega) h71
  by_cases h72 : k ≤ 69074
  · exact c_72.2 k (by omega) h72
  by_cases h73 : k ≤ 70074
  · exact c_73.2 k (by omega) h73
  by_cases h74 : k ≤ 71074
  · exact c_74.2 k (by omega) h74
  by_cases h75 : k ≤ 72074
  · exact c_75.2 k (by omega) h75
  by_cases h76 : k ≤ 73074
  · exact c_76.2 k (by omega) h76
  by_cases h77 : k ≤ 74074
  · exact c_77.2 k (by omega) h77
  by_cases h78 : k ≤ 75074
  · exact c_78.2 k (by omega) h78
  by_cases h79 : k ≤ 76074
  · exact c_79.2 k (by omega) h79
  by_cases h80 : k ≤ 77074
  · exact c_80.2 k (by omega) h80
  by_cases h81 : k ≤ 78074
  · exact c_81.2 k (by omega) h81
  by_cases h82 : k ≤ 79074
  · exact c_82.2 k (by omega) h82
  by_cases h83 : k ≤ 80074
  · exact c_83.2 k (by omega) h83
  by_cases h84 : k ≤ 81074
  · exact c_84.2 k (by omega) h84
  by_cases h85 : k ≤ 82074
  · exact c_85.2 k (by omega) h85
  by_cases h86 : k ≤ 83074
  · exact c_86.2 k (by omega) h86
  by_cases h87 : k ≤ 84074
  · exact c_87.2 k (by omega) h87
  by_cases h88 : k ≤ 85074
  · exact c_88.2 k (by omega) h88
  by_cases h89 : k ≤ 86074
  · exact c_89.2 k (by omega) h89
  by_cases h90 : k ≤ 87074
  · exact c_90.2 k (by omega) h90
  by_cases h91 : k ≤ 88074
  · exact c_91.2 k (by omega) h91
  by_cases h92 : k ≤ 89074
  · exact c_92.2 k (by omega) h92
  by_cases h93 : k ≤ 90074
  · exact c_93.2 k (by omega) h93
  by_cases h94 : k ≤ 91074
  · exact c_94.2 k (by omega) h94
  by_cases h95 : k ≤ 92074
  · exact c_95.2 k (by omega) h95
  by_cases h96 : k ≤ 93074
  · exact c_96.2 k (by omega) h96
  by_cases h97 : k ≤ 94074
  · exact c_97.2 k (by omega) h97
  by_cases h98 : k ≤ 95074
  · exact c_98.2 k (by omega) h98
  by_cases h99 : k ≤ 96074
  · exact c_99.2 k (by omega) h99
  by_cases h100 : k ≤ 97074
  · exact c_100.2 k (by omega) h100
  by_cases h101 : k ≤ 98074
  · exact c_101.2 k (by omega) h101
  by_cases h102 : k ≤ 99074
  · exact c_102.2 k (by omega) h102
  exact c_103.2 k (by omega) (by omega)

end TernaryGoldbach.Prelim.SmallLiou


