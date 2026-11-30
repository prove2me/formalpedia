-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p017
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T01:13:42.283911+00:00
-- url     : https://prove2.me/submissions/adf68d3e-b0ae-4a26-b264-e27316b8ada0

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Theorems.hex_52.hex_84.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_chart_weaken_parameters
import Theorems.hex_8f.hex_63.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p016_b000
import Theorems.hex_b4.hex_b8.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p017_b001
import Theorems.hex_fe.hex_d2.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p017_b002
import Theorems.hex_4f.hex_e9.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p017_b003
import Theorems.hex_b8.hex_b1.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p017_b004
import Theorems.hex_0d.hex_42.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p016_b006
import Theorems.hex_58.hex_88.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p017_b006
import Theorems.hex_24.hex_1c.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p017_b007
import Theorems.hex_ef.hex_e8.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p016_b009
import Theorems.hex_73.hex_c6.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p016_b010
import Theorems.hex_ba.hex_a7.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p016_b011
import Theorems.hex_98.hex_0a.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p017_b011
import Theorems.hex_e2.hex_07.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p016_b013
import Theorems.hex_74.hex_2b.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p016_b014
import Theorems.hex_23.hex_5c.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p016_b015
import Theorems.hex_60.hex_da.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p016_b016
import Theorems.hex_b6.hex_e1.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p016_b017
import Theorems.hex_e6.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p016_b018
import Theorems.hex_6c.hex_4a.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p016_b019
import Theorems.hex_fc.hex_60.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p017_b019
import Theorems.hex_ae.hex_e8.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p016_b021
import Theorems.hex_31.hex_f3.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p016_b022
import Theorems.hex_09.hex_b1.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p017_b022
import Theorems.hex_f1.hex_2e.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p017_b023
import Theorems.hex_15.hex_8b.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p017_b024
import Theorems.hex_5f.hex_e1.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p017_b025
import Theorems.hex_a7.hex_87.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p017_b026
import Theorems.hex_10.hex_87.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p017_b027
import Theorems.hex_47.hex_d0.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p017_b028
import Theorems.hex_08.hex_66.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p017_b029
import Theorems.hex_27.hex_7d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p017_b030
import Theorems.hex_50.hex_1e.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p017_b031
import Theorems.hex_57.hex_4b.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p017_b032
import Theorems.hex_28.hex_d0.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p017_b033
import Theorems.hex_ba.hex_af.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p017_b034
import Theorems.hex_42.hex_39.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p017_b035
import Theorems.hex_d2.hex_03.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p017_b036
import Theorems.hex_ad.hex_90.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p017_b037
import Theorems.hex_15.hex_c9.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p017_positive63
import Theorems.hex_c8.hex_fa.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p017_positive87
import Theorems.hex_1c.hex_c1.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive_of_cases
import Theorems.hex_90.hex_13.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio_of_cases
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_distinct_p017 (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ)) :
    (∀ X orders signs, OrderedChart p (89931/50000 : ℝ) (34473/20000 : ℝ) (19897/25000 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (89931/50000 : ℝ) (34473/20000 : ℝ) (19897/25000 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  have hex : ∀ c : Fin 88, c ≠ 63 → c ≠ 87 → ∀ X, OrderedChart p (89931/50000 : ℝ) (34473/20000 : ℝ) (19897/25000 : ℝ) X (distinctOrders c) (distinctSigns c) → False := by
    intro c hn63 hn87 X hX
    by_cases hb0 : c.val < 3
    · exact wide_coarse_distinct_p016_b000 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb1 : c.val < 6
    · exact wide_coarse_distinct_p017_b001 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb2 : c.val < 8
    · exact wide_coarse_distinct_p017_b002 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb3 : c.val < 10
    · exact wide_coarse_distinct_p017_b003 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb4 : c.val < 13
    · exact wide_coarse_distinct_p017_b004 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb5 : c.val < 15
    · exact wide_coarse_distinct_p016_b006 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb6 : c.val < 17
    · exact wide_coarse_distinct_p017_b006 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb7 : c.val < 19
    · exact wide_coarse_distinct_p017_b007 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb8 : c.val < 21
    · exact wide_coarse_distinct_p016_b009 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb9 : c.val < 22
    · exact wide_coarse_distinct_p016_b010 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb10 : c.val < 25
    · exact wide_coarse_distinct_p016_b011 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb11 : c.val < 27
    · exact wide_coarse_distinct_p017_b011 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb12 : c.val < 29
    · exact wide_coarse_distinct_p016_b013 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb13 : c.val < 30
    · exact wide_coarse_distinct_p016_b014 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb14 : c.val < 33
    · exact wide_coarse_distinct_p016_b015 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb15 : c.val < 37
    · exact wide_coarse_distinct_p016_b016 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb16 : c.val < 38
    · exact wide_coarse_distinct_p016_b017 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb17 : c.val < 39
    · exact wide_coarse_distinct_p016_b018 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb18 : c.val < 41
    · exact wide_coarse_distinct_p016_b019 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb19 : c.val < 44
    · exact wide_coarse_distinct_p017_b019 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb20 : c.val < 46
    · exact wide_coarse_distinct_p016_b021 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb21 : c.val < 47
    · exact wide_coarse_distinct_p016_b022 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb22 : c.val < 48
    · exact wide_coarse_distinct_p017_b022 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb23 : c.val < 49
    · exact wide_coarse_distinct_p017_b023 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb24 : c.val < 51
    · exact coarse_distinct_p017_b024 p hpa hpb c (by omega) hb24 hn63 hn87 X hX
    by_cases hb25 : c.val < 56
    · exact coarse_distinct_p017_b025 p hpa hpb c (by omega) hb25 hn63 hn87 X hX
    by_cases hb26 : c.val < 58
    · exact coarse_distinct_p017_b026 p hpa hpb c (by omega) hb26 hn63 hn87 X hX
    by_cases hb27 : c.val < 65
    · exact coarse_distinct_p017_b027 p hpa hpb c (by omega) hb27 hn63 hn87 X hX
    by_cases hb28 : c.val < 68
    · exact coarse_distinct_p017_b028 p hpa hpb c (by omega) hb28 hn63 hn87 X hX
    by_cases hb29 : c.val < 70
    · exact coarse_distinct_p017_b029 p hpa hpb c (by omega) hb29 hn63 hn87 X hX
    by_cases hb30 : c.val < 72
    · exact coarse_distinct_p017_b030 p hpa hpb c (by omega) hb30 hn63 hn87 X hX
    by_cases hb31 : c.val < 75
    · exact coarse_distinct_p017_b031 p hpa hpb c (by omega) hb31 hn63 hn87 X hX
    by_cases hb32 : c.val < 76
    · exact coarse_distinct_p017_b032 p hpa hpb c (by omega) hb32 hn63 hn87 X hX
    by_cases hb33 : c.val < 78
    · exact coarse_distinct_p017_b033 p hpa hpb c (by omega) hb33 hn63 hn87 X hX
    by_cases hb34 : c.val < 81
    · exact coarse_distinct_p017_b034 p hpa hpb c (by omega) hb34 hn63 hn87 X hX
    by_cases hb35 : c.val < 82
    · exact coarse_distinct_p017_b035 p hpa hpb c (by omega) hb35 hn63 hn87 X hX
    by_cases hb36 : c.val < 85
    · exact coarse_distinct_p017_b036 p hpa hpb c (by omega) hb36 hn63 hn87 X hX
    exact coarse_distinct_p017_b037 p hpa hpb c (by omega) (by omega) hn63 hn87 X hX
  have hp : ∀ c : Fin 88, c=63 ∨ c=87 → ∀ X,
      OrderedChart p (89931/50000 : ℝ) (34473/20000 : ℝ) (19897/25000 : ℝ) X (distinctOrders c) (fun _ _ => true) →
      ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by
    intro c hc
    rcases hc with rfl|rfl
    · exact coarse_distinct_p017_positive63 p hpa hpb
    · exact coarse_distinct_p017_positive87 p hpa hpb
  exact ⟨distinct_chart_positive_of_cases p (89931/50000 : ℝ) (34473/20000 : ℝ) (19897/25000 : ℝ) hex,
    positive_chart_ratio_of_cases p (89931/50000 : ℝ) (34473/20000 : ℝ) (19897/25000 : ℝ) hp⟩

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ)) :
    (∀ X orders signs, OrderedChart p (89931/50000 : ℝ) (34473/20000 : ℝ) (19897/25000 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (89931/50000 : ℝ) (34473/20000 : ℝ) (19897/25000 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p017 p hpa hpb

#print axioms solution
