-- Prove2me | solution 1 for BoundedPrimeGap.zhangTheorem2_TypeI_II
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-14T15:39:18.170077+00:00
-- url     : https://prove2.me/submissions/3f5b05e9-2405-4bf1-a132-976f1bafaadc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_db.hex_7b.Def_ZhangTheorem2Interface
import Definitions.hex_0e.hex_80.Def_ZhangTypeI_II_Interface
import Theorems.hex_c3.hex_82.Thm_GlobalTheory_additive_large_sieve
import Theorems.hex_5a.hex_b3.Thm_ZMod_kloosterman_sum_crt
import Theorems.hex_d4.hex_38.Thm_DivisorSums_sum_sqrt_gcd_div_le_log_two_mul
import Theorems.hex_88.hex_36.Thm_BoundedPrimeGap_zhangLemma10_large_sieve_deviation
import Theorems.hex_fa.hex_7f.Thm_BoundedPrimeGap_zhangLemma11_weil_kloosterman
import Theorems.hex_74.hex_9e.Thm_BoundedPrimeGap_zhangTypeI_II_combination

open Filter
open BoundedPrimeGap

theorem solution {h : Fin 3500000 → ℕ} (hh : IsAdmissible h) (A : ℝ) :
    ∀ᶠ x : ℕ in atTop,
      ∀ γs : List (ℕ → ℝ),
        (∀ γ ∈ γs, IsTypeI_II_Scale x γ) →
        (γs.map (fun γ => zhangDeltaSum x h γ)).sum ≤
          (x : ℝ) / 3 / (Real.log x) ^ A := by
  have h10 := zhangLemma10_large_sieve_deviation
    GlobalTheory.additive_large_sieve 1 1
  have h11 := zhangLemma11_weil_kloosterman
    ZMod.kloosterman_sum_crt DivisorSums.sum_sqrt_gcd_div_le_log_two_mul
    1 1 (by norm_num)
  exact zhangTypeI_II_combination hh A

