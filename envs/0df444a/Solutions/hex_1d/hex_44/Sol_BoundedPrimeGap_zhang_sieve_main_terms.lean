-- Prove2me | solution 1 for BoundedPrimeGap.zhang_sieve_main_terms
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-14T07:44:40.237337+00:00
-- url     : https://prove2.me/submissions/28add13f-0a17-435d-ab52-41c4f3eed5dc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Theorems.hex_ab.hex_37.Thm_BoundedPrimeGap_zhang_S1_upper_bound
import Theorems.hex_fe.hex_0b.Thm_BoundedPrimeGap_zhang_S2_lower_bound

open Filter


open BoundedPrimeGap

theorem solution {h : Fin 3500000 → ℕ} (hh : IsAdmissible h) :
    ∀ᶠ x : ℕ in atTop,
      ∃ R : ℕ, ∃ lam : (Fin 3500000 → ℕ) → ℝ,
        ∃ C : ℝ, 0 < C ∧
        ∃ κ1 : ℝ, 0 ≤ κ1 ∧ κ1 < Real.exp (-1200) ∧
        ∃ κ2 : ℝ, 0 ≤ κ2 ∧
          κ2 ≤ κ1 * ((3500000 : ℝ) * 3500361 * (293 / 292) / (361 * 362)) ∧
        -- (4.20), with log(3x) ≈ log x = 4 log D/(1+4ϖ)
        Real.log (3 * (x : ℝ)) *
            (∑ n ∈ Finset.Ioc x (2 * x), (zhangW h R lam n) ^ 2)
          ≤ (1168 : ℝ) / 293 * (1 + κ1) *
              C * (x : ℝ) * (Real.log (x : ℝ)) ^ (3500000 + 2 * 180 + 1) ∧
        -- (5.6)
        (722 : ℝ) / 181 * (3500000 : ℝ) / 3500361 * (1 - κ2) *
              C * (x : ℝ) * (Real.log (x : ℝ)) ^ (3500000 + 2 * 180 + 1)
          ≤ (∑ n ∈ Finset.Ioc x (2 * x),
              (∑ i : Fin 3500000,
                if (n + h i).Prime then Real.log (n + h i : ℝ) else 0) *
                (zhangW h R lam n) ^ 2) := by
  rcases zhang_S1_upper_bound hh with
    ⟨R, lam, C, hC, κ1, hκ1nonneg, hκ1, κ2, hκ2nonneg, hκ2, hS1⟩
  have hS2 := zhang_S2_lower_bound hh R lam C κ2 hC hκ2nonneg
  filter_upwards [hS1, hS2] with x hx1 hx2
  refine ⟨R, lam, C, hC, κ1, hκ1nonneg, hκ1, κ2, hκ2nonneg, ?_, ?_, ?_⟩
  · have hb : zhangKappa2Bound κ1 =
        κ1 * ((3500000 : ℝ) * 3500361 * (293 / 292) / (361 * 362)) := by
      norm_num [zhangKappa2Bound, zhangK, zhangL0]
    rwa [← hb]
  · simpa [zhangMainTerm, zhangK, zhangL0, mul_assoc] using hx1
  · simpa [zhangMainTerm, zhangK, zhangL0, mul_assoc] using hx2

