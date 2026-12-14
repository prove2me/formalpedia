-- Prove2me | solution 1 for BoundedPrimeGap.zhang_S1_deviation_estimate
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-14T10:46:31.644144+00:00
-- url     : https://prove2.me/submissions/4f007cb5-826f-4c77-ae3c-8aa0ba95ef1f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_32.hex_d2.Def_ZhangLemma2Contour
import Theorems.hex_6a.hex_b6.Thm_BoundedPrimeGap_zhangLemma2_O2_dirichlet_identity
import Theorems.hex_a8.hex_c5.Thm_BoundedPrimeGap_zhangLemma2_O3_perron_inversion
import Theorems.hex_8b.hex_c5.Thm_BoundedPrimeGap_zhangLemma2_O4_shift_quantitative

open Filter
open BoundedPrimeGap

theorem solution {h : Fin 3500000 → ℕ} (hh : IsAdmissible h) :
    ∃ R : ℕ, ∃ lam : (Fin 3500000 → ℕ) → ℝ,
    ∃ C : ℝ, 0 < C ∧
    ∃ κ1 : ℝ, 0 ≤ κ1 ∧ κ1 < Real.exp (-1200) ∧
    ∃ κ2 : ℝ, 0 ≤ κ2 ∧
      κ2 ≤ κ1 * ((3500000 : ℝ) * 3500361 * (293 / 292) / (361 * 362)) ∧
    ∀ᶠ x : ℕ in atTop,
      |Real.log (3 * (x : ℝ)) *
          (∑ n ∈ Finset.Ioc x (2 * x), (zhangW h R lam n) ^ 2) -
        ((1168 : ℝ) / 293) * zhangMainTerm x C|
        ≤ κ1 * (((1168 : ℝ) / 293) * zhangMainTerm x C) := by
  rcases zhangLemma2_O4_shift_quantitative hh with
    ⟨R, lam, C, hC, κ1, hκ1nonneg, hκ1lt, κ2, hκ2nonneg, hκ2, hdev⟩
  refine ⟨R, lam, C, hC, κ1, hκ1nonneg, hκ1lt, κ2, hκ2nonneg, hκ2, ?_⟩
  filter_upwards [hdev] with x hx
  have hlim := zhangLemma2_O3_perron_inversion
      (@zhangLemma2_O2_dirichlet_identity) (h := h) R lam x
  rw [← hlim]
  exact hx

