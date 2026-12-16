-- Prove2me | solution 3 for BoundedPrimeGap.zhang_S1_deviation_estimate
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-16T13:56:13.392929+00:00
-- url     : https://prove2.me/submissions/19039fcf-3359-4748-a3bc-8dc4ebc77d07
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_32.hex_d2.Def_ZhangLemma2Contour
import Definitions.hex_be.hex_48.Def_ZhangLemma2Contour_v3
import Theorems.hex_6a.hex_b6.Thm_BoundedPrimeGap_zhangLemma2_O2_dirichlet_identity
import Theorems.hex_7b.hex_12.Thm_BoundedPrimeGap_zhangLemma2_O3_perron_inversion_v3c
import Theorems.hex_53.hex_35.Thm_BoundedPrimeGap_zhangLemma2_O4_asymptotic_v3c
import Theorems.hex_14.hex_56.Thm_BoundedPrimeGap_zhangLemma2_A1_asymptotic_to_S1_v3c

open Filter
open BoundedPrimeGap

theorem solution {{h : Fin 3500000 → ℕ}} (hh : IsAdmissible h) :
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
  exact zhangLemma2_A1_asymptotic_to_S1_v3c
    (zhangLemma2_O4_asymptotic_v3c
      (zhangLemma2_O3_perron_inversion_v3c
        (@zhangLemma2_O2_dirichlet_identity))) hh
