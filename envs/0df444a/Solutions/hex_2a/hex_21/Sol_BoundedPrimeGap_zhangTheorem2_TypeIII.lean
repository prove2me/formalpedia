-- Prove2me | solution 1 for BoundedPrimeGap.zhangTheorem2_TypeIII
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-14T15:53:58.150235+00:00
-- url     : https://prove2.me/submissions/191e5af0-1f61-4a42-a1f8-9d1f59e22502
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_db.hex_7b.Def_ZhangTheorem2Interface
import Definitions.hex_4e.hex_19.Def_ZhangTypeIIIInterface
import Theorems.hex_5a.hex_b3.Thm_ZMod_kloosterman_sum_crt
import Theorems.hex_7d.hex_54.Thm_ZMod_norm_kloosterman_sum_pow_four_le
import Theorems.hex_28.hex_98.Thm_BoundedPrimeGap_zhangLemma12_birch_bombieri
import Theorems.hex_15.hex_c6.Thm_BoundedPrimeGap_zhangTypeIII_core
import Theorems.hex_bf.hex_63.Thm_BoundedPrimeGap_zhangTypeIII_combination

open Filter
open BoundedPrimeGap

theorem solution {h : Fin 3500000 → ℕ} (hh : IsAdmissible h) (A : ℝ) :
    ∀ᶠ x : ℕ in atTop,
      ∀ γs : List (ℕ → ℝ),
        (∀ γ ∈ γs, IsTypeIII_Scale x γ) →
        (γs.map (fun γ => zhangDeltaSum x h γ)).sum ≤
          (x : ℝ) / 3 / (Real.log x) ^ A := by
  have h12 := zhangLemma12_birch_bombieri
    ZMod.kloosterman_sum_crt ZMod.norm_kloosterman_sum_pow_four_le
    ((1 : ℝ) / 1000) (by norm_num)
  have hcore := zhangTypeIII_core ((1 : ℝ) / 1000) (by norm_num) h12
  exact zhangTypeIII_combination hh A hcore

