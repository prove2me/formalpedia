-- Prove2me | solution 1 for CSSNearGV.Amplification.threshold_monotone
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:13:06.130965+00:00
-- url     : https://prove2.me/submissions/6b8f418c-0f57-4e91-90a5-936dad7e48a5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ac.hex_c5.Thm_CSSNearGV_Amplification_spectral_facts

section
open scoped BigOperators
noncomputable section

namespace CSSNearGV.Amplification

theorem chk_threshold_monotone (s : ℕ) (hs : 2 ≤ s) (he : Even s) (m : ℕ) (hm : 0 < m) : delta s (m - 1) ≤ delta s m := by
  exact ((spectral_facts s hs he).2.1 m hm).2

end CSSNearGV.Amplification
end
end

theorem solution : type_of% @CSSNearGV.Amplification.chk_threshold_monotone := @CSSNearGV.Amplification.chk_threshold_monotone
