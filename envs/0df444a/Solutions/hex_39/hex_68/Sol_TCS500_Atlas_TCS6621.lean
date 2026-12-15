-- Prove2me | solution 1 for TCS500.Atlas.TCS6621
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:13:36.475539+00:00
-- url     : https://prove2.me/submissions/0a8673e5-50aa-4641-9d44-3087457e803c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_36.hex_f5.Def_TCS500_C_Circuits
import Theorems.hex_44.hex_a8.Thm_Atlas500_GroupC_TCS6621_strong

open Atlas500.GroupC

noncomputable section

theorem solution : Atlas500.GroupC.TCS6621 := by
  unfold Atlas500.GroupC.TCS6621
  classical
  obtain ⟨C, a, h⟩ := Atlas500.GroupC.TCS6621_strong
  refine ⟨3 * C + 2, a, ?_⟩
  intro n hn G q hq
  obtain ⟨t, ht, hm⟩ := h n hn G q hq 2
  refine ⟨t, ?_, ?_⟩
  · have heq : (C + 1) * n ^ (a + 1) * (2 + 1) =
        (3 * C + 2 + 1) * n ^ (a + 1) := by ring
    simpa [heq] using ht
  · convert hm using 1 <;> norm_num

end
