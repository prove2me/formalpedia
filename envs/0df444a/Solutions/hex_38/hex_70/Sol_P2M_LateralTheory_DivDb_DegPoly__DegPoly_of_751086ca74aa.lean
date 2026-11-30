-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_DegPoly__DegPoly_of_751086ca74aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:55:48.902687+00:00
-- url     : https://prove2.me/submissions/2e1ed742-8cdf-4353-80cc-0348c55b0039

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_20.hex_98.Def_Development_EtaleCohomology_DivisorCycles_DegPoly2
import Theorems.hex_81.hex_51.Thm_P2M_LateralTheory_DivDb_DegPoly__not_li_iff_0f657891fb24
import Theorems.hex_44.hex_7a.Thm_P2M_LateralTheory_DivDb_DegPoly__deg_iff_not_li_c2b9af743eba
import Theorems.hex_2f.hex_98.Thm_P2M_LateralTheory_DivDb_DegPoly__eval_fam_87c356d2dc95

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DegPoly₂
namespace LateralTheory.DivDb.DegPoly₂
theorem _root_.solution : DegPoly := by
  intro C _ N n
  refine ⟨fam C N n, ?_⟩
  intro F _ _ x
  rw [deg_iff_not_li, not_li_iff]
  constructor
  · rintro h f ⟨l, rfl⟩
    rw [eval_fam]; exact h l
  · intro h l
    rw [← eval_fam (C := C)]; exact h _ ⟨l, rfl⟩
end LateralTheory.DivDb.DegPoly₂
