-- Prove2me | solution 1 for LateralTheory.DivDb.TangentDegree.TanDeg_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:58:59.653504+00:00
-- url     : https://prove2.me/submissions/d5e3c691-f997-4acc-b128-119f7e8c8327

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_0c.hex_5f.Def_Development_EtaleCohomology_DivisorCycles_TangentDegree
import Theorems.hex_74.hex_74.Thm_LateralTheory_DivDb_TangentDegree_aeval_self_eq_ev
import Theorems.hex_38.hex_2e.Thm_LateralTheory_DivDb_TangentDegree_van_of
import Theorems.hex_d1.hex_9c.Thm_LateralTheory_DivDb_TangentDegree_tan_deg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.TangentDegree
open LateralTheory.DivDb
variable {C : Type} [Field C]
namespace LateralTheory.DivDb.TangentDegree
theorem _root_.solution (hE : ExpVan) (hD : DegPoly) : TanDeg := by
  intro C _ _ N n S hS
  refine ⟨fun x hx => ?_, fun Y hY => tan_deg hE hD S hS Y hY⟩
  obtain ⟨𝓕, h𝓕, hvan⟩ := van_of hD S hS
  refine (h𝓕 C x).2 fun f hf => ?_
  rw [aeval_self_eq_ev]
  exact hx f (hvan f hf)
end LateralTheory.DivDb.TangentDegree
