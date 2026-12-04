-- Prove2me | solution 1 for PositivityTheory.jumpWindows.CornerGLContinuity.locGL_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:06:30.832018+00:00
-- url     : https://prove2.me/submissions/456458fe-b0b0-43f2-ad87-86318f0cf29e

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_87.hex_0b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_CornerGLContinuity
import Theorems.hex_ad.hex_63.Thm_PositivityTheory_jumpWindows_CornerGLContinuity_gf_ext
import Theorems.hex_97.hex_cb.Thm_GlobalTheory_CuspRep_pLoc_locGL_of_ne
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.CornerGLContinuity
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace PositivityTheory.jumpWindows.CornerGLContinuity
theorem _root_.solution {v : Pl E} (h : GL (Fin a) (v.adicCompletion E)) {k : GL (Fin a) (Af E)}
    (hk : GeneralLinearGroup.map (pLoc E v) k = 1) : locGL E a v h * k = k * locGL E a v h := by
  refine gf_ext fun w => ?_
  rw [map_mul, map_mul]
  by_cases hw : w = v
  · subst hw
    rw [hk, mul_one, one_mul]
  · rw [pLoc_locGL_of_ne hw, mul_one, one_mul]
end PositivityTheory.jumpWindows.CornerGLContinuity
