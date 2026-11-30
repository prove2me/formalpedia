-- Prove2me | solution 1 for GlobalTheory.SWQ.sz_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:11:03.21758+00:00
-- url     : https://prove2.me/submissions/69dd8bde-c656-40fc-b8e8-f4c2cf4915c8

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_8b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousBdGen
import Theorems.hex_19.hex_82.Thm_GlobalTheory_SWQ_re_add
import Theorems.hex_6c.hex_72.Thm_GlobalTheory_SWQ_inf_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
namespace GlobalTheory.SWQ
theorem _root_.solution (u v : Fin N → AF F) : sz (u + v) ≤ sz u + sz v := by
  unfold sz
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [inf_add, Pi.add_apply, re_add]
  exact abs_add_le _ _
end GlobalTheory.SWQ
