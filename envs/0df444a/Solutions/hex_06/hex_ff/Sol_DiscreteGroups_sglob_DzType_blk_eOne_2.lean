-- Prove2me | solution 2 for DiscreteGroups.sglob.DzType.blk_eOne
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:56:16.837176+00:00
-- url     : https://prove2.me/submissions/7c7b378b-fcb7-4801-8833-b9fb0f03f92c

import Mathlib
import Definitions.hex_05.hex_b1.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenDefs
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
import Definitions.hex_ae.hex_50.Def_Development_DiscreteGroups_GlobalIrreducibility_ValuationUnitriLt
import Definitions.hex_1b.hex_f7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
theorem solution (i : Fin m) : blk (eOne m) i = i := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
