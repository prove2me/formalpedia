-- Prove2me | solution 1 for PIW.MassDataColumns.colsIdxStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:38:05.002584+00:00
-- url     : https://prove2.me/submissions/a3807bd8-2e91-4945-b966-fa106c178206

import Definitions.hex_87.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Development
import Definitions.hex_4c.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_UnitaryLevelClosureSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.PoincareInHH MeasureTheory
namespace PIW.MassDataColumns
theorem _root_.solution (hH : HaarRatio) (h1 : IdxGroupStep) (h2 : IdxTopStep) (h3 : IdxCountStep) :
    ColsIdxStep := by
  intro D X hb hK u hM hL
  obtain ⟨hG, hK2⟩ := h1 X hb hK u hM hL
  obtain ⟨hT, hB, hO, hC⟩ := h2 X hb hK u hM hL
  have hHaar : (X.measW u).μHf.IsHaarMeasure := (X.measW_norm u).2.2.1
  have hr := @hH _ _ _ hT _ hB (X.measW u).μHf hHaar (KHg X u) (unitaryLevelClosureSubgroup X hb u) hK2 hO hC
  rw [← h3 X hb hK u hM hL, ← hr, hG]
  rfl
end PIW.MassDataColumns
