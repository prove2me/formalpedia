-- Prove2me | solution 1 for PositivityTheory.RgUd.AB.Pf.isLocallyConstant_indicator_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:08:28.471155+00:00
-- url     : https://prove2.me/submissions/7c711f92-2003-4c3e-b29b-6f12596885c1

import Definitions.hex_a3.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_PhiIndep
import Definitions.hex_0c.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_IsLocallyConstantIndicatorOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitWeil.FourierPi GlobalTheory.BZMir GroundTheory.Automorphic.Whittaker
  GlobalTheory.SplitDict
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.AB PositivityTheory.RgUd.AB.Pf
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.AB.Pf
theorem _root_.solution {Y : Type*} [TopologicalSpace Y] {E : Set Y} (hE : IsClopen E) :
    IsLocallyConstant (E.indicator (1 : Y → ℂ)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
  by_cases hy : y ∈ E
  · filter_upwards [hE.isOpen.mem_nhds hy] with z hz
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hy]
    rfl
  · filter_upwards [hE.isClosed.isOpen_compl.mem_nhds hy] with z hz
    rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hy]
end PositivityTheory.RgUd.AB.Pf
