-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.ColumnElementGluing.continuous_colEl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:41:51.198515+00:00
-- url     : https://prove2.me/submissions/f4b011e6-182f-44d9-b71e-a44490ee582a

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_20.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_ContinuousBlkAtApply
import Theorems.hex_28.hex_ca.Thm_P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_continuous_colEl__b54de6144c96

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open Glue
namespace PositivityTheory.RgUd.Form.ColumnElementGluing
theorem _root_.solution {m N : ℕ} (h : m + 2 ≤ N) : Continuous (colEl k m N h) := by
  exact Glue.continuous_colEl' h
end PositivityTheory.RgUd.Form.ColumnElementGluing
