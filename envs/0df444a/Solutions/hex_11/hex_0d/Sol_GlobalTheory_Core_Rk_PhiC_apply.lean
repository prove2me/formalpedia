-- Prove2me | solution 1 for GlobalTheory.Core.Rk.PhiC_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:45:51.493705+00:00
-- url     : https://prove2.me/submissions/5a8c681e-a9cb-4c8e-9aff-4bd4ce7b0dcc

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Theorems.hex_7e.hex_06.Thm_GlobalTheory_Core_Rk_colTo_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions Module
variable {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} (C : ColumnChain R ι hc)
variable (A : ColumnsAtT R C) (P : PeriodMap R C)
namespace GlobalTheory.Core.Rk
theorem _root_.solution (φ : A.Mram) (F : P.Mt) : PhiC C A P φ F = P.PtilCol (φ : C.cls 0 → C.Y 0 → ℂ) F := by
  show P.period (P.lowerMap (P.evz (colTo C R.m _))) F = _
  rw [colTo_eq]; rfl
end GlobalTheory.Core.Rk
