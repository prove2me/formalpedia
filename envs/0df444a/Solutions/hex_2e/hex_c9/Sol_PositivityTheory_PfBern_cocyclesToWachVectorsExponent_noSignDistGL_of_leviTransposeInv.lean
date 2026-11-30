-- Prove2me | solution 1 for PositivityTheory.PfBern.cocyclesToWachVectorsExponent.noSignDistGL_of_leviTransposeInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:48:14.515856+00:00
-- url     : https://prove2.me/submissions/ea1acc03-77a8-46c8-a1ee-dc511dd4fc24

import Mathlib
import Definitions.hex_0c.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_TheoremAFromLeviTranspose_TheoremAOfLeviTranspose
import Definitions.hex_86.hex_82.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_LeviTransposeDistributions_BoundOneTwo
import Theorems.hex_1c.hex_7f.Thm_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_trInv_iff
import Theorems.hex_34.hex_2c.Thm_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_trAnti_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology Filter ValuativeRel GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.GelfandKazhdan PositivityTheory.PfBern.ThmA
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.cocyclesToWachVectorsExponent
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.PfBern.cocyclesToWachVectorsExponent
theorem _root_.solution (h : LeviTransposeInv k) : NoSignDistGL k := by
  intro n hn T hL hA
  have hT := (trInv_iff T).1 (h n hn T hL)
  have hA' := (trAnti_iff T).1 hA
  refine LinearMap.ext fun φ => ?_
  have e : T φ = -T φ := by rw [← hA' φ, hT φ]
  rw [LinearMap.zero_apply]
  linear_combination e / 2
end PositivityTheory.PfBern.cocyclesToWachVectorsExponent
