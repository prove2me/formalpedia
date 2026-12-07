-- Prove2me | solution 1 for GlobalTheory.SecForm.isPosFrame_midIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T19:22:49.49432+00:00
-- url     : https://prove2.me/submissions/c152ca44-4f49-4237-967b-f5c4f3ce94b7

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Theorems.hex_b6.hex_5e.Thm_GlobalTheory_SecForm_isOpen_chartSet
import Theorems.hex_94.hex_d0.Thm_GlobalTheory_PPAS_RiemannData_posDef
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open GlobalTheory.GoodMetric (coordVec)
open Filter Topology
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.SecForm
variable {M : Type} [TopologicalSpace M] {n : ℕ} {A : HolAtlas M n}
variable (T : HermSeq A 1 1) (a b : T.κ) (i : A.ι)
namespace GlobalTheory.SecForm
theorem _root_.solution : IsPosFrame (chartSet T a i) (midIn T a i) :=
  ⟨isOpen_chartSet T a i, fun p q => (T.smooth a).2.1 p q i, fun _ hv => (T.posDef a _ hv.2).2.1⟩
end GlobalTheory.SecForm
