-- Prove2me | solution 1 for GlobalTheory.SecForm.trans_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:22:40.479266+00:00
-- url     : https://prove2.me/submissions/bc798074-c945-4389-a6aa-b6bcfd55a1ec

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Theorems.hex_b6.hex_5e.Thm_GlobalTheory_SecForm_isOpen_chartSet
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution {v : V n} (hv : v ∈ chartSet T a i ∩ chartSet T b i) :
    ∀ᶠ w in 𝓝 v, w ∈ chartSet T a i ∩ chartSet T b i ∧
      subIn T b i w = chg (gIn T a b i w).toBlocks₁₁ (subIn T a i w) ∧
      midIn T b i w = chg (gIn T a b i w) (midIn T a i w) ∧
      quotIn T b i w = chg (gIn T a b i w).toBlocks₂₂ (quotIn T a i w) ∧
      (gIn T a b i w).toBlocks₂₁ = 0 := by
  have ho : IsOpen (chartSet T a i ∩ chartSet T b i) := (isOpen_chartSet T a i).inter (isOpen_chartSet T b i)
  filter_upwards [ho.mem_nhds hv] with w hw
  have h := T.trans a b _ ⟨hw.1.2, hw.2.2⟩
  exact ⟨hw, h.1, h.2.1, h.2.2, T.tri a b _ ⟨hw.1.2, hw.2.2⟩⟩
end GlobalTheory.SecForm
