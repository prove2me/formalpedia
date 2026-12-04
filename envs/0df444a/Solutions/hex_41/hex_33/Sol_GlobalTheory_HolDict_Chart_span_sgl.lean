-- Prove2me | solution 1 for GlobalTheory.HolDict.Chart.span_sgl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:30:53.169252+00:00
-- url     : https://prove2.me/submissions/5fcf36b9-4277-40c3-80f5-6f5d37019ac4

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpData
import Definitions.hex_d3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjInvol
import Theorems.hex_3e.hex_06.Thm_GlobalTheory_HolDict_Chart_mem_skew
import Theorems.hex_aa.hex_f6.Thm_GlobalTheory_HolDict_Chart_sum_sgl
import Theorems.hex_7d.hex_53.Thm_GlobalTheory_HolDict_Chart_skew_iff
import Theorems.hex_40.hex_39.Thm_GlobalTheory_HolDict_Chart_sgl_skew

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.HolDict GlobalTheory.SmoothForms NormedSpace
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.Chart
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {Hm : ι → Mt n} (hH : ∀ τ, (Hm τ).IsHermitian ∧ (Hm τ).det ≠ 0)
include hH
namespace GlobalTheory.HolDict.Chart
theorem _root_.solution : Submodule.span ℝ {Y : skew (adj Hm) | ∃ τ, ∃ X ∈ lieH (Hm τ), (Y : Alg n ι) = sgl τ X} = ⊤ := by
  rw [eq_top_iff]
  intro Y _
  have hY := (skew_iff hH _).1 ((mem_skew _).1 Y.2)
  have : Y = ∑ τ, (⟨sgl τ (Y.1 τ), (mem_skew _).2 (sgl_skew hH (hY τ))⟩ : skew (adj Hm)) := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    exact (sum_sgl _).symm
  rw [this]
  exact Submodule.sum_mem _ fun τ _ => Submodule.subset_span ⟨τ, _, hY τ, rfl⟩
end GlobalTheory.HolDict.Chart
