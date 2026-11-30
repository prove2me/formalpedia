-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.IsSmoothVecU.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:42:09.818344+00:00
-- url     : https://prove2.me/submissions/32bcbe6b-2b54-43f4-9410-fb57d37f5f78

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
import Definitions.hex_ef.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDefs
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS
namespace IsSmoothVecU
theorem _root_.solution {v w : H} (hv : IsSmoothVecU ε σ v) (hw : IsSmoothVecU ε σ w) :
    IsSmoothVecU ε σ (v + w) := by
  unfold IsSmoothVecU S7.SmoothOnGV at *
  intro g₀ hg₀
  obtain ⟨U1, F1, hU1, hg1, hF1, hE1⟩ := hv g₀ hg₀
  obtain ⟨U2, F2, hU2, hg2, hF2, hE2⟩ := hw g₀ hg₀
  refine ⟨U1 ∩ U2, fun g => F1 g + F2 g, hU1.inter hU2, ⟨hg1, hg2⟩,
    (hF1.mono Set.inter_subset_left).add (hF2.mono Set.inter_subset_right), fun g hg hgJ => ?_⟩
  show σ g (v + w) = F1 g + F2 g
  rw [map_add]
  exact congrArg₂ (· + ·) (hE1 g hg.1 hgJ) (hE2 g hg.2 hgJ)
end IsSmoothVecU
end ReciprocityTheory.ChartRestriction.DS
