-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopTA.pi_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:29:16.488661+00:00
-- url     : https://prove2.me/submissions/34bec26b-ddc1-40eb-9d2f-f8138f580520

import Definitions.hex_03.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_L2BoundedOnSmooth
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Definitions.hex_89.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_SchurB
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Definitions.hex_76.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnitaryHaarColumns
import Definitions.hex_ff.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_FrameBlockWMem
import Theorems.hex_45.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopTA_frame_blockW_mem
import Theorems.hex_82.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_hcTypeW_uRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopTA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopTA
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {u : Fin k → ℝ} {Vp : Type} [NormedAddCommGroup Vp]
    [InnerProductSpace ℂ Vp] [FiniteDimensional ℂ Vp] {π : Mat k r → (Vp →L[ℂ] Vp)} (hz : inWb k r z)
    (hT : 0 < Tz k r z) (hπ : Formalism.MainNotions.S.IsHCTypeW k r z u π) :
    IsCRepOn (UWset k r z) π ∧ (∀ h ∈ UWset k r z, ∀ v, ‖π h v‖ = ‖v‖) ∧ ContinuousOn π (UWset k r z) ∧
      Formalism.MainNotions.S.IsIrredOn (UWset k r z) π := by
  obtain ⟨hrep, hiso, hcont⟩ := ReciprocityTheory.ChartRestriction.DS.Lap.hcTypeW_uRep k r z u Vp π hz hT hπ
  refine ⟨hrep, hiso, continuousOn_clm_apply.2 hcont, ?_⟩
  obtain ⟨g, hg, hρ⟩ := hπ
  intro S hS hst
  have hK := hρ.2.2.2.2.2.1 S le_top fun h hh v hv => hst _ (frame_blockW_mem hg hh.1) v hv
  rcases hK with h | h
  · exact Or.inl h
  · exact Or.inr h
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopTA
