-- Prove2me | solution 1 for GlobalTheory.LogNormPullbackBound.isAnalyticSubset_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T02:32:37.283143+00:00
-- url     : https://prove2.me/submissions/8047627a-d9ff-4efd-9d2d-7e51498b72e1

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_01.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSection
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
import Definitions.hex_a8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncPullbackSectionBound
import Theorems.hex_12.hex_2e.Thm_GlobalTheory_LogNormPullbackBound_sec_zero_iff
import Theorems.hex_ec.hex_7c.Thm_GlobalTheory_isSection_pullback_holoMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.LogNormPullbackBound
noncomputable section
variable {d n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace GlobalTheory.LogNormPullbackBound
theorem _root_.solution (A : FinHolAtlas d X) (B : FinHolAtlas n Y) (μ : Y → X)
    (hμ : HoloMap B A μ) (L : LocPot X) (s : X → X → ℂ) (hs : IsSection A L s) :
    B.IsAnalyticSubset {y | s (μ y) (μ y) = 0} := by
  have hs' := GlobalTheory.isSection_pullback_holoMap d n X Y A B μ hμ L s hs
  intro y
  refine ⟨μ ⁻¹' L.U (μ y), (L.isOpen_U (μ y)).preimage hμ.1, L.mem_U (μ y), 1,
    fun _ w => s (μ y) (μ w), fun _ => hs'.1 y, ?_⟩
  ext w
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_sep_iff]
  constructor
  · rintro ⟨h0, hw⟩
    exact ⟨hw, fun _ => (sec_zero_iff A L s hs (μ y) (μ w) hw).1 h0⟩
  · rintro ⟨hw, h0⟩
    exact ⟨(sec_zero_iff A L s hs (μ y) (μ w) hw).2 (h0 0), hw⟩
end GlobalTheory.LogNormPullbackBound
