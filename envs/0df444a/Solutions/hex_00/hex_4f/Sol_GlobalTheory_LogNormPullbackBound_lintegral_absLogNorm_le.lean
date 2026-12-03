-- Prove2me | solution 1 for GlobalTheory.LogNormPullbackBound.lintegral_absLogNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T02:39:50.342699+00:00
-- url     : https://prove2.me/submissions/71fd93b6-f99a-4ae5-a17d-c13c02ab6e66

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_01.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSection
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
import Definitions.hex_a8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncPullbackSectionBound
import Theorems.hex_c9.hex_6c.Thm_GlobalTheory_LogNormPullbackBound_maMeasure_zero_null
import Theorems.hex_31.hex_c3.Thm_GlobalTheory_AbsLogNormMeas_continuous_normSec
import Theorems.hex_ec.hex_7c.Thm_GlobalTheory_isSection_pullback_holoMap
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_c4.hex_9e.Thm_ReciprocityTheory_AnForm_M_logNormIntegrable
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm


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
namespace GlobalTheory.LogNormPullbackBound
theorem _root_.solution : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas d X) (L : LocPot X) (s : X → X → ℂ), IsPotential A L → IsSection A L s →
    (∀ y, normSec L s y ≤ 1) →
    ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (B : FinHolAtlas n Y)
    (μ : Y → X) (hμ : HoloMap B A μ) (r : ℕ) (W : Fin r → Set Y) (m₀ : Fin r → ℕ),
    IsSNC B (L.pullback μ hμ.1) (fun y z => s (μ y) (μ z)) m₀ W →
    ∀ [MeasurableSpace Y] [BorelSpace Y] (Φ : Fin n → LocPot Y), (∀ i, IsPotential B (Φ i)) →
    (∀ i, IsPsh B (Φ i)) →
    ∫⁻ y, absLogNorm L s (μ y) ∂maMeasure B Φ ≤
      ENNReal.ofReal (mInt B Φ (fun y => -logNormSec L s (μ y))) := by
  intro d X _ _ _ A L s hL hs hle n Y _ _ _ B μ hμ r W m₀ hsnc _ _ Φ hΦ hpsh
  have hL' : IsPotential B (L.pullback μ hμ.1) := isPotentialPullback A B μ hμ L hL
  have hs' := GlobalTheory.isSection_pullback_holoMap d n X Y A B μ hμ L s hs
  have hint := logNormIntegrable B (L.pullback μ hμ.1) _ m₀ W hL' hs' hsnc Φ hΦ
  set g : Y → ℝ := fun y => -logNormSec L s (μ y) with hgdef
  have hgint : MIntegrable B Φ g := by
    intro j K hK hKc
    refine (Integrable.neg (hint j K hK hKc)).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.neg_apply, g, neg_mul]
    rfl
  have hgmeas : Measurable g := by
    have := (Real.measurable_log.comp
      ((GlobalTheory.AbsLogNormMeas.continuous_normSec A L s hL hs).comp hμ.1).measurable).neg
    exact this
  have hlog : ∀ y, logNormSec L s (μ y) ≤ 0 := fun y =>
    Real.log_nonpos (by positivity) (hle (μ y))
  have hg0 : ∀ y, 0 ≤ g y := fun y => neg_nonneg.2 (hlog y)
  obtain ⟨-, hthm⟩ := maMeasure_thm B Φ hΦ hpsh
  obtain ⟨hiff, heq⟩ := hthm g hgmeas
  have hgI : Integrable g (maMeasure B Φ) := hiff.1 hgint
  rw [heq hgint, ofReal_integral_eq_lintegral_ofReal hgI (Filter.Eventually.of_forall hg0)]
  have hZ : ∀ᵐ y ∂maMeasure B Φ, s (μ y) (μ y) ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using maMeasure_zero_null A L s hL hs B μ hμ W m₀ hsnc Φ
  refine lintegral_mono_ae ?_
  filter_upwards [hZ] with y hy
  simp only [absLogNorm, hy, if_false, g]
  rw [abs_of_nonpos (hlog y)]
end GlobalTheory.LogNormPullbackBound
