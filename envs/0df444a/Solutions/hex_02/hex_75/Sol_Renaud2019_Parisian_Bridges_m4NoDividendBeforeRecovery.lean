-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4NoDividendBeforeRecovery
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:47:18.803806+00:00
-- url     : https://prove2.me/submissions/2c628f2f-0917-4e9f-af98-2efcf003d39c

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_3c.hex_99.Thm_Renaud2019_Parisian_Bridges_m4AffordableRecordWitness
import Theorems.hex_01.hex_44.Thm_AvramDividend_Classical_firstUpcrossing_value_eq_threshold
import Theorems.hex_d6.hex_ac.Thm_AvramDividend_Classical_avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- From a nonpositive initial reserve no actual admissible policy pays
through the first strict recovery clock, including the contact itself.
The controlled and uncontrolled exposure clocks agree up to that point. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (hx : x ≤ 0) (D : ℝ≥0 → Ω → ℝ) (hD : IsParisianPolicy L x D) (ω : Ω)
    (t : ℝ≥0) (ht : (t:ℝ≥0∞) ≤ firstUp L x 0 ω) :
    D t ω = 0 ∧ rightLimit D t ω = 0 ∧
    dividendMeasure D ω (Icc (0:ℝ) (t:ℝ)) = 0 ∧
    negativeOccupation (riskProcess L x D) t ω = negativeOccupation (fun s ξ => x+L.X s ξ) t ω := by
  let T := firstUp L x 0 ω
  have hClock : T = ⨅ s : ℝ≥0, ⨅ (_ : -x < L.X s ω), (s:ℝ≥0∞) := by
    simp [T,firstUp,if_pos hx,twoSidedExitUpTimeCorrected]
  have hRaw (s : ℝ≥0) (hs : (s:ℝ≥0∞) ≤ T) : x+L.X s ω ≤ 0 := by
    by_contra! h
    have hA : -x < L.X s ω := by linarith
    have hU : T ≤ (s:ℝ≥0∞) := by
      rw [hClock]
      exact iInf_le_of_le s (iInf_le_of_le hA le_rfl)
    have hContact := firstUpcrossing_value_eq_threshold L (-x) (neg_nonneg.mpr hx) ω s
      ((le_antisymm hs hU).trans hClock)
    linarith
  have hLim (u : ℝ≥0) (hu : u ≤ t) : rightLimit D u ω = 0 := by
    apply le_antisymm
    · by_contra! hp
      obtain ⟨s,hs,hS,_⟩ := Bridges.m4AffordableRecordWitness L x D hD ω 0 le_rfl u hp
      exact (hRaw s (by exact (ENNReal.coe_le_coe.mpr (hs.trans hu)).trans ht)).not_gt hS
    · exact le_csInf (Set.range_nonempty _) (fun z ⟨s,hs⟩ => by
        rw [← hs,←hD.1.1 ω]
        exact hD.1.2.1 ω zero_le)
  have hPaid (u : ℝ≥0) (hu : u ≤ t) : D u ω = 0 := by
    apply le_antisymm
    · have h1 : D u ω ≤ rightLimit D u ω :=
        le_csInf (Set.range_nonempty _) (fun z ⟨s,hs⟩ => hs ▸ hD.1.2.1 ω s.2.le)
      exact h1.trans_eq (hLim u hu)
    · rw [←hD.1.1 ω]
      exact hD.1.2.1 ω zero_le
  refine ⟨hPaid t le_rfl,hLim t le_rfl,?_,?_⟩
  · rw [avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit D hD.1 ω t, hLim t le_rfl,
       ENNReal.ofReal_zero]
  · unfold negativeOccupation
    congr 1
    ext r
    simp only [mem_ofPred_eq]
    constructor <;> rintro ⟨h0,h1,h2⟩ <;> refine ⟨h0,h1,?_⟩
    · simpa [riskProcess,hPaid r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr h1)] using h2
    · simpa [riskProcess,hPaid r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr h1)] using h2
