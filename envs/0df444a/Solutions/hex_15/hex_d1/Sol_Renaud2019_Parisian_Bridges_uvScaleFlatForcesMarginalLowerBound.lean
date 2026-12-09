-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.uvScaleFlatForcesMarginalLowerBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:16:32.243438+00:00
-- url     : https://prove2.me/submissions/abad43e0-be7e-49ff-a7f1-f345582f38da

import Theorems.hex_1a.hex_e6.Thm_Renaud2019_Parisian_Bridges_uvScaleFlatExitDominance
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_47.hex_5b.Thm_Kyprianou_Ch10_Exercise102Repair_right_open_observed_on_positive_rational
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- A constant tail of a zero-discount unbounded-variation scale would force
all original Lévy marginals to share a deterministic lower bound. No
small-universe source adapter is needed. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hBV : ¬ L.BoundedVariation) (W : ℝ → ℝ) (hW : IsScaleFunction L 0 W)
    (b : ℝ) (hb : 0 < b) (hflat : ∀ a ≥ b, W b = W a) (hWb : 0 < W b) :
    ∀ t : ℝ≥0, ∀ᵐ ω ∂P, -b ≤ L.X t ω := by
  letI : IsProbabilityMeasure P := L.isProbability
  have hM (s : ℝ≥0) : Measurable (L.X s) := (L.adapted s).mono (𝓕.le s) le_rfl
  intro t
  let K (n : ℕ) : Set Ω := {ω | ∀ q : ℚ, Real.toNNReal (q : ℝ) < t →
    L.X (Real.toNNReal (q : ℝ)) ω ≤ (n : ℝ)}
  let B (n : ℕ) : Set Ω := {ω | L.X t ω < -b} ∩ K n
  have hKM (n : ℕ) : MeasurableSet (K n) := by
    rw [show K n = ⋂ q : ℚ, if Real.toNNReal (q : ℝ) < t then
      (L.X (Real.toNNReal (q : ℝ))) ⁻¹' Iic (n : ℝ) else univ by
        ext ω
        simp only [K,mem_setOf_eq,mem_iInter]
        exact ⟨fun h q => by split <;> rename_i hh; exacts [h q hh, mem_univ _],
          fun h q hq => by
            have H := h q
            rw [if_pos hq] at H
            exact H⟩]
    apply MeasurableSet.iInter
    intro q
    split
    · exact measurableSet_Iic.preimage (hM _)
    · exact MeasurableSet.univ
  have hBM (n : ℕ) : MeasurableSet (B n) := (measurableSet_lt (hM t) measurable_const).inter (hKM n)
  have hKPath (n : ℕ) (ω : Ω) (hω : ω ∈ K n) (s : ℝ≥0) (hs : s < t) :
      L.X s ω ≤ (n : ℝ) := by
    by_contra! hNo
    let Z (u : ℝ≥0) : ℝ := min ((t : ℝ)-(u : ℝ)) (L.X u ω-n)
    have hZ (u : ℝ≥0) : ContinuousWithinAt Z (Ici u) u :=
      (continuous_const.sub NNReal.continuous_coe).continuousWithinAt.min
        ((L.rightCont ω u).sub continuousWithinAt_const)
    have hz : Z s ∈ Ioi 0 := lt_min (sub_pos.mpr (by exact_mod_cast hs)) (sub_pos.mpr hNo)
    obtain ⟨q,_,_,hq⟩ := Kyprianou.Ch10.Exercise102Repair.right_open_observed_on_positive_rational
      Z hZ s (Ioi 0) isOpen_Ioi hz
    have H := (lt_min_iff.mp (show 0 < min ((t : ℝ)-(Real.toNNReal (q : ℝ) : ℝ))
      (L.X (Real.toNNReal (q : ℝ)) ω-n) from hq))
    exact (sub_pos.mp H.2).not_ge (hω q (by exact_mod_cast sub_pos.mp H.1))
  have hB0 (n : ℕ) : P (B n) = 0 := by
    let a := b+(n : ℝ)+1
    have hba : b ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hC := Renaud2019.Parisian.Bridges.uvScaleFlatExitDominance L hBV W hW b a hb hba
      (hflat a hba) (by rwa [←hflat a hba])
    have hU (ω : Ω) (hω : ω ∈ B n) :
        ¬ twoSidedExitUpTimeCorrected L (a-b) ω < twoSidedExitDownTimeCorrected L (-b) ω := by
      have hd : twoSidedExitDownTimeCorrected L (-b) ω ≤ (t : ℝ≥0∞) := by
        unfold twoSidedExitDownTimeCorrected
        exact iInf_le_of_le t (iInf_le_of_le hω.1 le_rfl)
      have hu : (t : ℝ≥0∞) ≤ twoSidedExitUpTimeCorrected L (a-b) ω := by
        unfold twoSidedExitUpTimeCorrected
        refine le_iInf fun s => le_iInf fun hs => ?_
        exact ENNReal.coe_le_coe.mpr (le_of_not_gt fun h => by
          have hh := hKPath n ω hω.2 s h
          dsimp [a] at hs
          linarith)
      exact not_lt_of_ge (hd.trans hu)
    have hI : (∫⁻ ω, (if twoSidedExitUpTimeCorrected L (a-b) ω <
      twoSidedExitDownTimeCorrected L (-b) ω then 1 else 0 : ℝ≥0∞) ∂P) ≤
        P (B n)ᶜ := by
      rw [←lintegral_indicator_one ((hBM n).compl)]
      apply lintegral_mono
      intro ω
      dsimp only
      by_cases h : ω ∈ B n
      · rw [if_neg (hU ω h)]
        exact bot_le
      · rw [indicator_of_mem (show ω ∈ (B n)ᶜ from h)]
        split <;> simp
    have hev : P (B n)ᶜ = 1 := le_antisymm (by simpa using (measure_mono (μ:=P) (subset_univ (B n)ᶜ))) (hC.trans hI)
    have hUnion := measure_add_measure_compl (μ:=P) (hBM n)
    rw [hev,measure_univ] at hUnion
    simpa using hUnion
  rw [ae_iff]
  change P {ω | ¬ -b ≤ L.X t ω} = 0
  simp only [not_le]
  have hCut : {ω | L.X t ω < -b} ⊆ ⋃ n : ℕ, B n := by
    intro ω hω
    have hBD := one_sided_limits_bddAbove_Icc (fun s => L.X s ω) (L.rightCont ω)
      (fun s => by
        by_cases hs : 0 < s
        · exact L.leftLim ω s hs
        · have hs0 : s = 0 := le_antisymm (le_of_not_gt hs) zero_le
          refine ⟨L.X s ω,?_⟩
          rw [hs0, show Iio (0:ℝ≥0) = ∅ by simp,nhdsWithin_empty]
          exact tendsto_bot) t
    obtain ⟨c,hc⟩ := hBD
    obtain ⟨n,hn⟩ := exists_nat_ge c
    refine mem_iUnion.mpr ⟨n,hω,fun q hq => ?_⟩
    exact (hc (mem_range_self (⟨Real.toNNReal (q:ℝ),zero_le,hq.le⟩ : Icc (0:ℝ≥0) t))).trans hn
  exact le_antisymm ((measure_mono hCut).trans (measure_iUnion_null hB0).le) bot_le
