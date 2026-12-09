-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.nonnegativeMarginalsMonotoneContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:53:41.846289+00:00
-- url     : https://prove2.me/submissions/4e017b78-0420-42a8-be41-8c2bd410aeb1

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_47.hex_5b.Thm_Kyprianou_Ch10_Exercise102Repair_right_open_observed_on_positive_rational
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Nonnegative marginals make the original spectrally negative Lévy paths
increasing on a full-measure set. They are then continuous because their
pathwise jumps cannot be positive. The countable dense skeleton works in
arbitrary sample-space universes. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hN : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, 0 ≤ L.X t ω) :
    ∀ᵐ ω ∂P, Monotone (fun t => L.X t ω) ∧ Continuous (fun t => L.X t ω) := by
  let r (q : ℚ) : ℝ≥0 := Real.toNNReal (q : ℝ)
  have hRat : ∀ᵐ ω ∂P, ∀ p q : ℚ, r p ≤ r q → L.X (r p) ω ≤ L.X (r q) ω := by
    apply ae_all_iff.2
    intro p
    apply ae_all_iff.2
    intro q
    by_cases h : r p ≤ r q
    · have hId := L.stationaryIncrements (r p) (r q) h
      filter_upwards [hId.symm.ae_mem_snd (t := Ici (0 : ℝ)) measurableSet_Ici (hN _)] with ω hω
      exact fun _ => sub_nonneg.mp hω
    · exact ae_of_all _ fun _ h' => (h h').elim
  filter_upwards [hRat] with ω hr
  let f (t : ℝ≥0) : ℝ := L.X t ω
  have hm : Monotone f := by
    intro s t hst
    rcases hst.eq_or_lt with he | hp
    · rw [he]
    by_contra! hNo
    let z := (f s+f t)/2
    have hz1 : z < f s := by dsimp [z]; linarith
    have hz2 : f t < z := by dsimp [z]; linarith
    let g (u : ℝ≥0) := min ((t : ℝ)-(u : ℝ)) (f u-z)
    have hg (u : ℝ≥0) : ContinuousWithinAt g (Ici u) u :=
      (continuous_const.sub NNReal.continuous_coe).continuousWithinAt.min
        ((L.rightCont ω u).sub continuousWithinAt_const)
    have hgs : g s ∈ Ioi 0 := lt_min (sub_pos.mpr (by exact_mod_cast hp)) (sub_pos.mpr hz1)
    obtain ⟨p,hp0,_,hpg⟩ := Kyprianou.Ch10.Exercise102Repair.right_open_observed_on_positive_rational
      g hg s (Ioi 0) isOpen_Ioi hgs
    obtain ⟨q,hq0,hqt,hqf⟩ := Kyprianou.Ch10.Exercise102Repair.right_open_observed_on_positive_rational
      f (L.rightCont ω) t (Iio z) isOpen_Iio hz2
    have hpp : 0 < (p : ℝ) := by exact_mod_cast hp0
    have hqq : 0 < (q : ℝ) := by exact_mod_cast hq0
    have hpG := (lt_min_iff.mp (show 0 < min ((t : ℝ)-(r p : ℝ)) (f (r p)-z) from hpg))
    have hpT : r p ≤ r q := by
      apply NNReal.coe_le_coe.mp
      change (Real.toNNReal (p : ℝ) : ℝ) ≤ (Real.toNNReal (q : ℝ) : ℝ)
      rw [Real.coe_toNNReal _ hqq.le]
      linarith [sub_pos.mp hpG.1]
    exact (sub_pos.mp hpG.2).not_ge ((hr p q hpT).trans (show f (r q) < z from hqf).le)
  refine ⟨hm, continuous_iff_continuousAt.mpr fun t => ?_⟩
  apply continuousAt_iff_continuous_left_right.mpr
  refine ⟨?_, L.rightCont ω t⟩
  by_cases ht : 0 < t
  · obtain ⟨l,hl⟩ := L.leftLim ω t ht
    haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    have hEv : ∀ᶠ u in 𝓝[<] t, u ∈ Iio t := self_mem_nhdsWithin
    have hlt : l ≤ f t := le_of_tendsto hl (hEv.mono
      (fun u hu => hm (le_of_lt (show u < t from hu))))
    have hEq : l = f t := le_antisymm hlt (L.noPosJumps ω t l ht hl)
    have htL : ContinuousWithinAt f (Iio t) t := by
      change Tendsto f (𝓝[<] t) (𝓝 (f t))
      rwa [←hEq]
    rw [←Iio_union_right]
    exact htL.union continuousWithinAt_singleton
  · have h0 : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
    rw [h0,show Iic (0 : ℝ≥0) = {0} by
      ext u
      exact ⟨fun h => le_antisymm h zero_le,fun h => h.le⟩]
    exact continuousWithinAt_singleton
