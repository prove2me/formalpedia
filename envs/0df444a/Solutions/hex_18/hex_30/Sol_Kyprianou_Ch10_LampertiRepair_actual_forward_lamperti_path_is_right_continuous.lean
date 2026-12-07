-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_path_is_right_continuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:47:53.3906+00:00
-- url     : https://prove2.me/submissions/f4bb31f5-23b1-44ba-81bc-71bf531f826c

import Theorems.hex_b6.hex_5e.Thm_Kyprianou_Ch10_Bridges_extended_clock_inverse_right_continuous
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds

open Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (w : Ω) (kill : Ω → Mass)
    (hX : ∀ t, ContinuousWithinAt (fun s : Time => X.path s w) (Ici t) t)
    (hB : ∀ t : Time, Clock.inverse (Clock.reciprocal X.path w) (t : Mass) ≤
      Levy.firstStrictNegative X.path w) (t : Time) :
    ContinuousWithinAt (lampertiForward X kill w) (Ici t) t := by
  let A := Clock.reciprocal X.path w
  let θ (s : Time) := Clock.inverse A (s : Mass)
  let τ := Levy.firstStrictNegative X.path w
  let F (s : Time) : Mass :=
    if kill w ≠ ⊤ ∧ kill w ≤ θ s then ⊤
    else if τ ≠ ⊤ ∧ τ ≤ θ s then 0
    else if θ s = ⊤ then ⊤
    else ENNReal.ofReal (X.path (θ s).toNNReal w)
  change Tendsto F (𝓝[Ici t] t) (𝓝 (F t))
  have hMon : Monotone θ := fun _ _ hab =>
    sInf_le_sInf (fun _ hz => ⟨hz.1,(ENNReal.coe_le_coe.mpr hab).trans_lt hz.2⟩)
  have hIn : ∀ᶠ s in 𝓝[Ici t] t, s ∈ Ici t := self_mem_nhdsWithin
  have hConst (H : ∀ s ≥ t, F s = F t) : Tendsto F (𝓝[Ici t] t) (𝓝 (F t)) :=
    tendsto_const_nhds.congr' (hIn.mono fun s hs => (H s hs).symm)
  by_cases hk : kill w ≠ ⊤ ∧ kill w ≤ θ t
  · apply hConst
    intro s hs
    have Hs : kill w ≠ ⊤ ∧ kill w ≤ θ s := ⟨hk.1,hk.2.trans (hMon hs)⟩
    simp [F,hk,Hs]
  by_cases ht : τ ≠ ⊤ ∧ τ ≤ θ t
  · apply hConst
    intro s hs
    have hθ : θ s = θ t := le_antisymm ((hB s).trans ht.2) (hMon hs)
    simp only [F,hθ]
  by_cases hf : θ t = ⊤
  · apply hConst
    intro s hs
    have hθ : θ s = θ t := top_unique (hf ▸ hMon hs) |>.trans hf.symm
    simp only [F,hθ]
  have hK : θ t < kill w := by
    by_cases H : kill w = ⊤
    · simpa [H,lt_top_iff_ne_top] using hf
    exact lt_of_not_ge (fun hh => hk ⟨H,hh⟩)
  have hT : θ t < τ := by
    by_cases H : τ = ⊤
    · simpa [H,lt_top_iff_ne_top] using hf
    exact lt_of_not_ge (fun hh => ht ⟨H,hh⟩)
  have hCo : Tendsto (fun s : Time => (s : Mass)) (𝓝[Ici t] t)
      (𝓝[Ici (t : Mass)] (t : Mass)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ENNReal.continuous_coe.continuousAt.continuousWithinAt,
      hIn.mono fun s hs => ENNReal.coe_le_coe.mpr hs⟩
  have hθ : Tendsto θ (𝓝[Ici t] t) (𝓝 (θ t)) :=
    (Kyprianou.Ch10.Bridges.extended_clock_inverse_right_continuous A (t : Mass)).tendsto.comp hCo
  have hθR : Tendsto (fun s : Time => (θ s).toNNReal) (𝓝[Ici t] t)
      (𝓝[Ici (θ t).toNNReal] (θ t).toNNReal) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(ENNReal.tendsto_toNNReal hf).comp hθ,?_⟩
    filter_upwards [hIn,hθ.eventually (Iio_mem_nhds (lt_top_iff_ne_top.mpr hf))] with s hs hsf
    exact (ENNReal.toNNReal_mono hsf.ne (hMon hs))
  have hEq : F =ᶠ[𝓝[Ici t] t] fun s : Time => ENNReal.ofReal (X.path (θ s).toNNReal w) := by
    filter_upwards [hθ.eventually (Iio_mem_nhds hK),hθ.eventually (Iio_mem_nhds hT)] with s hks hts
    have hfs : θ s ≠ ⊤ := ne_top_of_lt hks
    have hKn : ¬ (kill w ≠ ⊤ ∧ kill w ≤ θ s) := fun H => hks.not_ge H.2
    have hTn : ¬ (τ ≠ ⊤ ∧ τ ≤ θ s) := fun H => hts.not_ge H.2
    simp only [F,if_neg hKn,if_neg hTn,if_neg hfs]
  have hAt : F t = ENNReal.ofReal (X.path (θ t).toNNReal w) := by
    simp [F,hk,ht,hf]
  rw [hAt]
  exact ((ENNReal.continuous_ofReal.tendsto _).comp ((hX _).tendsto.comp hθR)).congr'
    (hEq.mono fun _ h => h.symm)
