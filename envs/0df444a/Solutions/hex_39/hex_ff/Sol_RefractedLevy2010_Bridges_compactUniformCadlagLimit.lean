-- Prove2me | solution 1 for RefractedLevy2010.Bridges.compactUniformCadlagLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:42:06.802786+00:00
-- url     : https://prove2.me/submissions/8dc1da76-fc40-46ec-9e91-9f649d158f0c

import Mathlib

open Filter Set
open scoped NNReal Topology
noncomputable section

theorem solution (F : ℕ → ℝ≥0 → ℝ) (G : ℝ≥0 → ℝ)
    (hR : ∀ n t,ContinuousWithinAt (F n) (Ici t) t)
    (hL : ∀ n t,0<t → ∃ l,Tendsto (F n) (𝓝[<] t) (𝓝 l))
    (hU : ∀ T,TendstoUniformlyOn F G atTop (Iic T)) :
    (∀ t,ContinuousWithinAt G (Ici t) t) ∧
    ∀ t,0<t → ∃ l,Tendsto G (𝓝[<] t) (𝓝 l) := by
  refine ⟨?_,?_⟩
  · intro t
    change Tendsto G (𝓝[≥] t) (𝓝 (G t))
    rw [Metric.tendsto_nhds]
    intro e he
    have hT : t < t+1 := lt_add_of_pos_right _ zero_lt_one
    obtain ⟨n,hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp (hU (t+1))) (e/3) (by positivity)).exists
    have h₁ := Metric.tendsto_nhds.mp (hR n t).tendsto (e/3) (by positivity)
    have h₂ : ∀ᶠ s in 𝓝[≥] t,s≤t+1 :=
      (show ∀ᶠ s in 𝓝 t,s≤t+1 from Iic_mem_nhds hT).filter_mono nhdsWithin_le_nhds
    filter_upwards [h₁,h₂] with s hs hst
    have hns := hn s (mem_Iic.mpr hst)
    have hnt := hn t (mem_Iic.mpr hT.le)
    rw [dist_comm] at hnt
    linarith [dist_triangle (G s) (F n s) (G t),dist_triangle (F n s) (F n t) (G t)]
  · intro t ht
    haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    choose L hLt using fun n => hL n t ht
    have hC : CauchySeq L := by
      apply Metric.cauchySeq_iff.mpr
      intro e he
      have hU' := Metric.tendstoUniformlyOn_iff.mp (hU t) (e/3) (by positivity)
      obtain ⟨N,hN⟩ := eventually_atTop.mp hU'
      refine ⟨N,fun n hn m hm => ?_⟩
      have H : dist (L n) (L m) ≤ 2*(e/3) := by
        apply le_of_tendsto ((hLt n).dist (hLt m))
        filter_upwards [eventually_mem_nhdsWithin (a:=t) (s:=Iio t)] with s hs
        have hn' := hN n hn s (mem_Iic.mpr (mem_Iio.mp hs).le)
        have hm' := hN m hm s (mem_Iic.mpr (mem_Iio.mp hs).le)
        rw [dist_comm] at hn'
        linarith [(dist_triangle (F n s) (G s) (F m s))]
      linarith
    obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hC
    refine ⟨l,Metric.tendsto_nhds.mpr ?_⟩
    intro e he
    have hUn := Metric.tendstoUniformlyOn_iff.mp (hU t) (e/3) (by positivity)
    have hLn := Metric.tendsto_nhds.mp hl (e/3) (by positivity)
    obtain ⟨n,hn,hLn⟩ := (hUn.and hLn).exists
    filter_upwards [Metric.tendsto_nhds.mp (hLt n) (e/3) (by positivity),
      eventually_mem_nhdsWithin (a:=t) (s:=Iio t)] with s hs hst
    have hG := hn s (mem_Iic.mpr (mem_Iio.mp hst).le)
    linarith [dist_triangle (G s) (F n s) l,dist_triangle (F n s) (L n) l]
