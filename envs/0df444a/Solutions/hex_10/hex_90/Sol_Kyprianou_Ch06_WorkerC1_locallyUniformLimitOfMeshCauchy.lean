-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.locallyUniformLimitOfMeshCauchy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:38:40.044684+00:00
-- url     : https://prove2.me/submissions/199f3ca0-8150-4de0-a649-435bc04853d4

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (A : Nat → NNReal → Omega → NNReal)
    (h : ∀ᵐ w ∂P, ∀ b : NNReal, ∀ e : Real, 0 < e →
      ∃ N : Nat, ∀ n m : Nat, N ≤ n → N ≤ m → ∀ t : NNReal, t ≤ b →
        dist (A n t w) (A m t w) < e) :
    ∃ L : NNReal → Omega → NNReal, ∀ᵐ w ∂P, ∀ b : NNReal, ∀ e : Real, 0 < e →
      ∃ N : Nat, ∀ n ≥ N, ∀ t : NNReal, t ≤ b → dist (A n t w) (L t w) < e := by
  classical
  let L (t : NNReal) (w : Omega) : NNReal :=
    if h : ∃ x : NNReal, Tendsto (fun n => A n t w) atTop (nhds x) then Classical.choose h else 0
  refine ⟨L,?_⟩
  filter_upwards [h] with w hw
  have hL (t : NNReal) : Tendsto (fun n => A n t w) atTop (nhds (L t w)) := by
    have hC : CauchySeq (fun n => A n t w) := by
      apply Metric.cauchySeq_iff.mpr
      intro e he
      obtain ⟨N,hN⟩ := hw t e he
      exact ⟨N,fun n hn m hm => hN n m hn hm t le_rfl⟩
    have hex : ∃ x : NNReal, Tendsto (fun n => A n t w) atTop (nhds x) :=
      cauchySeq_tendsto_of_complete hC
    simp only [L,dif_pos hex]
    exact Classical.choose_spec hex
  intro b e he
  obtain ⟨N,hN⟩ := hw b (e/2) (by positivity)
  refine ⟨N,?_⟩
  intro n hn t ht
  have hle : dist (A n t w) (L t w) ≤ e/2 := by
    apply le_of_tendsto (tendsto_const_nhds.dist (hL t))
    exact eventually_atTop.mpr ⟨N,fun m hm => (hN n m hn hm t ht).le⟩
  linarith
