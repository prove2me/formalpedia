-- Prove2me | solution 1 for Mata2024.Bridges.rightContinuousDenseMonotoneExtension
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:46:20.53187+00:00
-- url     : https://prove2.me/submissions/bc3dfa5d-43dc-43e8-a9f4-3b22a28ffa5f

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (D : Set ℝ≥0) (g : ℝ≥0→ℝ)
    (hD : ∀ a b : ℝ≥0, a < b → ∃ d ∈ D, a < d ∧ d < b)
    (hG : MonotoneOn g D) (h0 : ∀ t ∈ D, 0 ≤ g t) :
    let V (t : ℝ≥0) := sInf (g '' (D ∩ Ioi t))
    Monotone V ∧ 0 ≤ V 0 ∧ (∀ t, ContinuousWithinAt V (Ici t) t) ∧
      ∀ (t : ℝ≥0) (u : ℕ→ℝ≥0),
        (∀ n, u n ∈ D ∧ t < u n) → Tendsto u atTop (𝓝 t) →
          Tendsto (g ∘ u) atTop (𝓝 (V t)) := by
  dsimp only
  let G (t : ℝ≥0) := g '' (D ∩ Ioi t)
  let V (t : ℝ≥0) := sInf (G t)
  have hn (t : ℝ≥0) : (G t).Nonempty := by
    obtain ⟨d,hd,htd,_⟩ := hD t (t+1) (lt_add_of_pos_right _ one_pos)
    exact ⟨g d,d,⟨hd,htd⟩,rfl⟩
  have hb (t : ℝ≥0) : BddBelow (G t) := by
    refine ⟨0,fun z hz => ?_⟩
    obtain ⟨d,hd,he⟩ := (show z ∈ g '' (D ∩ Ioi t) from hz)
    exact he ▸ h0 d hd.1
  have hu (t d : ℝ≥0) (hd : d ∈ D) (htd : t < d) : V t ≤ g d :=
    csInf_le (hb t) (mem_image_of_mem g ⟨hd,htd⟩)
  have hd (t s : ℝ≥0) (hs : s ∈ D) (hst : s ≤ t) : g s ≤ V t := by
    apply le_csInf (hn _)
    intro z hz
    obtain ⟨u,hu,he⟩ := (show z ∈ g '' (D ∩ Ioi t) from hz)
    exact he ▸ hG hs hu.1 (hst.trans hu.2.le)
  have hm : Monotone V := by
    intro t u htu
    apply le_csInf (hn u)
    intro z hz
    obtain ⟨d,hd,he⟩ := (show z ∈ g '' (D ∩ Ioi u) from hz)
    exact he ▸ hu t d hd.1 (htu.trans_lt hd.2)
  have hpos : 0 ≤ V 0 := by
    apply le_csInf (hn 0)
    intro z hz
    obtain ⟨d,hd,he⟩ := (show z ∈ g '' (D ∩ Ioi (0:ℝ≥0)) from hz)
    exact he ▸ h0 d hd.1
  have near (t : ℝ≥0) (ε : ℝ) (he : 0 < ε) : ∃ d ∈ D, t < d ∧ g d < V t+ε := by
    have H : V t < V t+ε := lt_add_of_pos_right _ he
    obtain ⟨z,hz,h⟩ := (csInf_lt_iff (hb t) (hn t)).mp H
    obtain ⟨d,hd,he⟩ := (show z ∈ g '' (D ∩ Ioi t) from hz)
    exact ⟨d,hd.1,hd.2,he.symm ▸ h⟩
  refine ⟨hm,hpos,?_,?_⟩
  · intro t
    rw [Metric.continuousWithinAt_iff]
    intro ε he
    obtain ⟨d,hD,hdt,hg⟩ := near t ε he
    let δ := (d:ℝ)-(t:ℝ)
    have hδ : 0 < δ := sub_pos.mpr (by exact_mod_cast hdt)
    refine ⟨δ,hδ,fun u hut hdist => ?_⟩
    have hd' : u < d := by
      change dist u t < δ at hdist
      rw [NNReal.dist_eq,abs_lt] at hdist
      exact_mod_cast (show (u:ℝ) < d by dsimp [δ] at hdist; linarith [hdist.2])
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hm hut))]
    linarith [hu u d hD hd',hg]
  · intro t u hu' ht
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨d,hD,hdt,hg⟩ := near t ε he
    filter_upwards [ht.eventually_lt_const hdt] with n hn
    have hl := hu t (u n) (hu' n).1 (hu' n).2
    have hh := hG (hu' n).1 hD hn.le
    change dist (g (u n)) (V t) < ε
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
