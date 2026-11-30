-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.claim_4_1_tight_singletons
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:45:08.680053+00:00
-- url     : https://prove2.me/submissions/f2b290c1-530f-4a78-8932-b628911dcfce

import Mathlib
import Theorems.hex_79.hex_6a.Thm_DirectedGlobalMincut_Sampling_demand_flow_projection
import Theorems.hex_5d.hex_e9.Thm_DirectedGlobalMincut_Sampling_claim_4_1

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace C41T

variable {n m : ℕ}

theorem main (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (q : Fin m → ℝ) (g : (WarmNode r T × WarmNode r T) → ℝ)
    (hg : DemandFlow (warmNetwork G r T q) g) (v : Fin n) (hv : v ≠ r) :
    cutWeight G (fun e => incidence T e + warmProjection G r T g e) {v} = 2 := by
  obtain ⟨h0, hin, _, _⟩ := demand_flow_projection G r T q g hg
  have hlow := claim_4_1 G r T hT q g hg {v} ⟨Finset.singleton_nonempty v, by simpa using Ne.symm hv⟩
  apply le_antisymm _ hlow
  have huniq : ∃! a, a ∈ T ∧ G.head a = v := by
    obtain ⟨A, hvv, hr, ha⟩ := hT
    subst hr ha
    exact A.inDeg_one v (by simp [hvv]) hv
  unfold cutWeight
  rw [Finset.sum_add_distrib]
  have hTc : ∑ e ∈ G.enteringArcs {v}, incidence T e ≤ 1 := by
    unfold incidence
    rw [Finset.sum_boole]
    obtain ⟨a, _, ha⟩ := huniq
    have : ((G.enteringArcs {v}).filter (fun e => e ∈ T)).card ≤ 1 := by
      apply Finset.card_le_one.2
      intro x hx y hy
      simp only [Finset.mem_filter, Digraph.enteringArcs, Finset.mem_singleton] at hx hy
      exact (ha x ⟨hx.2, hx.1.2.2⟩).trans (ha y ⟨hy.2, hy.1.2.2⟩).symm
    exact_mod_cast this
  have hhc : ∑ e ∈ G.enteringArcs {v}, warmProjection G r T g e ≤ 1 := by
    rw [← hin v hv]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro e he
      simp only [Digraph.enteringArcs, Finset.mem_filter, Finset.mem_singleton] at he
      exact Finset.mem_filter.2 ⟨he.1, he.2.2⟩
    · intro e _ _; exact h0 e
  linarith

end C41T

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (q : Fin m → ℝ) (g : (WarmNode r T × WarmNode r T) → ℝ)
    (hg : DemandFlow (warmNetwork G r T q) g) (v : Fin n) (hv : v ≠ r) :
    cutWeight G (fun e => incidence T e + warmProjection G r T g e) {v} = 2 :=
  C41T.main G r T hT q g hg v hv
