-- Prove2me | solution 1 for RefractedLevy2010.Bridges.strictClockOuterContinuity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:01:43.648877+00:00
-- url     : https://prove2.me/submissions/6ee3e8f5-9062-4a36-8a2a-28ae81270b4b

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω) (l a : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hAnti : Antitone ε)
    (hLim : Tendsto ε atTop (𝓝 0)) :
    Antitone (fun n => lower U (l-ε n) ω) ∧
    Antitone (fun n => upper U (a+ε n) ω) ∧
    (⨅ n,lower U (l-ε n) ω) = lower U l ω ∧
    (⨅ n,upper U (a+ε n) ω) = upper U a ω := by
  have hL (s t : ℝ) (h : s ≤ t) : lower U t ω ≤ lower U s ω := by
    refine le_iInf₂ fun r hr => ?_
    exact (iInf_le _ r).trans (iInf_le _ ⟨hr.1,hr.2.trans_le h⟩)
  have hU (s t : ℝ) (h : s ≤ t) : upper U s ω ≤ upper U t ω := by
    refine le_iInf₂ fun r hr => ?_
    exact (iInf_le _ r).trans (iInf_le _ ⟨hr.1,h.trans_lt hr.2⟩)
  refine ⟨fun i j hij => hL _ _ (sub_le_sub_left (hAnti hij) _),
    fun i j hij => hU _ _ (add_le_add_right (hAnti hij) _),?_,?_⟩
  · apply le_antisymm
    · refine le_iInf₂ fun t ht => ?_
      have hh : 0 < l-U t ω := sub_pos.mpr ht.2
      obtain ⟨n,hn⟩ := ((tendsto_order.mp hLim).2 _ hh).exists
      have hn' : U t ω < l-ε n := by linarith
      exact (iInf_le _ n).trans ((iInf_le _ t).trans (iInf_le _ ⟨ht.1,hn'⟩))
    · exact le_iInf (fun n => hL _ _ (sub_le_self _ (hε n)))
  · apply le_antisymm
    · refine le_iInf₂ fun t ht => ?_
      have hh : 0 < U t ω-a := sub_pos.mpr ht.2
      obtain ⟨n,hn⟩ := ((tendsto_order.mp hLim).2 _ hh).exists
      have hn' : a+ε n < U t ω := by linarith
      exact (iInf_le _ n).trans ((iInf_le _ t).trans (iInf_le _ ⟨ht.1,hn'⟩))
    · exact le_iInf (fun n => hU _ _ (le_add_of_nonneg_right (hε n)))
