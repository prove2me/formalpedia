-- Prove2me | solution 1 for MetricTSPSublinear.hull_shortening_le_cutLP
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:23:05.56751+00:00
-- url     : https://prove2.me/submissions/b6170842-8ccf-4c80-bcae-4d31734b87af

import Mathlib
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_39.hex_83.Def_MetricTSPSublinear_treeDist
import Definitions.hex_f3.hex_27.Def_MetricTSPSublinear_hull
import Definitions.hex_9b.hex_8a.Def_MetricTSPSublinear_IsDualFeasible
import Theorems.hex_31.hex_0f.Thm_MetricTSPSublinear_cutLP_weak_duality

open MetricTSPSublinear
open scoped Classical

theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (E : Finset (Sym2 (Fin n))) (w' : Sym2 (Fin n) → ℝ) (hw : ∀ e ∈ E, 0 ≤ w' e) (S : Finset (Fin n))
    (hdom : ∀ u ∈ S, ∀ v ∈ S, treeDist E w' u v ≤ d u v) :
    ∑ e ∈ hull E S, w' e ≤ cutLP d S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hH : hull E (∅ : Finset (Fin n)) = ∅ := by
      unfold hull; ext e; simp
    rw [hH, Finset.sum_empty]
    have := cutLP_weak_duality d hd ∅ (fun _ => 0) ⟨fun _ => le_rfl, fun _ _ => rfl, fun u hu => by simp at hu⟩
    simpa using this
  set H : Sym2 (Fin n) → SimpleGraph (Fin n) :=
    fun e => SimpleGraph.fromEdgeSet ((E : Set (Sym2 (Fin n))) \ {e}) with hH
  set side : Sym2 (Fin n) → Finset (Fin n) :=
    fun e => S.filter (fun v => ¬ (H e).Reachable x₀ v) with hside
  set y : Finset (Fin n) → ℝ := fun A => ∑ e ∈ hull E S, if side e = A then w' e else 0 with hy
  have hhullE : ∀ e ∈ hull E S, e ∈ E := fun e he => (Finset.mem_filter.mp he).1
  have hx₀side : ∀ e, x₀ ∉ side e := by intro e; simp [hside]
  have hne : ∀ e ∈ hull E S, (side e).Nonempty := by
    intro e he
    obtain ⟨_, s, hs, t, ht, hst⟩ := Finset.mem_filter.mp he
    unfold pathEdges at hst
    have hnr : ¬ (H e).Reachable s t := (Finset.mem_filter.mp hst).2
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have hrs : (H e).Reachable x₀ s := by
      by_contra h
      have : s ∈ side e := by simp [hside, hs, h]
      rw [hcon] at this; simp at this
    have hrt : (H e).Reachable x₀ t := by
      by_contra h
      have : t ∈ side e := by simp [hside, ht, h]
      rw [hcon] at this; simp at this
    exact hnr (hrs.symm.trans hrt)
  have hfeas : IsDualFeasible d S y := by
    refine ⟨fun A => Finset.sum_nonneg (fun e he => by split_ifs <;> simp [hw e (hhullE e he)]), ?_, ?_⟩
    · intro A hA
      apply Finset.sum_eq_zero
      intro e he
      rw [if_neg]
      rintro rfl
      exact hA ⟨Finset.filter_subset _ _, hne e he, fun h => hx₀side e (h ▸ hx₀)⟩
    · intro u hu v hv _
      simp only [hy]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      calc ∑ e ∈ hull E S, (if ¬ (u ∈ side e ↔ v ∈ side e) then w' e else 0)
          = ∑ e ∈ (hull E S).filter (fun e => ¬ (u ∈ side e ↔ v ∈ side e)), w' e := by
            rw [Finset.sum_filter]
        _ ≤ ∑ e ∈ pathEdges E u v, w' e := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro e he
              rw [Finset.mem_filter] at he
              unfold pathEdges
              rw [Finset.mem_filter]
              refine ⟨hhullE e he.1, fun hr => he.2 ?_⟩
              simp only [hside, Finset.mem_filter, hu, hv, true_and]
              exact not_congr ⟨fun h => h.trans hr, fun h => h.trans hr.symm⟩
            · intro e he _
              unfold pathEdges at he
              exact hw e (Finset.mem_filter.mp he).1
        _ = treeDist E w' u v := rfl
        _ ≤ d u v := hdom u hu v hv
  have hval : ∑ A, y A = ∑ e ∈ hull E S, w' e := by
    simp only [hy]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]
  rw [← hval]
  exact cutLP_weak_duality d hd S y hfeas
