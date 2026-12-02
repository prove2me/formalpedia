-- Prove2me | solution 1 for HZTractability.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:53:41.503549+00:00
-- url     : https://prove2.me/submissions/9ee36ac7-35a9-460c-b099-20f8d1010fb5

import Mathlib
import Definitions.hex_c4.hex_32.Def_HZTractability_IsNormAddEq
import Definitions.hex_d3.hex_db.Def_HZTractability_IsUnitBundle

section
namespace HZTractability.Dev.L23

open Finset

theorem move_sum {G : Type} [Fintype G] [DecidableEq G] (S : Finset G) (j0 : G) (hj0 : j0 ∈ S)
    (y w : G → ℝ) (hw : ∀ j ∈ S, w j = w j0) :
    ∑ j, w j * (fun j => if j = j0 then ∑ k ∈ S, y k else if j ∈ S then 0 else y j) j
      = ∑ j, w j * y j := by
  rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S (fun j => w j * y j)]
  congr 1
  · rw [Finset.sum_eq_single_of_mem j0 hj0 (fun b hb hne => by simp [hne, hb])]
    have : ∑ j ∈ S, w j * y j = ∑ j ∈ S, w j0 * y j :=
      Finset.sum_congr rfl (fun j hj => by rw [hw j hj])
    rw [this, ← Finset.mul_sum]
    simp
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjS : j ∉ S := (Finset.mem_compl.mp hj)
    have : j ≠ j0 := fun h => hjS (h ▸ hj0)
    simp [this, hjS]

end HZTractability.Dev.L23

namespace HZTractability

open Dev.L23 in
theorem chk_lemma_2_3 {B G : Type} [Fintype B] [Fintype G] [DecidableEq G] (u : B → G → ℝ)
    (hu : ∀ i j, 0 ≤ u i j ∧ u i j ≤ 1) (ε : ℝ) (hε : 0 ≤ ε)
    (x : B → G → ℝ) (p : G → ℝ) (S : Finset G) (hS : S.Nonempty)
    (hgrp : ∀ i, ∀ j ∈ S, ∀ k ∈ S, u i j = u i k)
    (heq : IsNormAddEq u ε x p) :
    IsNormAddEq u ε x (fun j => if j ∈ S then S.inf' hS p else p j) ∧
      S.inf' hS (fun j => if j ∈ S then S.inf' hS p else p j) = S.inf' hS p ∧
      ∀ (T : Finset G) (hT : T.Nonempty), Disjoint S T →
        T.inf' hT (fun j => if j ∈ S then S.inf' hS p else p j) = T.inf' hT p := by
  obtain ⟨hx, hp, hz, hr, hc, hsp, hopt⟩ := heq
  obtain ⟨j0, hj0, hmin⟩ := Finset.exists_mem_eq_inf' hS p
  have hm0 : 0 ≤ S.inf' hS p := Finset.le_inf' hS p (fun j _ => hp j)
  have hle : ∀ j, (if j ∈ S then S.inf' hS p else p j) ≤ p j := by
    intro j
    split_ifs with h
    · exact Finset.inf'_le p h
    · exact le_rfl
  refine ⟨⟨hx, ?_, ?_, hr, hc, ?_, ?_⟩, ?_, ?_⟩
  · intro j; dsimp only; split_ifs
    · exact hm0
    · exact hp j
  · obtain ⟨j, hj⟩ := hz
    by_cases hjS : j ∈ S
    · have : S.inf' hS p = 0 := le_antisymm (hj ▸ Finset.inf'_le p hjS) hm0
      exact ⟨j0, by simp [hj0, this]⟩
    · exact ⟨j, by simp [hjS, hj]⟩
  · intro i
    refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) (hsp i)
    exact mul_le_mul_of_nonneg_right (hle j) (hx i j)
  · intro i y ⟨hy0, hy1, hy2⟩
    set y' : G → ℝ := fun j => if j = j0 then ∑ k ∈ S, y k else if j ∈ S then 0 else y j with hy'
    have hSnn : 0 ≤ ∑ k ∈ S, y k := Finset.sum_nonneg (fun k _ => hy0 k)
    have h1 : ∀ w : G → ℝ, (∀ j ∈ S, w j = w j0) → ∑ j, w j * y' j = ∑ j, w j * y j :=
      fun w hw => move_sum S j0 hj0 y w hw
    have hb : IsUnitBundle p y' := by
      refine ⟨?_, ?_, ?_⟩
      · intro j; simp only [hy']; split_ifs
        · exact hSnn
        · exact le_rfl
        · exact hy0 j
      · have := h1 (fun _ => 1) (fun _ _ => rfl)
        simpa [hy1] using this
      · have h2 := h1 (fun j => if j ∈ S then S.inf' hS p else p j) (by
          intro j hj; simp [hj, hj0])
        have h3 : ∑ j, p j * y' j = ∑ j, (if j ∈ S then S.inf' hS p else p j) * y' j := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases h : j = j0
          · subst h; simp [hj0, hmin]
          · by_cases hjS : j ∈ S
            · simp [hy', h, hjS]
            · simp [hjS]
        rw [h3, h2]; exact hy2
    have := hopt i y' hb
    have h4 := h1 (fun j => u i j) (fun j hj => hgrp i j hj j0 hj0)
    rw [h4] at this
    exact this
  · refine (Finset.inf'_congr hS rfl (fun j hj => if_pos hj)).trans ?_
    simp
  · intro T hT hd
    refine Finset.inf'_congr hT rfl (fun j hj => ?_)
    exact if_neg (fun h => Finset.disjoint_left.mp hd h hj)

end HZTractability
end

theorem solution : type_of% @HZTractability.chk_lemma_2_3 := @HZTractability.chk_lemma_2_3
