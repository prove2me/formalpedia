-- Prove2me | solution 1 for MultidimBFM.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:59:09.849483+00:00
-- url     : https://prove2.me/submissions/38560099-3648-4abf-8c59-08918d87e9f3

import Mathlib
import Definitions.hex_a2.hex_fb.Def_MultidimBFM_SecondOpt
open MultidimBFM

theorem solution {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (B : ℝ)
    (hB : 0 ≤ B) (c : Profile n k) (hc : InClass C c) :
    ∃ i S, InSecondOptFamily owner v B c i S ∧ c i S ≤ B := by
  classical
  have hzero : totalCost owner c ∅ = 0 := by
    simp only [totalCost, Finset.empty_inter]
    exact Finset.sum_eq_zero fun i _ => (hC i _ (hc i)).2.1
  let F := optI owner v B c
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ F
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let T := Finset.univ.filter (fun i => F i = F a)
  have ht : T.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let i := T.max' ht
  have hi : F i = F a := (Finset.mem_filter.mp (T.max'_mem ht)).2
  let D := (G owner i).powerset.filter (fun S => totalCost owner c S ≤ B)
  have hd : D.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), hzero.trans_le hB⟩⟩
  obtain ⟨S, hS, hval⟩ := Finset.exists_mem_eq_sup' hd v
  have he : F i = v S := by
    change fmax D v = _
    rw [fmax, dif_pos hd, hval]
  obtain ⟨hsub, hb⟩ := Finset.mem_filter.mp hS
  refine ⟨i, S, ⟨Finset.mem_powerset.mp hsub, ?_, ?_⟩, ?_⟩
  · intro j _
    exact (ha j (Finset.mem_univ _)).trans_eq (hi.symm.trans he)
  · intro j hj
    have hne : F j ≠ F a := fun h => hj.not_ge
      (Finset.le_max' T j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    exact (lt_of_le_of_ne (ha j (Finset.mem_univ _)) hne).trans_eq (hi.symm.trans he)
  · rw [(hC i _ (hc i)).1 S]
    refine le_trans (Finset.single_le_sum
      (f := fun j => c j (S ∩ G owner j)) ?_ (Finset.mem_univ i)) hb
    intro j _
    have h := hC j _ (hc j)
    exact h.2.1.symm.trans_le (h.2.2 _ _ (Finset.empty_subset _))
