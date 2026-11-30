-- Prove2me | solution 1 for CrossLearnCB.UCB1CL.Supplement.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:10:15.873416+00:00
-- url     : https://prove2.me/submissions/1efc79ca-980d-4d0e-8c80-f3d3ed9775f6

import Mathlib
import Definitions.hex_2f.hex_f5.Def_CrossLearnCB_UCB1CL_Supplement_AcyclicNumber

open CrossLearnCB
open CrossLearnCB.UCB1CL
open CrossLearnCB.UCB1CL.Supplement

open Classical in
/-- Lemma 1, p. 13: for a finite directed graph `H` with all self-loops, `λ(H)` is the least
upper bound of `Σ_v f(v) / Σ_{w ∈ I(v)} f(w)` over all nonnegative weights `f`, where
`I(v) = {w | w → v}`. -/
theorem solution {V : Type*} [Fintype V] (H : V → V → Prop) (hH : ∀ v, H v v) :
    IsLUB {x : ℝ | ∃ f : V → ℝ, (∀ v, 0 ≤ f v) ∧
        x = ∑ v, f v / ∑ w ∈ Finset.univ.filter (fun w => H w v), f w}
      (maxAcyclicNumber H : ℝ) := by
        classical
        have hbdd : BddAbove {r : ℕ | ∃ v : Fin r → V, Function.Injective v ∧
            ∀ i j : Fin r, j < i → ¬ H (v i) (v j)} := by
          refine ⟨Fintype.card V, ?_⟩
          rintro r ⟨v, hv, -⟩
          simpa using Fintype.card_le_of_injective v hv
        have hmem : maxAcyclicNumber H ∈ {r : ℕ | ∃ v : Fin r → V, Function.Injective v ∧
            ∀ i j : Fin r, j < i → ¬ H (v i) (v j)} := by
          refine Nat.sSup_mem ⟨0, ?_⟩ hbdd
          exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
        constructor
        · rintro x ⟨f, hf, rfl⟩
          have key : ∀ S : Finset V, ∃ r : ℕ, ∃ v : Fin r → V, Function.Injective v ∧ (∀ i, v i ∈ S) ∧
              (∀ i j : Fin r, j < i → ¬ H (v i) (v j)) ∧
              ∑ u ∈ S, f u / ∑ w ∈ S.filter (fun w => H w u), f w ≤ (r : ℝ) := by
            intro S
            induction S using Finset.strongInduction with
            | H S ih =>
              rcases S.eq_empty_or_nonempty with rfl | hne
              · exact ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
              · obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image S
                  (fun u => ∑ w ∈ S.filter (fun w => H w u), f w) hne
                have hss : S.filter (fun w => ¬ H w v0) ⊂ S := by
                  refine (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2 ⟨v0, hv0, ?_⟩
                  simp [hH]
                obtain ⟨r, v, hinj, hvS, hac, hsum⟩ := ih _ hss
                refine ⟨r + 1, Fin.cons v0 v, ?_, ?_, ?_, ?_⟩
                · rw [Fin.cons_injective_iff]
                  refine ⟨?_, hinj⟩
                  rintro ⟨i, hi⟩
                  have := (Finset.mem_filter.1 (hvS i)).2
                  rw [hi] at this
                  exact this (hH v0)
                · intro i
                  refine Fin.cases ?_ (fun i => ?_) i
                  · simpa using hv0
                  · simpa using (Finset.mem_filter.1 (hvS i)).1
                · intro i
                  refine Fin.cases ?_ (fun i => ?_) i
                  · intro j hj
                    exact absurd hj (Fin.not_lt_zero j)
                  · intro j
                    refine Fin.cases ?_ (fun j => ?_) j
                    · intro _
                      simpa using (Finset.mem_filter.1 (hvS i)).2
                    · intro hj
                      simpa using hac i j (Fin.succ_lt_succ_iff.1 hj)
                · rw [← Finset.sum_filter_add_sum_filter_not S (fun w => H w v0)]
                  have h0 : 0 ≤ ∑ w ∈ S.filter (fun w => H w v0), f w :=
                    Finset.sum_nonneg fun w _ => hf w
                  have h1 : ∑ u ∈ S.filter (fun w => H w v0),
                      f u / ∑ w ∈ S.filter (fun w => H w u), f w ≤ 1 := by
                    rcases h0.eq_or_lt with h0 | h0
                    · have hz : ∀ u ∈ S.filter (fun w => H w v0), f u = 0 :=
                        (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hf w)).1 h0.symm
                      rw [Finset.sum_eq_zero]
                      · exact zero_le_one
                      · intro u hu
                        rw [hz u hu, zero_div]
                    · calc _ ≤ ∑ u ∈ S.filter (fun w => H w v0),
                          f u / ∑ w ∈ S.filter (fun w => H w v0), f w := by
                            refine Finset.sum_le_sum fun u hu => ?_
                            exact div_le_div_of_nonneg_left (hf u) h0
                              (hmin u (Finset.mem_filter.1 hu).1)
                        _ = 1 := by rw [← Finset.sum_div, div_self h0.ne']
                  have h2 : ∑ u ∈ S.filter (fun w => ¬ H w v0),
                      f u / ∑ w ∈ S.filter (fun w => H w u), f w ≤ r := by
                    refine le_trans (Finset.sum_le_sum fun u hu => ?_) hsum
                    rcases (hf u).eq_or_lt with h | h
                    · rw [← h, zero_div, zero_div]
                    · refine div_le_div_of_nonneg_left (hf u) ?_ ?_
                      · exact lt_of_lt_of_le h (Finset.single_le_sum (f := f) (fun w _ => hf w)
                          (Finset.mem_filter.2 ⟨hu, hH u⟩))
                      · exact Finset.sum_le_sum_of_subset_of_nonneg
                          (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
                          (fun w _ _ => hf w)
                  push_cast
                  linarith
          obtain ⟨r, v, hinj, -, hac, hsum⟩ := key Finset.univ
          have hr : r ≤ maxAcyclicNumber H := le_csSup hbdd ⟨v, hinj, hac⟩
          exact hsum.trans (by exact_mod_cast hr)
        · intro b hb
          obtain ⟨v, hinj, hac⟩ := hmem
          generalize maxAcyclicNumber H = r at v hinj hac ⊢
          have key : ∀ M : ℝ, 1 < M → (r : ℝ) * (1 - 1 / M) ≤ b := by
            intro M hM
            have hM0 : 0 < M := by linarith
            let f : V → ℝ := fun w => ∑ j : Fin r, if v j = w then M ^ (j : ℕ) else 0
            have hf : ∀ w, 0 ≤ f w := fun w => Finset.sum_nonneg fun j _ => by
              split_ifs
              · positivity
              · exact le_rfl
            have hfv : ∀ i, f (v i) = M ^ (i : ℕ) := by
              intro i
              simp [f, hinj.eq_iff]
            have hd : ∀ i : Fin r, ∑ w ∈ Finset.univ.filter (fun w => H w (v i)), f w
                ≤ ∑ j ∈ Finset.range ((i : ℕ) + 1), M ^ j := by
              intro i
              have e : ∑ w ∈ Finset.univ.filter (fun w => H w (v i)), f w
                  = ∑ j : Fin r, if H (v j) (v i) then M ^ (j : ℕ) else 0 := by
                simp only [f]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_ite_eq]
                simp
              rw [e, ← Finset.sum_filter]
              have hinj' : Set.InjOn (fun j : Fin r => (j : ℕ))
                  (Finset.univ.filter (fun j : Fin r => H (v j) (v i)) : Set (Fin r)) :=
                fun a _ b _ h => Fin.ext h
              rw [← Finset.sum_image (f := fun n : ℕ => M ^ n) hinj']
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => by positivity)
              intro n hn
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hn
              have hj' := (Finset.mem_filter.1 hj).2
              have : j ≤ i := by
                by_contra hlt
                exact hac j i (not_le.1 hlt) hj'
              exact Finset.mem_range.2 (Nat.lt_succ_of_le this)
            have hterm : ∀ i : Fin r, 1 - 1 / M ≤
                f (v i) / ∑ w ∈ Finset.univ.filter (fun w => H w (v i)), f w := by
              intro i
              have hp : 0 < M ^ (i : ℕ) := by positivity
              have hpos : 0 < ∑ w ∈ Finset.univ.filter (fun w => H w (v i)), f w := by
                have h1 : f (v i) ≤ ∑ w ∈ Finset.univ.filter (fun w => H w (v i)), f w :=
                  Finset.single_le_sum (f := f) (fun w _ => hf w)
                    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hH (v i)⟩)
                rw [hfv] at h1
                linarith
              rw [le_div_iff₀ hpos, hfv]
              have hg : (∑ j ∈ Finset.range ((i : ℕ) + 1), M ^ j) * (M - 1) = M ^ ((i : ℕ) + 1) - 1 :=
                geom_sum_mul M _
              have hM1 : 1 - 1 / M = (M - 1) / M := by field_simp
              rw [hM1, div_mul_eq_mul_div, div_le_iff₀ hM0]
              have := mul_le_mul_of_nonneg_left (hd i) (by linarith : 0 ≤ M - 1)
              rw [pow_succ] at hg
              linarith
            have hb' := hb ⟨f, hf, rfl⟩
            refine le_trans ?_ hb'
            calc (r : ℝ) * (1 - 1 / M) = ∑ i : Fin r, (1 - 1 / M) := by simp [mul_sub]
              _ ≤ ∑ i : Fin r, f (v i) / ∑ w ∈ Finset.univ.filter (fun w => H w (v i)), f w :=
                  Finset.sum_le_sum fun i _ => hterm i
              _ = ∑ u ∈ Finset.univ.image v, f u / ∑ w ∈ Finset.univ.filter (fun w => H w u), f w := by
                  rw [Finset.sum_image (fun a _ b _ h => hinj h)]
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun u _ _ => div_nonneg (hf u) (Finset.sum_nonneg fun w _ => hf w))
          by_contra hlt
          rw [not_le] at hlt
          have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          have hδ : 0 < (r : ℝ) - b := by linarith
          have hM := key ((r : ℝ) / ((r : ℝ) - b) + 2) (by
            have := div_nonneg hr hδ.le
            linarith)
          have hq : 0 ≤ (r : ℝ) / ((r : ℝ) - b) := div_nonneg hr hδ.le
          set q := (r : ℝ) / ((r : ℝ) - b) with hqdef
          have hrq : (r : ℝ) = q * ((r : ℝ) - b) := by rw [hqdef]; field_simp
          have h3 : (r : ℝ) * (1 / (q + 2)) < (r : ℝ) - b := by
            rw [mul_one_div, div_lt_iff₀ (by linarith)]
            nlinarith
          linarith [mul_sub (r : ℝ) 1 (1 / (q + 2))]
