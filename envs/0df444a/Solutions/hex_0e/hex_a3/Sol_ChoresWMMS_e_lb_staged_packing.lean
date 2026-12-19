-- Prove2me | solution 1 for ChoresWMMS.e_lb_staged_packing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:42:59.453328+00:00
-- url     : https://prove2.me/submissions/72913f67-5c0a-4f8f-b615-dfeb4fb698f3

import Theorems.hex_ae.hex_e4.Thm_ChoresWMMS_e_lb_batch_packing

open Finset ChoresWMMS

theorem solution {B I : Type} [DecidableEq B] [Fintype I] [DecidableEq I] (cap : B → ℝ)
    (hcap : ∀ x, 0 ≤ cap x) (lev : I → ℕ) (Lmax : ℕ) (hlev : ∀ k, lev k ≤ Lmax)
    (S : ℕ → Finset B) (hS : Monotone S) (s : I → ℝ) (hs : ∀ k, 0 < s k) (η : ℕ → ℝ)
    (hη : ∀ k, s k ≤ η (lev k))
    (hcond : ∀ ℓ ≤ Lmax, ∑ k ∈ univ.filter (fun k => lev k ≤ ℓ), s k + (S ℓ).card * η ℓ ≤
      ∑ x ∈ S ℓ, cap x) :
    ∃ f : I → B, (∀ k, f k ∈ S (lev k)) ∧
      ∀ x, ∑ k ∈ univ.filter (fun k => f k = x), s k ≤ cap x := by
  classical
  -- if B is empty then I is empty
  rcases isEmpty_or_nonempty B with hB | ⟨⟨x0⟩⟩
  · have hI : IsEmpty I := by
      constructor; intro k
      have hc := hcond (lev k) (hlev k)
      have hSe : S (lev k) = ∅ := Finset.eq_empty_of_isEmpty _
      rw [hSe] at hc; simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero,
        Finset.sum_empty] at hc
      have : s k ≤ ∑ k' ∈ univ.filter (fun k' => lev k' ≤ lev k), s k' :=
        Finset.single_le_sum (f := s) (fun j _ => (hs j).le) (by simp)
      linarith [hs k]
    exact ⟨fun k => (hI.false k).elim, fun k => (hI.false k).elim, fun x => (hB.false x).elim⟩
  -- invariant: levels < L processed
  have main : ∀ L : ℕ, L ≤ Lmax + 1 → ∃ f : I → B, (∀ k, lev k < L → f k ∈ S (lev k)) ∧
      ∀ x, ∑ k ∈ univ.filter (fun k => lev k < L ∧ f k = x), s k ≤ cap x := by
    intro L
    induction L with
    | zero =>
      intro _
      refine ⟨fun _ => x0, fun k hk => absurd hk (Nat.not_lt_zero _), fun x => ?_⟩
      have he : univ.filter (fun k : I => lev k < 0 ∧ x0 = x) = ∅ := by ext k; simp
      rw [he, Finset.sum_empty]; exact hcap x
    | succ L ih =>
      intro hL
      obtain ⟨f, hfS, hfcap⟩ := ih (by omega)
      set Lo : B → ℝ := fun x => ∑ k ∈ univ.filter (fun k => lev k < L ∧ f k = x), s k with hLo
      set T := univ.filter (fun k : I => lev k = L) with hT
      set m := T.card
      let e : Fin m ≃ T := T.equivFin.symm
      have hLoS : ∑ x ∈ S L, Lo x = ∑ k ∈ univ.filter (fun k => lev k < L), s k := by
        simp only [hLo]
        rw [Finset.sum_comm' (t' := univ.filter (fun k => lev k < L)) (s' := fun k => {f k})]
        · apply Finset.sum_congr rfl; intro k _; simp
        · intro x k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, hk, rfl⟩; exact ⟨rfl, hk⟩
          · rintro ⟨rfl, hk⟩; exact ⟨hS (Nat.le_of_lt hk) (hfS k hk), hk, rfl⟩
      have hTsum : ∑ j, s (e j).1 = ∑ k ∈ T, s k := by
        rw [← Finset.sum_coe_sort T]; exact Equiv.sum_comp e (fun k : T => s k.1)
      have hsplit : ∑ k ∈ univ.filter (fun k => lev k ≤ L), s k =
          ∑ k ∈ univ.filter (fun k => lev k < L), s k + ∑ k ∈ T, s k := by
        rw [← Finset.sum_union]
        · congr 1; ext k; simp [hT, le_iff_lt_or_eq]
        · rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
      have hel : ∀ j, (e j).1 ∈ T := fun j => (e j).2
      obtain ⟨g, hgS, hg⟩ := e_lb_batch_packing (S L) cap (η L) m Lo (fun j => s (e j).1)
        (fun x _ => hfcap x)
        (fun j => ⟨hs _, by
          have := hη (e j).1; rwa [(Finset.mem_filter.mp (hel j)).2] at this⟩)
        (by have := hcond L (by omega); rw [hLoS, hTsum]; rw [hsplit] at this; linarith)
      -- new assignment
      let f' : I → B := fun k => if h : lev k = L then g (e.symm ⟨k, by simp [hT, h]⟩) else f k
      refine ⟨f', fun k hk => ?_, fun x => ?_⟩
      · by_cases h : lev k = L
        · simp only [f', dif_pos h]; rw [show S (lev k) = S L from congrArg S h]; exact hgS _
        · simp only [f', dif_neg h]; exact hfS k (by omega)
      · -- split the load
        have hload : ∑ k ∈ univ.filter (fun k => lev k < L + 1 ∧ f' k = x), s k =
            Lo x + ∑ j, (if g j = x then s (e j).1 else 0) := by
          have h1 : univ.filter (fun k => lev k < L + 1 ∧ f' k = x) =
              univ.filter (fun k => lev k < L ∧ f k = x) ∪ T.filter (fun k => f' k = x) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hT]
            constructor
            · rintro ⟨hk, hx⟩
              by_cases h : lev k = L
              · exact Or.inr ⟨h, hx⟩
              · left; refine ⟨by omega, ?_⟩; simpa [f', h] using hx
            · rintro (⟨hk, hx⟩ | ⟨h, hx⟩)
              · refine ⟨by omega, ?_⟩; simp [f', show lev k ≠ L by omega, hx]
              · exact ⟨by omega, hx⟩
          rw [h1, Finset.sum_union]
          · congr 1
            rw [Finset.sum_filter, ← Finset.sum_coe_sort T, ← Equiv.sum_comp e]
            apply Finset.sum_congr rfl; intro j _
            have hj : lev (e j).1 = L := (Finset.mem_filter.mp (hel j)).2
            have : f' (e j).1 = g j := by
              simp only [f', dif_pos hj]; congr 1; simp
            rw [this]
          · rw [Finset.disjoint_left]; intro k hk1 hk2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT] at hk1 hk2
            omega
        rw [hload]
        by_cases hx : x ∈ S L
        · exact hg x hx
        · have hLo0 : Lo x = 0 := by
            simp only [hLo]; apply Finset.sum_eq_zero; intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact absurd (hk.2 ▸ hS (Nat.le_of_lt hk.1) (hfS k hk.1)) hx
          have hg0 : ∑ j, (if g j = x then s (e j).1 else 0) = 0 := by
            apply Finset.sum_eq_zero; intro j _
            rw [if_neg]; intro hgx; exact hx (hgx ▸ hgS j)
          rw [hLo0, hg0, add_zero]; exact hcap x
  obtain ⟨f, hfS, hfcap⟩ := main (Lmax + 1) le_rfl
  refine ⟨f, fun k => hfS k (by have := hlev k; omega), fun x => ?_⟩
  have := hfcap x
  have heq : univ.filter (fun k => lev k < Lmax + 1 ∧ f k = x) = univ.filter (fun k => f k = x) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by have := hlev k; omega, h⟩
  rwa [heq] at this
