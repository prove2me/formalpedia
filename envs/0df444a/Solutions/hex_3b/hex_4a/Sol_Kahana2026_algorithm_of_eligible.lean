-- Prove2me | solution 1 for Kahana2026.algorithm_of_eligible
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:34:16.116211+00:00
-- url     : https://prove2.me/submissions/648bf298-32c1-46f6-9c62-282e8439246c

import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
import Mathlib
namespace Kahana2026

open Finset

theorem _root_.solution {I : Type} [Fintype I] [Nonempty I] {m : ℕ} [NeZero m]
    {A : Fin m → Type} [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)]
    (u : I → (t : Fin m) → A t → ℝ) (hu : ∀ i t a, 0 ≤ u i t a)
    (order : List (Outcome A)) (hall : ∀ c, c ∈ order) (hex : ∃ c, Eligible u c) :
    ∃ c, algorithm u order = some c ∧ Eligible u c ∧
      (∀ b, Eligible u b → welfare u b ≤ welfare u c) ∧
      (∃ l r, order = l ++ c :: r ∧ ∀ b ∈ l, Eligible u b → welfare u b < welfare u c) ∧
      Prop1 u c ∧ RRS u c ∧ PO u c := by
  have hscan : ∀ {X : Type} (elig : X → Prop) [DecidablePred elig] (score : X → ℝ)
      (xs : List X),
      (scan elig score xs = none ↔ ∀ x ∈ xs, ¬ elig x) ∧
      ∀ c, scan elig score xs = some c →
        c ∈ xs ∧ elig c ∧ (∀ b ∈ xs, elig b → score b ≤ score c) ∧
        ∃ l r, xs = l ++ c :: r ∧ ∀ b ∈ l, elig b → score b < score c := by
    intro X elig _ score xs
    have hstep : ∀ (ys : List X) (x : X),
        scan elig score (ys ++ [x]) = step elig score (scan elig score ys) x := by
      intro ys x; simp [scan, List.foldl_append]
    induction xs using List.reverseRecOn with
    | nil => simp [scan]
    | append_singleton ys x ih =>
      obtain ⟨ih1, ih2⟩ := ih
      rw [hstep]
      by_cases hx : elig x
      · cases hr : scan elig score ys with
        | none =>
          have hall := ih1.1 hr
          simp only [step, hx, ↓reduceIte]
          refine ⟨⟨fun h => absurd h (by simp), fun h => absurd hx (h x (by simp))⟩, ?_⟩
          intro c hc
          simp only [Option.some.injEq] at hc
          subst hc
          refine ⟨by simp, hx, ?_, ys, [], by simp, fun b hb hbe => absurd hbe (hall b hb)⟩
          intro b hb hbe
          rcases List.mem_append.1 hb with hb | hb
          · exact absurd hbe (hall b hb)
          · simp at hb; subst hb; exact le_rfl
        | some y =>
          obtain ⟨hy1, hy2, hy3, l, r, hyl, hyr⟩ := ih2 y hr
          by_cases hlt : score y < score x
          · simp only [step, hx, hlt, ↓reduceIte]
            refine ⟨⟨fun h => absurd h (by simp), fun h => absurd hx (h x (by simp))⟩, ?_⟩
            intro c hc
            simp only [Option.some.injEq] at hc
            subst hc
            refine ⟨by simp, hx, ?_, ys, [], by simp,
              fun b hb hbe => lt_of_le_of_lt (hy3 b hb hbe) hlt⟩
            intro b hb hbe
            rcases List.mem_append.1 hb with hb | hb
            · exact (hy3 b hb hbe).trans hlt.le
            · simp at hb; subst hb; exact le_rfl
          · simp only [step, hx, hlt, ↓reduceIte]
            refine ⟨⟨fun h => absurd h (by simp), fun h => absurd hx (h x (by simp))⟩, ?_⟩
            intro c hc
            simp only [Option.some.injEq] at hc
            subst hc
            refine ⟨List.mem_append_left _ hy1, hy2, ?_, l, r ++ [x], by simp [hyl], hyr⟩
            intro b hb hbe
            rcases List.mem_append.1 hb with hb | hb
            · exact hy3 b hb hbe
            · simp at hb; subst hb; exact not_lt.1 hlt
      · simp only [step, hx, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · rw [ih1]
          constructor
          · intro h b hb
            rcases List.mem_append.1 hb with hb | hb
            · exact h b hb
            · simp at hb; subst hb; exact hx
          · intro h b hb; exact h b (List.mem_append_left _ hb)
        · intro c hc
          obtain ⟨hy1, hy2, hy3, l, r, hyl, hyr⟩ := ih2 c hc
          refine ⟨List.mem_append_left _ hy1, hy2, ?_, l, r ++ [x], by simp [hyl], hyr⟩
          intro b hb hbe
          rcases List.mem_append.1 hb with hb | hb
          · exact hy3 b hb hbe
          · simp at hb; subst hb; exact absurd hbe hx
  have hsuff : ∀ (i : I) (c : Outcome A), tau u i ≤ util u i c → Prop1At u i c ∧ RRSAt u i c := by
    intro i c hc
    have hpk : ∀ t, 0 ≤ peak u i t := fun t => by
      unfold peak
      exact le_trans (hu i t (Classical.arbitrary _)) (Finset.le_sup' (u i t) (Finset.mem_univ _))
    have hpre : pre (rv u i) m = ∑ t, peak u i t := by
      unfold pre rv
      rw [Finset.sum_range (fun j => if h : j < m then peak u i (ranking u i ⟨j, h⟩) else 0)]
      simp only [Fin.is_lt, dite_true, Fin.eta]
      exact Equiv.sum_comp (ranking u i) (peak u i)
    have hn1 : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
    have hPS : (Fintype.card I : ℝ) * propShare u i = ∑ t, peak u i t := by
      unfold propShare; field_simp
    have hP0 : 0 ≤ propShare u i := by
      unfold propShare; exact div_nonneg (Finset.sum_nonneg fun t _ => hpk t) (Nat.cast_nonneg _)
    have hτr : rrsOf (Fintype.card I) m (rv u i) ≤ tau u i := by
      unfold tau targetOf
      split_ifs
      · exact le_rfl
      · exact le_max_left _ _
      · exact le_rfl
    refine ⟨?_, le_trans hτr hc⟩
    have hut : ∀ t, u i t (c t) ≤ util u i c := fun t => by
      unfold util
      exact Finset.single_le_sum (f := fun t => u i t (c t)) (fun t _ => hu i t (c t))
        (Finset.mem_univ t)
    have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hv0 : rv u i 0 = peak u i (ranking u i ⟨0, hm0⟩) := by unfold rv; rw [dif_pos hm0]
    by_cases h1 : propShare u i ≤ rv u i 0
    · refine ⟨ranking u i ⟨0, hm0⟩, ?_⟩
      have := hut (ranking u i ⟨0, hm0⟩)
      rw [hv0] at h1
      linarith
    · by_cases h2 : 2 ≤ m
      swap
      · exfalso; apply h1
        have hm : m = 1 := by omega
        have e : ∀ k, k = m → pre (rv u i) k = pre (rv u i) m := fun k hk => by rw [hk]
        have hpre1 : pre (rv u i) 1 = rv u i 0 := by simp [pre]
        rw [← hpre1, e 1 hm.symm, hpre, ← hPS]; nlinarith
      · obtain ⟨h, hh, heq⟩ :=
          Finset.exists_mem_eq_inf' ⟨2, Finset.mem_Icc.2 ⟨le_rfl, h2⟩⟩ (ratio (rv u i) (propShare u i))
        have hh1 := Finset.mem_Icc.1 hh
        have hτ : ratio (rv u i) (propShare u i) h ≤ tau u i := by
          unfold tau targetOf
          rw [if_neg h1, dif_pos h2]
          exact le_trans (le_of_eq heq.symm) (le_max_right _ _)
        by_contra hno
        simp only [Prop1At, not_exists, ge_iff_le, not_le] at hno
        have hle : h ≤ m := hh1.2
        let e : Fin h ↪ Fin m := (Fin.castLEEmb hle).trans (ranking u i).toEmbedding
        set T := Finset.univ.map e with hT
        have hpreT : pre (rv u i) h = ∑ t ∈ T, peak u i t := by
          rw [hT, Finset.sum_map]
          unfold pre
          rw [Finset.sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold rv
          rw [dif_pos (lt_of_lt_of_le j.isLt hle)]
          rfl
        have hsumT : ∑ t ∈ T, u i t (c t) ≤ util u i c := by
          unfold util
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun t _ _ => hu i t (c t))
        have hTne : T.Nonempty := by
          rw [hT, Finset.map_nonempty]
          exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        have hlt : ∑ t ∈ T, (util u i c + peak u i t - propShare u i) < ∑ t ∈ T, u i t (c t) :=
          Finset.sum_lt_sum_of_nonempty hTne (fun t _ => by linarith [hno t])
        have hcard : T.card = h := by simp [hT]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, hcard,
          nsmul_eq_mul] at hlt
        rw [← hpreT] at hlt
        have hh2 : (2:ℝ) ≤ h := by exact_mod_cast hh1.1
        have hrat : ratio (rv u i) (propShare u i) h * ((h:ℝ) - 1) =
            (h:ℝ) * propShare u i - pre (rv u i) h := by
          unfold ratio; exact div_mul_cancel₀ _ (ne_of_gt (by linarith : (0:ℝ) < (h:ℝ) - 1))
        have h3 := mul_le_mul_of_nonneg_right (le_trans hτ hc) (by linarith : (0:ℝ) ≤ (h:ℝ) - 1)
        nlinarith [hlt, hsumT, hrat, h3]
  have hpo : ∀ c : Outcome A, Eligible u c → (∀ b, Eligible u b → welfare u b ≤ welfare u c) →
      PO u c := by
    intro c hc hmax
    rintro ⟨c', hle, i, hlt⟩
    have he : Eligible u c' := fun j => (hc j).trans (hle j)
    have h1 := hmax c' he
    have h2 : welfare u c < welfare u c' :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hlt⟩
    linarith
  classical
  obtain ⟨hnone, hsome⟩ := hscan (Eligible u) (welfare u) order
  obtain ⟨c0, hc0⟩ := hex
  cases hres : scan (Eligible u) (welfare u) order with
  | none => exact absurd hc0 (hnone.1 hres c0 (hall c0))
  | some c =>
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hsome c hres
    refine ⟨c, ?_, hc2, fun b hb => hc3 b (hall b) hb, hc4, fun i => (hsuff i c (hc2 i)).1,
      fun i => (hsuff i c (hc2 i)).2, hpo c hc2 (fun b hb => hc3 b (hall b) hb)⟩
    unfold algorithm
    convert hres using 2

end Kahana2026

