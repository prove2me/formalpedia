-- Prove2me | solution 1 for CityPSS.coron_optimal
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:48.953491+00:00
-- url     : https://prove2.me/submissions/85e97b57-54da-4d4a-8d59-e613a6848333

import Mathlib
import Definitions.hex_49.hex_03.Def_CityPSS

namespace CityPSS.Sol

/-! ### from Basic -/
open Classical in
lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    prob E = (∑ w, if E w then (1 : ℝ) else 0) / Fintype.card Ω := by
  unfold prob
  congr 1
  rw [Finset.sum_boole]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  classical
  unfold prob
  rcases (Fintype.card Ω).eq_zero_or_pos with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_filter_le _ _

lemma prob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) (h : ∀ w, E w) :
    prob E = 1 := by
  classical
  unfold prob
  have : (Finset.univ.filter E) = Finset.univ := by
    ext w; simp [h w]
  rw [this, Finset.card_univ, div_self]
  exact_mod_cast Fintype.card_ne_zero

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun w => E (e w)) = prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w → F w) :
    prob E ≤ prob F := by
  classical
  unfold prob
  gcongr
  exact h _

lemma prob_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (E : A → Prop) :
    prob (fun w : A × B => E w.1) = prob E := by
  classical
  unfold prob
  have hc : (Finset.univ.filter (fun w : A × B => E w.1)).card =
      (Finset.univ.filter E).card * Fintype.card B := by
    rw [← Finset.card_univ, ← Finset.card_product, ← Finset.filter_product_left,
      Finset.univ_product_univ]
  rw [hc, Fintype.card_prod]
  have : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

lemma prob_eq_card_div {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / Fintype.card Ω := by
  unfold prob; congr

lemma prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w ↔ F w) :
    prob E = prob F := by
  congr 1; funext w; exact propext (h w)

/-! ## OComp lemmas -/

lemma run_bind {Q R α β S : Type} (O : S → Q → R × S) (c : OComp Q R α)
    (k : α → OComp Q R β) (s : S) :
    (c.bind k).run O s = (k (c.run O s).1).run O (c.run O s).2 := by
  induction c generalizing s with
  | ret a => rfl
  | query q k' ih => exact ih _ _

lemma queryAll_length {Q R A S : Type} (O : S → Q → R × S) (tag : A → Q) (l : List A)
    (s : S) : ((queryAll tag l).run O s).1.length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [queryAll, OComp.run, run_bind]
    simp [ih]

/-! ### from Coron -/
lemma exists_mem_zip {α β : Type*} : ∀ (l : List α) (l' : List β), l.length = l'.length →
    ∀ a ∈ l, ∃ b, (a, b) ∈ l.zip l'
  | [], _, _, a, ha => by simp at ha
  | x :: xs, [], h, _, _ => by simp at h
  | x :: xs, y :: ys, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨y, by simp⟩
    · obtain ⟨b, hb⟩ := exists_mem_zip xs ys (by simpa using h) a ha
      exact ⟨b, List.mem_cons_of_mem _ hb⟩

section Coron
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M : Type} [Fintype M]
  [DecidableEq M]

lemma mem_others' {q : ℕ} (i j : Fin (q + 1)) : j ∈ others i ↔ j ≠ i := by
  simp [others]

/-- Key per-instance lemma: the meta-reduction's candidate is the true signature whenever
the real branch `i` and some other branch `j` are both all-valid. -/
lemma cand_spec (f : G ≃* G) {q : ℕ} (msgs : Fin (q + 1) → M) {S : Type} (ans : S → M ⊕ M → G × S)
    (sA : S) (hs : List G) (i : Fin (q + 1))
    (hex : ∃ j, j ≠ i ∧ allValid f hs j
      ((queryAll Sum.inr ((others j).map msgs)).run ans sA).1 = true) :
    ((others i).findSome? fun j =>
      (((others j).zip ((queryAll Sum.inr ((others j).map msgs)).run ans sA).1).find?
        (fun p => decide (p.1 = i ∧ f p.2 = hs.getD i.val 1))).map Prod.snd)
      = some (f.symm (hs.getD i.val 1)) := by
  set F := fun j : Fin (q + 1) =>
      (((others j).zip ((queryAll Sum.inr ((others j).map msgs)).run ans sA).1).find?
        (fun p => decide (p.1 = i ∧ f p.2 = hs.getD i.val 1))).map Prod.snd with hF
  have hsome : ((others i).findSome? F).isSome := by
    rw [List.findSome?_isSome_iff]
    obtain ⟨j, hji, hv⟩ := hex
    refine ⟨j, (mem_others' i j).2 hji, ?_⟩
    simp only [hF, Option.isSome_map]
    rw [List.find?_isSome]
    have hlen := queryAll_length ans Sum.inr ((others j).map msgs) sA
    rw [List.length_map] at hlen
    obtain ⟨b, hb⟩ := exists_mem_zip _ _ hlen.symm i ((mem_others' j i).2 (Ne.symm hji))
    refine ⟨(i, b), hb, ?_⟩
    unfold allValid at hv
    rw [List.all_eq_true] at hv
    have := hv _ hb
    simpa using this
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 hsome
  rw [hσ]
  obtain ⟨j, -, hj⟩ := List.exists_of_findSome?_eq_some hσ
  simp only [hF, Option.map_eq_some_iff] at hj
  obtain ⟨p, hp, rfl⟩ := hj
  have := List.find?_some hp
  simp only [decide_eq_true_eq] at this
  rw [← this.2, MulEquiv.symm_apply_apply]


omit [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] in
lemma count_lemma {n : ℕ} (V : Fin n → Bool) (P Q : Fin n → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ i, P i → ¬ Q i → V i = true ∧ ∀ j, j ≠ i → V j = false) :
    (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card + 1 := by
  classical
  let bad := Finset.univ.filter (fun i => V i = true ∧ ∀ j, j ≠ i → V j = false)
  have hsub : Finset.univ.filter P ⊆ Finset.univ.filter Q ∪ bad := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hq : Q i
    · exact Finset.mem_union_left _ (by simpa using hq)
    · exact Finset.mem_union_right _ (by simpa [bad] using h i hi hq)
  have hbad : bad.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    by_contra hab
    have := ha.2 b (Ne.symm hab)
    rw [hb.1] at this
    exact Bool.noConfusion this
  calc (Finset.univ.filter P).card ≤ (Finset.univ.filter Q ∪ bad).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter Q).card + bad.card := Finset.card_union_le _ _
    _ ≤ _ := by omega

theorem coron_optimal' (f : G ≃* G) (q : ℕ) (msgs : Fin (q + 1) → M)
    (R : SimpleRed G M) :
    succRed f R (idealForger f q msgs) ≤ advOW f (metaRed f q msgs R) + 1 / (q + 1) := by
  classical
  -- the per-(ω, x) comparison
  have key : ∀ (ω : R.Ω) (x : G),
      (∑ i : Fin (q + 1), if (let o := ((idealForger f q msgs).comp i).run R.ans (R.init ω (f x))
        R.out o.2 o.1 = x) then (1 : ℝ) else 0) ≤
      (∑ i : Fin (q + 1), if (metaRed f q msgs R).run (ω, i) (f x) = x then (1 : ℝ) else 0) + 1 := by
    intro ω x
    rw [Finset.sum_boole, Finset.sum_boole]
    have := count_lemma (fun j => allValid f
        ((queryAll Sum.inl (List.ofFn msgs)).run R.ans (R.init ω (f x))).1 j
        ((queryAll Sum.inr ((others j).map msgs)).run R.ans
          ((queryAll Sum.inl (List.ofFn msgs)).run R.ans (R.init ω (f x))).2).1)
      (fun i => (let o := ((idealForger f q msgs).comp i).run R.ans (R.init ω (f x))
        R.out o.2 o.1 = x))
      (fun i => (metaRed f q msgs R).run (ω, i) (f x) = x) ?_
    · exact_mod_cast this
    intro i hP hQ
    simp only [idealForger, run_bind, OComp.run] at hP
    simp only [metaRed] at hQ
    by_cases hv : allValid f ((queryAll Sum.inl (List.ofFn msgs)).run R.ans (R.init ω (f x))).1 i
        ((queryAll Sum.inr ((others i).map msgs)).run R.ans
          ((queryAll Sum.inl (List.ofFn msgs)).run R.ans (R.init ω (f x))).2).1 = true
    · refine ⟨hv, ?_⟩
      intro j hji
      by_contra hvj
      rw [Bool.not_eq_false] at hvj
      rw [cand_spec f msgs R.ans _ _ i ⟨j, hji, hvj⟩] at hQ
      simp only [hv, if_true, Option.getD_some] at hQ hP
      exact hQ hP
    · simp only [hv] at hQ hP
      exact absurd hP hQ
  -- summing up
  set D : ℝ := Fintype.card R.Ω * ((q + 1 : ℝ) * Fintype.card G) with hD
  have hΩ : (0 : ℝ) < Fintype.card R.Ω := by exact_mod_cast Fintype.card_pos
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hDpos : 0 < D := by positivity
  have h1 : succRed f R (idealForger f q msgs) = (∑ ω : R.Ω, ∑ x : G, ∑ i : Fin (q + 1),
      if (let o := ((idealForger f q msgs).comp i).run R.ans (R.init ω (f x))
        R.out o.2 o.1 = x) then (1 : ℝ) else 0) / D := by
    unfold succRed
    rw [prob_eq_sum]
    change (∑ w : R.Ω × Fin (q + 1) × G, _) / (Fintype.card (R.Ω × Fin (q + 1) × G) : ℝ) = _
    simp only [Fintype.card_prod, Fintype.sum_prod_type, Fintype.card_fin, hD]
    congr 1
    · exact Finset.sum_congr rfl (fun ω _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by congr)))
    · push_cast; ring
  have h2 : advOW f (metaRed f q msgs R) = (∑ ω : R.Ω, ∑ x : G, ∑ i : Fin (q + 1),
      if (metaRed f q msgs R).run (ω, i) (f x) = x then (1 : ℝ) else 0) / D := by
    unfold advOW
    rw [prob_eq_sum]
    change (∑ w : (R.Ω × Fin (q + 1)) × G, _) / (Fintype.card ((R.Ω × Fin (q + 1)) × G) : ℝ) = _
    simp only [Fintype.card_prod, Fintype.sum_prod_type, Fintype.card_fin, hD]
    congr 1
    · exact Finset.sum_congr rfl (fun ω _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by congr)))
    · push_cast; ring
  rw [h1, h2]
  have hsum : (∑ ω : R.Ω, ∑ x : G, ∑ i : Fin (q + 1),
      if (let o := ((idealForger f q msgs).comp i).run R.ans (R.init ω (f x))
        R.out o.2 o.1 = x) then (1 : ℝ) else 0) ≤
      (∑ ω : R.Ω, ∑ x : G, ∑ i : Fin (q + 1),
      if (metaRed f q msgs R).run (ω, i) (f x) = x then (1 : ℝ) else 0) +
        Fintype.card R.Ω * Fintype.card G := by
    calc _ ≤ ∑ ω : R.Ω, ∑ x : G, ((∑ i : Fin (q + 1),
          if (metaRed f q msgs R).run (ω, i) (f x) = x then (1 : ℝ) else 0) + 1) :=
          Finset.sum_le_sum (fun ω _ => Finset.sum_le_sum (fun x _ => key ω x))
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_one]
  have : (Fintype.card R.Ω * Fintype.card G : ℝ) / D = 1 / (q + 1) := by
    rw [hD]; field_simp
  rw [← this, ← add_div]
  exact div_le_div_of_nonneg_right hsum hDpos.le

end Coron

end CityPSS.Sol

open CityPSS CityPSS.Sol in
theorem solution {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M : Type}
    [Fintype M] [DecidableEq M] (f : G ≃* G) (q : ℕ) (msgs : Fin (q + 1) → M)
    (R : SimpleRed G M) :
    succRed f R (idealForger f q msgs) ≤ advOW f (metaRed f q msgs R) + 1 / (q + 1) :=
  coron_optimal' f q msgs R
