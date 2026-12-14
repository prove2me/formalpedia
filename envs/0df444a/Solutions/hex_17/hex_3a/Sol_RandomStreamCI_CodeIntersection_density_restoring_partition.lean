-- Prove2me | solution 1 for RandomStreamCI.CodeIntersection.density_restoring_partition
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:42:06.888028+00:00
-- url     : https://prove2.me/submissions/6b18c1ea-f0b0-48a7-b34f-d2df6c1e70bb

import Definitions.hex_9d.hex_d8.Def_RandomStreamCI_CodeIntersection_Probability

noncomputable section

open RandomStreamCI.CodeIntersection
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace P2M_173afda7

lemma univ_inst {α : Type*} (i1 i2 : Fintype α) : @Finset.univ α i1 = @Finset.univ α i2 := by
  rw [Subsingleton.elim i1 i2]

lemma eventMass_congr {α : Type*} {inst : Fintype α} (f : α → ℝ) (E E' : α → Prop)
    (h : ∀ x, E x ↔ E' x) : eventMass f E = eventMass f E' := by
  have : E = E' := funext fun x => propext (h x)
  subst this; rfl

lemma eventMass_mem {α : Type*} {inst : Fintype α} (f : α → ℝ) (X : Finset α) :
    eventMass f (fun x => x ∈ X) = ∑ x ∈ X, f x := by
  unfold eventMass
  beta_reduce
  rw [← Finset.sum_subset (Finset.subset_univ X)]
  · exact Finset.sum_congr rfl (fun x hx => if_pos hx)
  · intro x _ hx; exact if_neg hx

lemma eventMass_inst {α : Type*} (i1 i2 : Fintype α) (f : α → ℝ) (E : α → Prop) :
    @eventMass α i1 f E = @eventMass α i2 f E := by
  rw [Subsingleton.elim i1 i2]

lemma single_le_eventMass {α : Type*} {inst : Fintype α} (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    (E : α → Prop) (x0 : α) (hx0 : E x0) : f x0 ≤ eventMass f E := by
  unfold eventMass
  have := Finset.single_le_sum (f := fun x => if E x then f x else 0)
    (fun x _ => by split_ifs <;> simp [hf x]) (Finset.mem_univ x0)
  simpa [hx0] using this

lemma exists_of_eventMass_pos {α : Type*} {inst : Fintype α} (f : α → ℝ) (E : α → Prop)
    (h : 0 < eventMass f E) : ∃ x, E x ∧ f x ≠ 0 := by
  unfold eventMass at h
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  by_cases hE : E x
  · exact ⟨x, hE, by simpa [hE] using hx⟩
  · simp [hE] at hx

lemma eventMass_eq_single {α : Type*} {inst : Fintype α} (f : α → ℝ) (E : α → Prop) (x0 : α)
    (hx0 : E x0) (huniq : ∀ x, E x → x = x0) : eventMass f E = f x0 := by
  unfold eventMass
  rw [Finset.sum_eq_single x0]
  · simp [hx0]
  · intro x _ hx
    rw [if_neg (fun h => hx (huniq x h))]
  · intro h; exact absurd (Finset.mem_univ x0) h

lemma eventMass_conditioned {α : Type*} {inst1 inst2 : Fintype α} (w : α → ℝ) (C E : α → Prop) :
    @eventMass α inst1 (@conditioned α inst2 w C) E =
      @eventMass α inst1 w (fun x => C x ∧ E x) / @eventMass α inst2 w C := by
  unfold conditioned
  generalize eventMass w C = D
  unfold eventMass
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h1 : C x <;> by_cases h2 : E x <;> simp [h1, h2]

lemma marginal_marginal {J : Type} [Fintype J] [DecidableEq J] (q : (J → Bool) → ℝ)
    (Ic : Finset J) {instIc : Fintype Ic} (K : Finset Ic) (y0 : K → Bool) :
    marginal (marginal q Ic) K y0 = eventMass q (fun x => (fun k : K => x k.1.1) = y0) := by
  unfold marginal eventMass
  beta_reduce
  calc _ = ∑ y : Ic → Bool, ∑ x : J → Bool, (if (fun i : Ic => x i) = y then
        (if (fun k : K => x k.1.1) = y0 then q x else 0) else 0) := by
        refine Finset.sum_congr (univ_inst _ _) (fun y _ => ?_)
        by_cases hy : (fun k : K => y k) = y0
        · rw [if_pos hy]
          refine Finset.sum_congr (univ_inst _ _) (fun x _ => ?_)
          by_cases hx : (fun i : Ic => x i) = y
          · subst hx; rw [if_pos rfl, if_pos rfl, if_pos hy]
          · rw [if_neg hx, if_neg hx]
        · rw [if_neg hy]
          symm
          apply Finset.sum_eq_zero
          intro x _
          by_cases hx : (fun i : Ic => x i) = y
          · subst hx; rw [if_pos rfl, if_neg hy]
          · rw [if_neg hx]
    _ = ∑ x : J → Bool, ∑ y : Ic → Bool, (if (fun i : Ic => x i) = y then
        (if (fun k : K => x k.1.1) = y0 then q x else 0) else 0) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr (univ_inst _ _) (fun x _ => ?_)
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, if_true]
        split_ifs <;> rfl

lemma le_minEntropy {α : Type*} {inst : Fintype α} (f : α → ℝ) (h : ℝ) (hex : ∃ y, 0 < f y)
    (hle : ∀ y, 0 < f y → h ≤ log₂ (1 / f y)) : h ≤ minEntropy f := by
  unfold minEntropy
  apply le_csInf
  · obtain ⟨y, hy⟩ := hex; exact ⟨_, y, hy, rfl⟩
  · rintro b ⟨y, hy, rfl⟩; exact hle y hy

lemma minEntropy_le {α : Type*} {inst : Fintype α} (f : α → ℝ) (x : α) (hx : 0 < f x) :
    minEntropy f ≤ log₂ (1 / f x) := by
  unfold minEntropy
  apply csInf_le
  · refine BddBelow.mono ?_ (Set.finite_range (fun x => log₂ (1 / f x))).bddBelow
    rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩
  · exact ⟨x, hx, rfl⟩

lemma le_log₂_of_le_rpow (y h : ℝ) (hy : 0 < y) (hle : y ≤ (2:ℝ) ^ (-h)) :
    h ≤ log₂ (1 / y) := by
  unfold log₂
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  rw [le_one_div (by positivity) hy]
  rwa [one_div, ← Real.rpow_neg (by norm_num)]

lemma exists_block {J : Type} [Fintype J] [DecidableEq J] (w : (J → Bool) → ℝ)
    (hw0 : ∀ x, 0 ≤ w x) (γ : ℝ) (hγ : 0 < γ) (S : Finset (J → Bool)) (hS : S.Nonempty)
    (hpos : ∀ x ∈ S, 0 < w x) :
    ∃ (X0 : Finset (J → Bool)) (I0 : Finset J) (a0 : J → Bool),
      X0 ⊆ S ∧ X0.Nonempty ∧ (∀ x ∈ X0, ∀ i ∈ I0, x i = a0 i) ∧
      IsDense (marginal (conditioned w (fun x => x ∈ X0)) I0ᶜ) γ ∧
      (2:ℝ) ^ (-(γ * I0.card)) * (∑ x ∈ S, w x) ≤ ∑ x ∈ X0, w x := by
  have hmSpos : 0 < ∑ x ∈ S, w x := Finset.sum_pos hpos hS
  let good : Finset J → Prop := fun I => ∃ a ∈ S,
    (2:ℝ) ^ (-(γ * I.card)) * (∑ x ∈ S, w x) ≤
      ∑ x ∈ S.filter (fun x => ∀ i ∈ I, x i = a i), w x
  have hgood0 : good ∅ := by
    obtain ⟨a, ha⟩ := hS
    refine ⟨a, ha, ?_⟩
    simp
  obtain ⟨I0, hI0mem, hI0max⟩ := Finset.exists_max_image (Finset.univ.filter good) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood0⟩⟩
  obtain ⟨a0, ha0S, ha0⟩ := (Finset.mem_filter.mp hI0mem).2
  set X0 := S.filter (fun x => ∀ i ∈ I0, x i = a0 i) with hX0
  have ha0X0 : a0 ∈ X0 := Finset.mem_filter.mpr ⟨ha0S, fun i _ => rfl⟩
  have hmXpos : 0 < ∑ x ∈ X0, w x :=
    Finset.sum_pos (fun x hx => hpos x (Finset.mem_filter.mp hx).1) ⟨a0, ha0X0⟩
  refine ⟨X0, I0, a0, Finset.filter_subset _ _, ⟨a0, ha0X0⟩,
    fun x hx i hi => (Finset.mem_filter.mp hx).2 i hi, ?_, ha0⟩
  -- density
  intro K
  apply le_minEntropy
  · refine ⟨fun k => a0 k.1.1, ?_⟩
    rw [marginal_marginal, eventMass_conditioned, eventMass_mem]
    apply div_pos _ hmXpos
    exact lt_of_lt_of_le (hpos a0 ha0S) (single_le_eventMass w hw0 _ a0 ⟨ha0X0, rfl⟩)
  · intro y0 hy0
    rw [marginal_marginal, eventMass_conditioned, eventMass_mem] at hy0 ⊢
    apply le_log₂_of_le_rpow _ _ hy0
    by_contra hcon
    push Not at hcon
    have hNpos : 0 < eventMass w (fun x => x ∈ X0 ∧ (fun k : K => x k.1.1) = y0) :=
      (div_pos_iff_of_pos_right hmXpos).mp hy0
    obtain ⟨xs, ⟨hxsX0, hxsK⟩, -⟩ := exists_of_eventMass_pos w _ hNpos
    have hxsS : xs ∈ S := (Finset.mem_filter.mp hxsX0).1
    have hxsI0 : ∀ i ∈ I0, xs i = a0 i := (Finset.mem_filter.mp hxsX0).2
    let K' : Finset J := K.map (Function.Embedding.subtype _)
    have hdisj : Disjoint I0 K' := by
      rw [Finset.disjoint_left]
      intro i hi hiK'
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hiK'
      exact (Finset.mem_compl.mp k.2) hi
    have hcardK' : K'.card = K.card := Finset.card_map _
    have hNeq : eventMass w (fun x => x ∈ X0 ∧ (fun k : K => x k.1.1) = y0) =
        ∑ x ∈ S.filter (fun x => ∀ i ∈ I0 ∪ K', x i = xs i), w x := by
      rw [← eventMass_mem]
      apply eventMass_congr
      intro x
      simp only [hX0, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hxS, hxI0⟩, hxK⟩
        refine ⟨hxS, fun i hi => ?_⟩
        rcases Finset.mem_union.mp hi with hi | hi
        · rw [hxI0 i hi, hxsI0 i hi]
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
          have e1 := congrFun hxK ⟨k, hk⟩
          have e2 := congrFun hxsK ⟨k, hk⟩
          simp only at e1 e2
          simp only [Function.Embedding.coe_subtype]
          rw [e1, e2]
      · rintro ⟨hxS, hagree⟩
        refine ⟨⟨hxS, fun i hi => ?_⟩, ?_⟩
        · rw [hagree i (Finset.mem_union_left _ hi)]; exact hxsI0 i hi
        · rw [← hxsK]; funext k
          exact hagree k.1.1 (Finset.mem_union_right _ (Finset.mem_map_of_mem _ k.2))
    have hgoodU : good (I0 ∪ K') := by
      refine ⟨xs, hxsS, ?_⟩
      rw [← hNeq, Finset.card_union_of_disjoint hdisj, hcardK']
      have hle : (2:ℝ) ^ (-(γ * (K.card : ℝ))) * (∑ x ∈ X0, w x) ≤
          eventMass w (fun x => x ∈ X0 ∧ (fun k : K => x k.1.1) = y0) := by
        have := mul_le_mul_of_nonneg_right hcon.le hmXpos.le
        rwa [div_mul_cancel₀ _ hmXpos.ne'] at this
      calc (2:ℝ) ^ (-(γ * ((I0.card + K.card : ℕ) : ℝ))) * (∑ x ∈ S, w x)
          = (2:ℝ) ^ (-(γ * (K.card : ℝ))) * ((2:ℝ) ^ (-(γ * (I0.card : ℝ))) * (∑ x ∈ S, w x)) := by
            rw [← mul_assoc, ← Real.rpow_add (by norm_num)]
            congr 2; push_cast; ring
        _ ≤ (2:ℝ) ^ (-(γ * (K.card : ℝ))) * (∑ x ∈ X0, w x) := by
            apply mul_le_mul_of_nonneg_left ha0 (by positivity)
        _ ≤ _ := hle
    have hmax := hI0max (I0 ∪ K') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgoodU⟩)
    rw [Finset.card_union_of_disjoint hdisj, hcardK'] at hmax
    have hK0 : K.card = 0 := by omega
    rw [hK0] at hcon
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero] at hcon
    rw [lt_div_iff₀ hmXpos, one_mul] at hcon
    have hle1 : eventMass w (fun x => x ∈ X0 ∧ (fun k : K => x k.1.1) = y0) ≤ ∑ x ∈ X0, w x := by
      rw [← eventMass_mem]
      unfold eventMass
      apply Finset.sum_le_sum
      intro x _
      by_cases h1 : x ∈ X0 <;> by_cases h2 : (fun k : K => x k.1.1) = y0 <;> simp [h1, h2, hw0 x]
    linarith

structure Good {J : Type} [Fintype J] [DecidableEq J] (w : (J → Bool) → ℝ) (γ : ℝ)
    (S : Finset (J → Bool)) (r : ℕ) (part : Fin r → Finset (J → Bool))
    (fixed : Fin r → Finset J) (A : Fin r → J → Bool) : Prop where
  sub : ∀ j, part j ⊆ S
  cover : ∀ x ∈ S, ∃ j, x ∈ part j
  disj : ∀ j j' x, x ∈ part j → x ∈ part j' → j = j'
  ne : ∀ j, (part j).Nonempty
  fix : ∀ j, ∀ x ∈ part j, ∀ i ∈ fixed j, x i = A j i
  dense : ∀ j, IsDense (marginal (conditioned w (fun x => x ∈ part j)) (fixed j)ᶜ) γ
  mass : ∀ j, (2:ℝ) ^ (-(γ * (fixed j).card)) *
    eventMass w (fun x => ∃ i, j ≤ i ∧ x ∈ part i) ≤ ∑ x ∈ part j, w x

lemma exists_good {J : Type} [Fintype J] [DecidableEq J] (w : (J → Bool) → ℝ)
    (hw0 : ∀ x, 0 ≤ w x) (γ : ℝ) (hγ : 0 < γ) (n : ℕ) :
    ∀ (S : Finset (J → Bool)), S.card = n → (∀ x ∈ S, 0 < w x) →
      ∃ (r : ℕ) (part : Fin r → Finset (J → Bool)) (fixed : Fin r → Finset J)
        (A : Fin r → J → Bool), Good w γ S r part fixed A := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hSn hpos
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0,
      { sub := fun j => j.elim0
        cover := fun x hx => absurd hx (Finset.notMem_empty x)
        disj := fun j => j.elim0
        ne := fun j => j.elim0
        fix := fun j => j.elim0
        dense := fun j => j.elim0
        mass := fun j => j.elim0 }⟩
  · obtain ⟨X0, I0, a0, hX0S, hX0ne, hX0fix, hX0dense, hX0mass⟩ :=
      exists_block w hw0 γ hγ S hS hpos
    have hlt : (S \ X0).card < n := by
      rw [← hSn]; exact Finset.card_lt_card (Finset.sdiff_ssubset hX0S hX0ne)
    obtain ⟨r', part', fixed', A', hG⟩ :=
      ih _ hlt (S \ X0) rfl (fun x hx => hpos x (Finset.sdiff_subset hx))
    have hmem' : ∀ j x, x ∈ part' j → x ∈ S ∧ x ∉ X0 := fun j x hx =>
      Finset.mem_sdiff.mp (hG.sub j hx)
    refine ⟨r' + 1, Fin.cons X0 part', Fin.cons I0 fixed', Fin.cons a0 A', ?_⟩
    constructor
    · intro j
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨a, rfl⟩
      · simpa using hX0S
      · simp only [Fin.cons_succ]
        exact fun x hx => (hmem' a x hx).1
    · intro x hx
      by_cases hxX0 : x ∈ X0
      · exact ⟨0, by simpa using hxX0⟩
      · obtain ⟨j', hj'⟩ := hG.cover x (Finset.mem_sdiff.mpr ⟨hx, hxX0⟩)
        exact ⟨j'.succ, by simpa using hj'⟩
    · intro j j' x hj hj'
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨a, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨b, rfl⟩
      · rfl
      · simp only [Fin.cons_zero, Fin.cons_succ] at hj hj'
        exact absurd hj (hmem' b x hj').2
      · simp only [Fin.cons_zero, Fin.cons_succ] at hj hj'
        exact absurd hj' (hmem' a x hj).2
      · simp only [Fin.cons_succ] at hj hj'
        rw [hG.disj a b x hj hj']
    · intro j
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨a, rfl⟩
      · simpa using hX0ne
      · simpa using hG.ne a
    · intro j
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨a, rfl⟩
      · simpa using hX0fix
      · simpa using hG.fix a
    · intro j
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨a, rfl⟩
      · exact hX0dense
      · exact hG.dense a
    · intro j
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨a, rfl⟩
      · simp only [Fin.cons_zero]
        calc _ = (2:ℝ) ^ (-(γ * I0.card)) * ∑ x ∈ S, w x := by
              congr 1
              rw [← eventMass_mem]
              apply eventMass_congr
              intro x
              constructor
              · rintro ⟨i, -, hi⟩
                rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨b, rfl⟩
                · simp only [Fin.cons_zero] at hi; exact hX0S hi
                · simp only [Fin.cons_succ] at hi; exact (hmem' b x hi).1
              · intro hx
                by_cases hxX0 : x ∈ X0
                · exact ⟨0, le_refl _, by simpa using hxX0⟩
                · obtain ⟨j', hj'⟩ := hG.cover x (Finset.mem_sdiff.mpr ⟨hx, hxX0⟩)
                  exact ⟨j'.succ, Fin.zero_le _, by simpa using hj'⟩
          _ ≤ _ := hX0mass
      · simp only [Fin.cons_succ]
        calc _ = (2:ℝ) ^ (-(γ * (fixed' a).card)) *
              eventMass w (fun x => ∃ i, a ≤ i ∧ x ∈ part' i) := by
              congr 1
              apply eventMass_congr
              intro x
              constructor
              · rintro ⟨i, hi, hx⟩
                rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨b, rfl⟩
                · exact absurd hi (not_le.mpr (Fin.succ_pos a))
                · exact ⟨b, Fin.succ_le_succ_iff.mp hi, by simpa using hx⟩
              · rintro ⟨b, hb, hx⟩
                exact ⟨b.succ, Fin.succ_le_succ_iff.mpr hb, by simpa using hx⟩
          _ ≤ _ := hG.mass a

lemma entropy_bound {J : Type} [Fintype J] [DecidableEq J] (w : (J → Bool) → ℝ)
    (hw0 : ∀ x, 0 ≤ w x) (γ : ℝ)
    (X : Finset (J → Bool)) (I : Finset J) (a : J → Bool) (T : ℝ)
    (hXpos : ∀ x ∈ X, 0 < w x) (hXne : X.Nonempty) (hfix : ∀ x ∈ X, ∀ i ∈ I, x i = a i)
    (hT : 0 < T) (hmass : (2:ℝ) ^ (-(γ * I.card)) * T ≤ ∑ x ∈ X, w x) :
    minEntropy w - γ * I.card + log₂ T ≤
      minEntropy (marginal (conditioned w (fun x => x ∈ X)) Iᶜ) := by
  have hmXpos : 0 < ∑ x ∈ X, w x := Finset.sum_pos hXpos hXne
  apply le_minEntropy
  · obtain ⟨x0, hx0⟩ := hXne
    refine ⟨fun i => x0 i, ?_⟩
    unfold marginal
    rw [eventMass_conditioned, eventMass_mem]
    apply div_pos _ hmXpos
    exact lt_of_lt_of_le (hXpos x0 hx0) (single_le_eventMass w hw0 _ x0 ⟨hx0, rfl⟩)
  · intro y hy
    unfold marginal at hy ⊢
    rw [eventMass_conditioned, eventMass_mem] at hy ⊢
    have hNpos := (div_pos_iff_of_pos_right hmXpos).mp hy
    obtain ⟨xs, ⟨hxsX, hxsy⟩, -⟩ := exists_of_eventMass_pos w _ hNpos
    have huniq : ∀ x, (x ∈ X ∧ (fun i : ↥Iᶜ => x i) = y) → x = xs := by
      rintro x ⟨hxX, hxy⟩
      funext i
      by_cases hi : i ∈ I
      · rw [hfix x hxX i hi, hfix xs hxsX i hi]
      · have e1 := congrFun hxy ⟨i, Finset.mem_compl.mpr hi⟩
        have e2 := congrFun hxsy ⟨i, Finset.mem_compl.mpr hi⟩
        simp only at e1 e2
        rw [e1, e2]
    rw [eventMass_eq_single w _ xs ⟨hxsX, hxsy⟩ huniq]
    have hxspos : 0 < w xs := hXpos xs hxsX
    have h1 : minEntropy w ≤ log₂ (1 / w xs) := minEntropy_le w xs hxspos
    have h2 : -(γ * I.card) + log₂ T ≤ log₂ (∑ x ∈ X, w x) := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hT) hmass
      unfold log₂
      rwa [Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' hT.ne',
        Real.logb_rpow (by norm_num) (by norm_num)] at this
    have h3 : log₂ (1 / (w xs / ∑ x ∈ X, w x)) = log₂ (1 / w xs) + log₂ (∑ x ∈ X, w x) := by
      unfold log₂
      rw [one_div_div, Real.logb_div hmXpos.ne' hxspos.ne', one_div, Real.logb_inv]
      ring
    rw [h3]; linarith

end P2M_173afda7

open P2M_173afda7 in
theorem solution {J : Type} [Fintype J] [DecidableEq J]
    (p : PMF (J → Bool)) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ P : PartitionData J, IsRestoringPartition (weights p) γ P := by
  have hw0 : ∀ x, 0 ≤ weights p x := fun x => ENNReal.toReal_nonneg
  obtain ⟨r, part, fixed, A, hG⟩ := exists_good (weights p) hw0 γ hγ _
    (Finset.univ.filter (fun x => 0 < weights p x)) rfl (fun x hx => (Finset.mem_filter.mp hx).2)
  refine ⟨⟨r, part, fixed, fun j i => A j i⟩, ?_, hG.ne, ?_, fun j => ⟨?_, hG.dense j, ?_⟩⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := hG.cover x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      exact ⟨j, hj, fun j' hj' => hG.disj j' j x hj' hj⟩
    · rintro ⟨j, hj, -⟩
      exact (Finset.mem_filter.mp (hG.sub j hj)).2
  · intro j x hx
    exact (Finset.mem_filter.mp (hG.sub j hx)).2
  · intro x hx i
    exact hG.fix j x hx i i.2
  · obtain ⟨x0, hx0⟩ := hG.ne j
    have hx0pos : 0 < weights p x0 := (Finset.mem_filter.mp (hG.sub j hx0)).2
    apply entropy_bound (weights p) hw0 γ (part j) (fixed j) (A j)
      (tailMass (weights p) ⟨r, part, fixed, fun j i => A j i⟩ j)
      (fun x hx => (Finset.mem_filter.mp (hG.sub j hx)).2) ⟨x0, hx0⟩ (hG.fix j)
    · exact lt_of_lt_of_le hx0pos (single_le_eventMass _ hw0 _ x0 ⟨j, le_refl _, hx0⟩)
    · refine le_trans (le_of_eq ?_) (hG.mass j)
      congr 1
      unfold tailMass
      exact eventMass_inst _ _ _ _
