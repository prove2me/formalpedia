-- Prove2me | solution 1 for OptTwoSrcExt.lemma_3_30
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:57:16.252742+00:00
-- url     : https://prove2.me/submissions/9681b89c-2518-4463-80c4-0856d12b437a

import Mathlib

set_option autoImplicit false

namespace L330

lemma vand {K : Type*} [Field K] (P : Finset K) (c : K → K) (L : ℕ) (hPL : P.card ≤ L)
    (h : ∀ i : ℕ, i < L → ∑ y ∈ P, c y * y ^ i = 0) : ∀ y ∈ P, c y = 0 := by
  classical
  have hv : (fun j : Fin P.card => c ((P.equivFin.symm j : P) : K)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun j : Fin P.card => ((P.equivFin.symm j : P) : K))
    · intro j j' hjj; exact P.equivFin.symm.injective (Subtype.ext hjj)
    · intro i
      have h1 := h i (lt_of_lt_of_le i.2 hPL)
      rw [← Finset.sum_coe_sort P (fun y => c y * y ^ (i : ℕ))] at h1
      rw [← h1]
      exact Equiv.sum_comp P.equivFin.symm (fun y : P => c (y : K) * (y : K) ^ (i : ℕ))
  intro y hy
  have := congrFun hv (P.equivFin ⟨y, hy⟩)
  simpa using this

lemma exists_color {K : Type*} [DecidableEq K] (f : K → K) :
    ∀ (n : ℕ) (A : Finset K), A.card = n → (∀ x ∈ A, f x ≠ x) →
      ∃ col : K → Fin 3, ∀ x ∈ A, f x ∈ A → col x ≠ col (f x) := by
  intro n
  induction n with
  | zero =>
    intro A hA _
    exact ⟨fun _ => 0, fun x hx => by rw [Finset.card_eq_zero.1 hA] at hx; simp at hx⟩
  | succ n ih =>
    intro A hA hf
    have hex : ∃ v ∈ A, (A.filter (fun x => f x = v)).card ≤ 1 := by
      by_contra hne
      push Not at hne
      have h1 : ∑ v ∈ A, (A.filter (fun x => f x = v)).card ≤ A.card := by
        have h2 := Finset.card_eq_sum_card_fiberwise (f := f)
          (s := A.filter (fun x => f x ∈ A)) (t := A) (fun x hx => (Finset.mem_filter.1 hx).2)
        have h3 : ∀ v ∈ A, ((A.filter (fun x => f x ∈ A)).filter (fun x => f x = v)).card =
            (A.filter (fun x => f x = v)).card := by
          intro v hv; congr 1; ext x; simp only [Finset.mem_filter]; constructor
          · rintro ⟨⟨hx, _⟩, h⟩; exact ⟨hx, h⟩
          · rintro ⟨hx, h⟩; exact ⟨⟨hx, h ▸ hv⟩, h⟩
        rw [Finset.sum_congr rfl h3] at h2
        rw [← h2]; exact Finset.card_filter_le _ _
      have h4 : ∑ _v ∈ A, 2 ≤ ∑ v ∈ A, (A.filter (fun x => f x = v)).card :=
        Finset.sum_le_sum fun v hv => hne v hv
      rw [Finset.sum_const, smul_eq_mul] at h4
      omega
    obtain ⟨v, hvA, hdeg⟩ := hex
    obtain ⟨col', hcol'⟩ := ih (A.erase v) (by rw [Finset.card_erase_of_mem hvA, hA]; rfl)
      (fun x hx => hf x (Finset.mem_of_mem_erase hx))
    have hFc : (insert (col' (f v)) ((A.filter (fun x => f x = v)).image col')).card < 3 := by
      have h1 := Finset.card_insert_le (col' (f v)) ((A.filter (fun x => f x = v)).image col')
      have h2 := Finset.card_image_le (s := A.filter (fun x => f x = v)) (f := col')
      omega
    have hc : ∃ c, c ∉ insert (col' (f v)) ((A.filter (fun x => f x = v)).image col') := by
      by_contra hc; push Not at hc
      rw [Finset.eq_univ_iff_forall.2 hc] at hFc; simp at hFc
    obtain ⟨c, hc⟩ := hc
    have h1 : c ≠ col' (f v) := fun h => hc (by rw [h]; exact Finset.mem_insert_self _ _)
    have h2 : ∀ x ∈ A, f x = v → col' x ≠ c := fun x hx hfx h =>
      hc (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hfx⟩, h⟩))
    refine ⟨Function.update col' v c, ?_⟩
    intro x hx hfx
    by_cases hxv : x = v
    · subst hxv
      rw [Function.update_self, Function.update_of_ne (hf x hx)]
      exact h1
    · rw [Function.update_of_ne hxv]
      by_cases hfv : f x = v
      · rw [hfv, Function.update_self]
        exact h2 x hx hfv
      · rw [Function.update_of_ne hfv]
        exact hcol' x (Finset.mem_erase.2 ⟨hxv, hx⟩) (Finset.mem_erase.2 ⟨hfv, hfx⟩)

lemma exists_indep {K : Type*} [DecidableEq K] (f : K → K) (A : Finset K)
    (hf : ∀ x ∈ A, f x ≠ x) :
    ∃ B ⊆ A, A.card ≤ 3 * B.card ∧ ∀ x ∈ B, f x ∉ B := by
  obtain ⟨col, hcol⟩ := exists_color f A.card A rfl hf
  have hsum := Finset.card_eq_sum_card_fiberwise (f := col) (s := A) (t := Finset.univ)
    (fun x _ => Finset.mem_univ _)
  have : ∃ c : Fin 3, A.card ≤ 3 * (A.filter (fun x => col x = c)).card := by
    by_contra hne; push Not at hne
    rw [Fin.sum_univ_three] at hsum
    have := hne 0; have := hne 1; have := hne 2
    omega
  obtain ⟨c, hc⟩ := this
  refine ⟨A.filter (fun x => col x = c), Finset.filter_subset _ _, hc, ?_⟩
  intro x hx hfx
  rw [Finset.mem_filter] at hx hfx
  exact hcol x hx.1 hfx.1 (hx.2.trans hfx.2.symm)

lemma choose_ge (p : ℕ) : ∀ m : ℕ, p ≤ m →
    (((m + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) ^ (p + 1) ≤ ((m + 1).choose (p + 1) : ℝ) := by
  induction p with
  | zero => intro m _; simp
  | succ p ih =>
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h1 := ih m' (by omega)
    have h2 : ((m' + 1 + 1 : ℕ) : ℝ) * ((m' + 1).choose (p + 1) : ℝ) =
        ((m' + 1 + 1).choose (p + 1 + 1) : ℝ) * ((p + 1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (m' + 1) (p + 1)
    have hpm : (p : ℝ) ≤ m' := by exact_mod_cast (by omega : p ≤ m')
    have h3 : ((m' + 1 + 1 : ℕ) : ℝ) / ((p + 1 + 1 : ℕ) : ℝ) ≤
        ((m' + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith
    have h4 : ((m' + 1 + 1).choose (p + 1 + 1) : ℝ) =
        ((m' + 1 + 1 : ℕ) : ℝ) / ((p + 1 + 1 : ℕ) : ℝ) * ((m' + 1).choose (p + 1) : ℝ) := by
      have hpp : ((p + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_mul_eq_mul_div, h2, mul_div_assoc, div_self hpp, mul_one]
    rw [h4, pow_succ']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (pow_le_pow_left₀ (by positivity) h3 _).trans h1

lemma clause2 (N p : ℕ) (hN : 12 ≤ N) (hp : 4 * p ≤ N) :
    (p : ℝ) * Real.logb 2 N - p * Real.logb 2 (4 * p) ≤ Real.logb 2 ((N / 3).choose p) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · simp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, N / 3 = m + 1 := ⟨N / 3 - 1, by omega⟩
  have hqm : q ≤ m := by omega
  have hc := choose_ge q m hqm
  rw [hm]
  have hq1 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ) := by positivity
  have hpos' : (0 : ℝ) < (N : ℝ) / (4 * ((q + 1 : ℕ) : ℝ)) := by positivity
  have h1 : (N : ℝ) / (4 * ((q + 1 : ℕ) : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hq1]
    have : (N : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 4 * (m + 1))
    nlinarith
  calc ((q + 1 : ℕ) : ℝ) * Real.logb 2 N - ((q + 1 : ℕ) : ℝ) * Real.logb 2 (4 * ((q + 1 : ℕ) : ℝ))
      = Real.logb 2 (((N : ℝ) / (4 * ((q + 1 : ℕ) : ℝ))) ^ (q + 1)) := by
        rw [Real.logb_pow, Real.logb_div hNpos.ne' (by positivity)]; ring
    _ ≤ Real.logb 2 ((((m + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) ^ (q + 1)) :=
        Real.logb_le_logb_of_le one_lt_two (pow_pos hpos' _) (pow_le_pow_left₀ hpos'.le h1 _)
    _ ≤ Real.logb 2 ((m + 1).choose (q + 1)) :=
        Real.logb_le_logb_of_le one_lt_two (pow_pos hpos _) hc

lemma expand {K : Type*} [Field K] [DecidableEq K] (f : K → K) (a b : K) (S P : Finset K)
    (hSP : S ⊆ P) (hfP : ∀ x ∈ S, f x ∈ P) (i : ℕ) :
    ∑ x ∈ S, (a * x ^ i + b * f x ^ i) =
      ∑ y ∈ P, ((if y ∈ S then a else 0) + b * ((S.filter (fun x => f x = y)).card : K)) * y ^ i := by
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_subset hSP (fun y _ hy => by simp [hy])]
    exact Finset.sum_congr rfl fun y hy => by rw [if_pos hy]
  · rw [← Finset.sum_fiberwise_of_maps_to hfP]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => b * y ^ i)
      (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const, nsmul_eq_mul]
    ring

lemma inj_core {K : Type*} [Field K] [DecidableEq K] (f : K → K) (a b : K) (ha : a ≠ 0)
    (L p : ℕ) (hpL : 4 * p ≤ L) (B : Finset K) (hB : ∀ x ∈ B, f x ∉ B) (T T' : Finset K)
    (hT : T ⊆ B) (hT' : T' ⊆ B) (hc : T.card = p) (hc' : T'.card = p)
    (h : ∀ i : ℕ, i < L → ∑ x ∈ T, (a * x ^ i + b * f x ^ i) =
      ∑ x ∈ T', (a * x ^ i + b * f x ^ i)) :
    T ⊆ T' := by
  set P : Finset K := T ∪ T' ∪ T.image f ∪ T'.image f with hP
  have hPc : P.card ≤ L := by
    have h1 := Finset.card_union_le (T ∪ T' ∪ T.image f) (T'.image f)
    have h2 := Finset.card_union_le (T ∪ T') (T.image f)
    have h3 := Finset.card_union_le T T'
    have h4 := Finset.card_image_le (s := T) (f := f)
    have h5 := Finset.card_image_le (s := T') (f := f)
    have h6 : P.card = (T ∪ T' ∪ T.image f ∪ T'.image f).card := by rw [hP]
    omega
  have hTP : T ⊆ P := fun x hx => by simp [hP, hx]
  have hT'P : T' ⊆ P := fun x hx => by simp [hP, hx]
  have hfT : ∀ x ∈ T, f x ∈ P := fun x hx => by
    simp only [hP, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
  have hfT' : ∀ x ∈ T', f x ∈ P := fun x hx => by
    simp only [hP, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨x, hx, rfl⟩
  have hz := vand P (fun y => ((if y ∈ T then a else 0) +
      b * ((T.filter (fun x => f x = y)).card : K)) -
      ((if y ∈ T' then a else 0) + b * ((T'.filter (fun x => f x = y)).card : K))) L hPc
    (fun i hi => by
      have := h i hi
      rw [expand f a b T P hTP hfT, expand f a b T' P hT'P hfT'] at this
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [this, sub_self])
  intro y hy
  have hyB := hT hy
  have e1 : T.filter (fun x => f x = y) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro x hx hfx; exact hB x (hT hx) (hfx ▸ hyB)
  have e2 : T'.filter (fun x => f x = y) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro x hx hfx; exact hB x (hT' hx) (hfx ▸ hyB)
  have := hz y (hTP hy)
  simp only [e1, e2, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero, if_pos hy] at this
  by_contra hy'
  rw [if_neg hy', sub_zero] at this
  exact ha this

end L330

open L330 in
theorem solution {K : Type*} [Field K] [Algebra (ZMod 2) K] (A : Finset K) (f : K → K)
    (hf : ∀ x ∈ A, f x ≠ x) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (L p : ℕ) (hpL : 4 * p ≤ L)
    (hA12 : 12 ≤ A.card) (hAp : 4 * p ≤ A.card) :
    Real.logb 2 ((A.card / 3).choose p) ≤
        (Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
          ((fun x : K => fun i : Fin L => a * x ^ (i : ℕ) + b * f x ^ (i : ℕ)) '' (A : Set K))) : ℝ) ∧
      (p : ℝ) * Real.logb 2 A.card - p * Real.logb 2 (4 * p) ≤
        Real.logb 2 ((A.card / 3).choose p) := by
  classical
  refine ⟨?_, clause2 A.card p hA12 hAp⟩
  obtain ⟨B, hBA, hBcard, hB⟩ := exists_indep f A hf
  haveI : Module.Finite (ZMod 2) (Submodule.span (ZMod 2)
      ((fun x : K => fun i : Fin L => a * x ^ (i : ℕ) + b * f x ^ (i : ℕ)) '' (A : Set K))) :=
    FiniteDimensional.span_of_finite (ZMod 2) (A.finite_toSet.image _)
  haveI : Finite (Submodule.span (ZMod 2)
      ((fun x : K => fun i : Fin L => a * x ^ (i : ℕ) + b * f x ^ (i : ℕ)) '' (A : Set K))) :=
    Module.finite_of_finite (ZMod 2)
  have hcardV := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Submodule.span (ZMod 2)
      ((fun x : K => fun i : Fin L => a * x ^ (i : ℕ) + b * f x ^ (i : ℕ)) '' (A : Set K)))
  rw [Nat.card_zmod] at hcardV
  let g : (B.powersetCard p) → Submodule.span (ZMod 2)
      ((fun x : K => fun i : Fin L => a * x ^ (i : ℕ) + b * f x ^ (i : ℕ)) '' (A : Set K)) :=
    fun T => ⟨∑ x ∈ T.1, (fun i : Fin L => a * x ^ (i : ℕ) + b * f x ^ (i : ℕ)),
      Submodule.sum_mem _ (fun x hx => Submodule.subset_span
        ⟨x, hBA ((Finset.mem_powersetCard.1 T.2).1 hx), rfl⟩)⟩
  have hg : Function.Injective g := by
    intro T T' hTT
    have hval : ∑ x ∈ T.1, (fun i : Fin L => a * x ^ (i : ℕ) + b * f x ^ (i : ℕ)) =
        ∑ x ∈ T'.1, (fun i : Fin L => a * x ^ (i : ℕ) + b * f x ^ (i : ℕ)) :=
      congrArg Subtype.val hTT
    have hi : ∀ i : ℕ, i < L → ∑ x ∈ T.1, (a * x ^ i + b * f x ^ i) =
        ∑ x ∈ T'.1, (a * x ^ i + b * f x ^ i) := by
      intro i hi
      have := congrFun hval ⟨i, hi⟩
      simpa [Finset.sum_apply] using this
    have m1 := Finset.mem_powersetCard.1 T.2
    have m2 := Finset.mem_powersetCard.1 T'.2
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le
      (inj_core f a b ha L p hpL B hB T.1 T'.1 m1.1 m2.1 m1.2 m2.2 hi)
    rw [m1.2, m2.2]
  have hle := Nat.card_le_card_of_injective g hg
  rw [hcardV, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard] at hle
  have hmono : (A.card / 3).choose p ≤ B.card.choose p := Nat.choose_le_choose p (by omega)
  have hpos : 0 < (A.card / 3).choose p := Nat.choose_pos (by omega)
  rw [Real.logb_le_iff_le_rpow one_lt_two (by exact_mod_cast hpos), Real.rpow_natCast]
  exact_mod_cast hmono.trans hle
