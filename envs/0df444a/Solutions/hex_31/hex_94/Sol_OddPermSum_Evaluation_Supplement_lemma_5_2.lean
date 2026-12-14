-- Prove2me | solution 1 for OddPermSum.Evaluation.Supplement.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:37:42.220231+00:00
-- url     : https://prove2.me/submissions/4f148c4d-00f1-4651-b761-218aaed99539

import Definitions.hex_0a.hex_0f.Def_OddPermSum_Evaluation_Supplement_generatingPolynomial

set_option autoImplicit false

open OddPermSum.Evaluation OddPermSum.Evaluation.Supplement

namespace P2M_319446f2

open Equiv

lemma phi_eq {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    phi A = ∑ π : Perm (Fin n), if Perm.sign π = -1 then ∏ i, A i (π i) else 0 := by
  unfold phi oddPolynomial
  rw [map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  split_ifs <;> simp

/-- arc set of a permutation -/
def arcset {n : ℕ} (π : Perm (Fin n)) : Finset (Fin n × Fin n) :=
  π.support.image (fun i => (i, π i))

lemma card_arcset {n : ℕ} (π : Perm (Fin n)) : (arcset π).card = π.support.card := by
  unfold arcset
  apply Finset.card_image_of_injective
  intro a b h
  exact congrArg Prod.fst h

lemma arcset_injective {n : ℕ} : Function.Injective (arcset (n := n)) := by
  intro π₁ π₂ h
  ext x
  by_cases h1 : x ∈ π₁.support
  · have hm : (x, π₁ x) ∈ arcset π₂ := by rw [← h]; exact Finset.mem_image_of_mem _ h1
    obtain ⟨y, _, hyx⟩ := Finset.mem_image.mp hm
    simp only [Prod.mk.injEq] at hyx
    obtain ⟨rfl, h'⟩ := hyx
    rw [h']
  · by_cases h2 : x ∈ π₂.support
    · have hm : (x, π₂ x) ∈ arcset π₁ := by rw [h]; exact Finset.mem_image_of_mem _ h2
      obtain ⟨y, _, hyx⟩ := Finset.mem_image.mp hm
      simp only [Prod.mk.injEq] at hyx
      obtain ⟨rfl, h'⟩ := hyx
      rw [h']
    · rw [Perm.notMem_support] at h1 h2
      rw [h1, h2]

lemma exists_even_factor {n : ℕ} (π : Perm (Fin n)) (h : Perm.sign π = -1) :
    ∃ c ∈ π.cycleFactorsFinset, Even c.support.card := by
  by_contra hne
  push Not at hne
  have h1 : Perm.sign π = 1 := by
    rw [Perm.sign_of_cycleType', Perm.cycleType_def]
    apply Multiset.prod_eq_one
    intro u hu
    simp only [Multiset.map_map, Multiset.mem_map, Function.comp] at hu
    obtain ⟨c, hc, rfl⟩ := hu
    have hodd : Odd c.support.card := Nat.not_even_iff_odd.mp (hne c hc)
    rw [hodd.neg_one_pow]
    simp
  rw [h1] at h
  exact absurd h (by decide)

lemma zip_eq {α : Type*} [DecidableEq α] (a : α) (t : List α) (hnd : (a :: t).Nodup) :
    (a :: t ++ [a]).zip (a :: t ++ [a]).tail = (a :: t).map (fun y => (y, (a :: t).formPerm y)) := by
  apply List.ext_getElem
  · simp
  · intro m h1 h2
    simp only [List.getElem_zip, List.getElem_map, List.getElem_tail]
    have hm : m < (a :: t).length := by simpa using h2
    rw [List.formPerm_apply_getElem _ hnd m hm]
    congr 1
    · rw [List.getElem_append_left hm]
    · by_cases hm1 : m + 1 < (a :: t).length
      · rw [List.getElem_append_left hm1]
        simp only [Nat.mod_eq_of_lt hm1]
      · have : m + 1 = (a :: t).length := by omega
        simp only [this, Nat.mod_self]
        rw [List.getElem_append_right (by omega)]
        simp

lemma zip_toFinset {α : Type*} [DecidableEq α] (a : α) (t : List α) (hnd : (a :: t).Nodup) :
    ((a :: t ++ [a]).zip (a :: t ++ [a]).tail).toFinset =
      (a :: t).toFinset.image (fun y => (y, (a :: t).formPerm y)) := by
  rw [zip_eq a t hnd]
  ext x
  simp

lemma card_img {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup) (f : α → α) :
    (l.toFinset.image (fun y => (y, f y))).card = l.length := by
  rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
    List.toFinset_card_of_nodup hnd]

lemma dc_of_list {n : ℕ} (D : Digraph n) (a : Fin n) (t : List (Fin n)) (hnd : (a :: t).Nodup)
    (hlen : 2 ≤ (a :: t).length)
    (harc : ∀ y ∈ (a :: t), (y, (a :: t).formPerm y) ∈ D.arcs) :
    DirectedCycle D ((a :: t).toFinset.image (fun y => (y, (a :: t).formPerm y))) := by
  refine ⟨a :: t ++ [a], ?_, zip_toFinset a t hnd⟩
  rw [card_img _ hnd]
  refine ⟨hlen, by simp, ?_, by rw [List.dropLast_concat]; exact hnd, ?_⟩
  · show (a :: t ++ [a]).head? = (a :: t ++ [a]).getLast?
    rw [List.getLast?_concat]
    rfl
  intro e he
  have he' : e ∈ ((a :: t ++ [a]).zip (a :: t ++ [a]).tail).toFinset := List.mem_toFinset.mpr he
  rw [zip_toFinset a t hnd, Finset.mem_image] at he'
  obtain ⟨y, hy, rfl⟩ := he'
  exact harc y (List.mem_toFinset.mp hy)

lemma list_of_dc {n : ℕ} (D : Digraph n) (C : Finset (Fin n × Fin n)) (h : DirectedCycle D C) :
    ∃ a t, (a :: t).Nodup ∧ 2 ≤ (a :: t).length ∧ (a :: t).length = C.card ∧
      C = (a :: t).toFinset.image (fun y => (y, (a :: t).formPerm y)) := by
  obtain ⟨q, ⟨h2, hlen, hht, hnd, _⟩, hC⟩ := h
  cases q with
  | nil => simp at hlen
  | cons b s =>
    have hs : s ≠ [] := by
      rintro rfl
      simp only [List.length_cons, List.length_nil] at hlen
      omega
    have hlast : (b :: s).getLast? = some b := by rw [← hht]; rfl
    have hq : (b :: s).dropLast ++ [b] = b :: s := List.dropLast_append_getLast? b (by rw [hlast]; rfl)
    rw [List.dropLast_cons_of_ne_nil hs] at hq hnd
    refine ⟨b, s.dropLast, hnd, ?_, ?_, ?_⟩
    · have : (b :: s.dropLast).length = C.card := by
        have := congrArg List.length hq
        simp only [List.length_append, List.length_cons, List.length_nil] at this hlen
        simp only [List.length_cons]
        omega
      omega
    · have := congrArg List.length hq
      simp only [List.length_append, List.length_cons, List.length_nil] at this hlen
      simp only [List.length_cons]
      omega
    · rw [← hC]
      conv_lhs => rw [← hq]
      rw [zip_toFinset b s.dropLast hnd]

lemma mem_evenCycles {n : ℕ} (D : Digraph n) (C : Finset (Fin n × Fin n)) :
    C ∈ evenCycles D ↔ C ⊆ D.arcs ∧ DirectedCycle D C ∧ Even C.card := by
  unfold evenCycles
  simp only [Finset.mem_filter, Finset.mem_powerset]

lemma mem_cyclesAt {n : ℕ} (D : Digraph n) (C : Finset (Fin n × Fin n)) (r : ℕ) :
    C ∈ cyclesAt D r ↔ C ∈ evenCycles D ∧ C.card = r := by
  unfold cyclesAt
  simp only [Finset.mem_filter]

lemma exists_cycle_sub {n : ℕ} (D : Digraph n) (π : Perm (Fin n)) (hs : Perm.sign π = -1)
    (harc : ∀ i ∈ π.support, (i, π i) ∈ D.arcs) :
    ∃ C ∈ evenCycles D, C ⊆ arcset π := by
  obtain ⟨c, hc, heven⟩ := exists_even_factor π hs
  have hsupp : c.support ⊆ π.support := Perm.mem_cycleFactorsFinset_support_le hc
  obtain ⟨hcyc, hagree⟩ := Perm.mem_cycleFactorsFinset_iff.mp hc
  obtain ⟨x, hx⟩ := hcyc.nonempty_support
  have hne : c.toList x ≠ [] := by
    rw [Ne, Perm.toList_eq_nil_iff]
    exact not_not.mpr hx
  obtain ⟨a, t, hat⟩ : ∃ a t, c.toList x = a :: t := by
    cases h : c.toList x with
    | nil => exact absurd h hne
    | cons a t => exact ⟨a, t, rfl⟩
  have hnd : (a :: t).Nodup := hat ▸ Perm.nodup_toList c x
  have hform : (a :: t).formPerm = c := by
    rw [← hat, Perm.formPerm_toList, hcyc.cycleOf_eq (Perm.mem_support.mp hx)]
  have hlen : (a :: t).length = c.support.card := by
    rw [← hat, Perm.length_toList, hcyc.cycleOf_eq (Perm.mem_support.mp hx)]
  have hsupp' : (a :: t).toFinset = c.support := by
    rw [← hform, List.support_formPerm_of_nodup _ hnd]
    intro y hy
    exact Perm.toList_ne_singleton c x y (hat.trans hy)
  have h2 : 2 ≤ (a :: t).length := by
    rw [← hat]
    exact Perm.two_le_length_toList_iff_mem_support.mpr hx
  have harc' : ∀ y ∈ (a :: t), (y, (a :: t).formPerm y) ∈ D.arcs := by
    intro y hy
    have hyc : y ∈ c.support := by rw [← hsupp']; exact List.mem_toFinset.mpr hy
    rw [hform, hagree y hyc]
    exact harc y (hsupp hyc)
  refine ⟨(a :: t).toFinset.image (fun y => (y, (a :: t).formPerm y)), ?_, ?_⟩
  · rw [mem_evenCycles]
    refine ⟨?_, dc_of_list D a t hnd h2 harc', ?_⟩
    · intro e he
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
      exact harc' y (List.mem_toFinset.mp hy)
    · rw [card_img _ hnd, hlen]
      exact heven
  · intro e he
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
    have hyc : y ∈ c.support := by rw [← hsupp']; exact hy
    unfold arcset
    rw [hform, hagree y hyc]
    exact Finset.mem_image_of_mem _ (hsupp hyc)


section Poly

variable {F : Type*} [Field F]

noncomputable def w {n : ℕ} (D : Digraph n) (i j : Fin n) : MvPolynomial D.Arc F :=
  if h : (i, j) ∈ D.arcs then MvPolynomial.X ⟨(i, j), h⟩ else 0

noncomputable def W {n : ℕ} (D : Digraph n) (π : Perm (Fin n)) : MvPolynomial D.Arc F :=
  ∏ i ∈ π.support, w (F := F) D i (π i)

lemma symb_eq {n : ℕ} (D : Digraph n) (i j : Fin n) :
    symbolicAdjacency (F := F) D i j = Polynomial.C (w (F := F) D i j) := by
  unfold symbolicAdjacency w
  by_cases h : (i, j) ∈ D.arcs <;> simp [h]

lemma M_apply {n : ℕ} (D : Digraph n) (i j : Fin n) :
    (1 + (Polynomial.X : Polynomial (MvPolynomial D.Arc F)) • symbolicAdjacency (F := F) D) i j =
      (if i = j then 1 else 0) + Polynomial.X * Polynomial.C (w (F := F) D i j) := by
  rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, symb_eq]

lemma w_self {n : ℕ} (D : Digraph n) (i : Fin n) : w (F := F) D i i = 0 := by
  unfold w
  rw [dif_neg (D.loopless i)]

lemma prod_M {n : ℕ} (D : Digraph n) (π : Perm (Fin n)) :
    ∏ i, (1 + (Polynomial.X : Polynomial (MvPolynomial D.Arc F)) • symbolicAdjacency (F := F) D)
        i (π i) =
      Polynomial.C (W (F := F) D π) * Polynomial.X ^ π.support.card := by
  rw [← Finset.prod_subset (Finset.subset_univ π.support)]
  · calc _ = ∏ i ∈ π.support, (Polynomial.C (w (F := F) D i (π i)) * Polynomial.X) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [M_apply, if_neg (Perm.mem_support.mp hi).symm, zero_add, mul_comm]
      _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod]
          rfl
  · intro i _ hi
    rw [Perm.notMem_support] at hi
    rw [hi, M_apply, if_pos rfl, w_self, map_zero, mul_zero, add_zero]

lemma gen_eq {n : ℕ} (D : Digraph n) :
    generatingQ (F := F) D = ∑ π : Perm (Fin n),
      if Perm.sign π = -1 then Polynomial.C (W (F := F) D π) * Polynomial.X ^ π.support.card
      else 0 := by
  unfold generatingQ
  rw [phi_eq]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [prod_M]

lemma coeff_gen {n : ℕ} (D : Digraph n) (r : ℕ) :
    (generatingQ (F := F) D).coeff r = ∑ π : Perm (Fin n),
      if Perm.sign π = -1 ∧ π.support.card = r then W (F := F) D π else 0 := by
  rw [gen_eq, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases h1 : Perm.sign π = -1
  · by_cases h2 : π.support.card = r
    · rw [if_pos h1, if_pos ⟨h1, h2⟩, Polynomial.coeff_C_mul_X_pow, if_pos h2.symm]
    · rw [if_pos h1, if_neg (fun h => h2 h.2), Polynomial.coeff_C_mul_X_pow,
        if_neg (fun h => h2 h.symm)]
  · rw [if_neg h1, if_neg (fun h => h1 h.1), Polynomial.coeff_zero]

lemma arcs_of_W_ne_zero {n : ℕ} (D : Digraph n) (π : Perm (Fin n)) (h : W (F := F) D π ≠ 0) :
    ∀ i ∈ π.support, (i, π i) ∈ D.arcs := by
  intro i hi
  by_contra hn
  apply h
  unfold W
  apply Finset.prod_eq_zero hi
  unfold w
  rw [dif_neg hn]

lemma W_eq {n : ℕ} (D : Digraph n) (π : Perm (Fin n))
    (harc : ∀ i ∈ π.support, (i, π i) ∈ D.arcs) :
    W (F := F) D π = cycleMonomial (F := F) D (arcset π) := by
  unfold W cycleMonomial
  rw [← Finset.prod_filter]
  apply Finset.prod_bij (fun i hi => (⟨(i, π i), harc i hi⟩ : D.Arc))
  · intro i hi
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hi⟩
  · intro a ha b hb hab
    exact congrArg Prod.fst (congrArg Subtype.val hab)
  · intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp he.2
    exact ⟨i, hi, Subtype.ext hie⟩
  · intro i hi
    unfold w
    rw [dif_pos (harc i hi)]

lemma sum_ne_zero {n : ℕ} (D : Digraph n) (S : Finset (Finset (Fin n × Fin n))) (ℓ : ℕ)
    (hS : ∀ C ∈ S, C ⊆ D.arcs ∧ C.card = ℓ) (C₀ : Finset (Fin n × Fin n)) (h₀ : C₀ ∈ S) :
    ∑ C ∈ S, cycleMonomial (F := F) D C ≠ 0 := by
  classical
  intro hsum
  have key : ∀ C ∈ S, MvPolynomial.eval (fun e : D.Arc => if e.val ∈ C₀ then (1 : F) else 0)
      (cycleMonomial (F := F) D C) = if C = C₀ then 1 else 0 := by
    intro C hC
    unfold cycleMonomial
    rw [map_prod]
    split_ifs with hCC
    · subst hCC
      apply Finset.prod_eq_one
      intro e _
      split_ifs with h1 <;> simp [h1]
    · have hns : ¬ C ⊆ C₀ := by
        intro hsub
        exact hCC (Finset.eq_of_subset_of_card_le hsub (by rw [(hS C hC).2, (hS C₀ h₀).2]))
      obtain ⟨x, hxC, hxC₀⟩ := Finset.not_subset.mp hns
      apply Finset.prod_eq_zero (Finset.mem_univ ⟨x, (hS C hC).1 hxC⟩)
      simp [hxC, hxC₀]
  have := congrArg (MvPolynomial.eval (fun e : D.Arc => if e.val ∈ C₀ then (1 : F) else 0)) hsum
  rw [map_sum, Finset.sum_congr rfl key, Finset.sum_ite_eq' S C₀, if_pos h₀, map_zero] at this
  exact one_ne_zero this

lemma coeff_main {n : ℕ} (D : Digraph n) (ℓ : ℕ) (hℓ : IsShortest D ℓ) :
    (generatingQ (F := F) D).coeff ℓ = ∑ C ∈ cyclesAt D ℓ, cycleMonomial (F := F) D C := by
  rw [coeff_gen, ← Finset.sum_filter]
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun π : Perm (Fin n) =>
      (Perm.sign π = -1 ∧ π.support.card = ℓ) ∧ ∀ i ∈ π.support, (i, π i) ∈ D.arcs))]
  rotate_left
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact hπ.1
  · intro π hπ hπT
    by_contra hW
    apply hπT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact ⟨hπ, arcs_of_W_ne_zero D π hW⟩
  rw [Finset.sum_congr rfl (fun π hπ => W_eq (F := F) D π (Finset.mem_filter.mp hπ).2.2)]
  rw [← Finset.sum_image (fun π₁ _ π₂ _ h => arcset_injective h)]
  congr 1
  ext C
  constructor
  · intro hC
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    obtain ⟨⟨hs, hcard⟩, harc⟩ := hπ
    obtain ⟨C₁, hC₁, hsub⟩ := exists_cycle_sub D π hs harc
    have h1 := hℓ.2 C₁ hC₁
    have heq : C₁ = arcset π :=
      Finset.eq_of_subset_of_card_le hsub (by rw [card_arcset, hcard]; exact h1)
    rw [← heq, mem_cyclesAt]
    exact ⟨hC₁, by rw [heq, card_arcset, hcard]⟩
  · intro hC
    rw [mem_cyclesAt] at hC
    obtain ⟨hCe, hCcard⟩ := hC
    obtain ⟨hCsub, hdc, heven⟩ := (mem_evenCycles D C).mp hCe
    obtain ⟨a, t, hnd, h2, hlen, hCeq⟩ := list_of_dc D C hdc
    have hsupp : ((a :: t).formPerm).support = (a :: t).toFinset := by
      apply List.support_formPerm_of_nodup _ hnd
      intro y hy
      rw [hy] at h2
      simp at h2
    have harcset : arcset (a :: t).formPerm = C := by
      unfold arcset
      rw [hsupp, hCeq]
    refine Finset.mem_image.mpr ⟨(a :: t).formPerm, ?_, harcset⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [(List.isCycle_formPerm hnd h2).sign, hsupp, List.toFinset_card_of_nodup hnd, hlen,
        heven.neg_one_pow]
    · rw [hsupp, List.toFinset_card_of_nodup hnd, hlen, hCcard]
    · intro i hi
      apply hCsub
      rw [← harcset]
      exact Finset.mem_image_of_mem _ hi

lemma deriv_cm {n : ℕ} (D : Digraph n) (e : D.Arc) (C : Finset (Fin n × Fin n)) :
    MvPolynomial.X e * MvPolynomial.pderiv e (cycleMonomial (F := F) D C) =
      if e.val ∈ C then cycleMonomial (F := F) D C else 0 := by
  unfold cycleMonomial
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
  have hQ : MvPolynomial.pderiv e (∏ a ∈ Finset.univ.erase e,
      (if a.val ∈ C then MvPolynomial.X a else 1 : MvPolynomial D.Arc F)) = 0 := by
    apply Finset.prod_induction _ (fun p => MvPolynomial.pderiv e p = 0)
    · intro p q hp hq
      rw [Derivation.leibniz, hp, hq, smul_zero, smul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · intro a ha
      have hae : a ≠ e := Finset.ne_of_mem_erase ha
      split_ifs
      · exact MvPolynomial.pderiv_X_of_ne hae
      · exact Derivation.map_one_eq_zero _
  rw [Derivation.leibniz, hQ, smul_zero, zero_add]
  split_ifs with h
  · rw [MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one, mul_comm]
  · rw [Derivation.map_one_eq_zero, smul_zero, mul_zero]

lemma coeff_arcQ {n : ℕ} (D : Digraph n) (e : D.Arc) (r : ℕ) :
    (arcQ (F := F) D e).coeff r =
      MvPolynomial.X e * MvPolynomial.pderiv e ((generatingQ (F := F) D).coeff r) := by
  unfold arcQ
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero, mul_zero]

end Poly

end P2M_319446f2

open P2M_319446f2 in
theorem solution {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    (D : Digraph n) (ℓ : ℕ) (hℓ : IsShortest D ℓ) (e : D.Arc) :
    (arcQ (F := F) D e).coeff ℓ =
      ∑ C ∈ (cyclesAt D ℓ).filter (fun C => e.val ∈ C), cycleMonomial (F := F) D C ∧
    ((arcQ (F := F) D e).coeff ℓ ≠ 0 ↔ e.val ∈ shortestArcs D ℓ) := by
  have h1 : (arcQ (F := F) D e).coeff ℓ =
      ∑ C ∈ (cyclesAt D ℓ).filter (fun C => e.val ∈ C), cycleMonomial (F := F) D C := by
    rw [coeff_arcQ, coeff_main D ℓ hℓ, map_sum, Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun C _ => deriv_cm D e C
  refine ⟨h1, ?_⟩
  rw [h1]
  constructor
  · intro hne
    obtain ⟨C, hC⟩ := Finset.nonempty_of_sum_ne_zero hne
    rw [Finset.mem_filter] at hC
    unfold shortestArcs
    exact Finset.mem_biUnion.mpr ⟨C, hC.1, hC.2⟩
  · intro hmem
    unfold shortestArcs at hmem
    obtain ⟨C₀, hC₀, he⟩ := Finset.mem_biUnion.mp hmem
    refine sum_ne_zero D _ ℓ ?_ C₀ (Finset.mem_filter.mpr ⟨hC₀, he⟩)
    intro C hC
    rw [Finset.mem_filter, mem_cyclesAt] at hC
    exact ⟨((mem_evenCycles D C).mp hC.1.1).1, hC.1.2⟩
