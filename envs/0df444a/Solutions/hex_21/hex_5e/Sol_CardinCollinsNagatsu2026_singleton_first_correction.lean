-- Prove2me | solution 1 for CardinCollinsNagatsu2026.singleton_first_correction
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:12:58.838399+00:00
-- url     : https://prove2.me/submissions/6f8c5824-ecfe-49b0-b8ef-558fa862cb2b

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026.Base

open CardinCollinsNagatsu2026 Finset

variable {N : ℕ}

lemma monomial_eq_ite (E : Finset (Fin N × Fin N)) (g : Equiv.Perm (Fin N)) :
    monomial E g = if (∀ e ∈ E, g e.1 = e.2) then 1 else 0 := by
  unfold monomial entry
  rw [Finset.prod_ite_zero]
  simp

/-- The number of permutations fixing a set `I` pointwise. -/
lemma card_fix (I : Finset (Fin N)) :
    (univ.filter (fun g : Equiv.Perm (Fin N) => ∀ i ∈ I, g i = i)).card =
      (N - I.card).factorial := by
  classical
  have h1 : Fintype.card {x : Fin N // x ∉ I} = N - I.card := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ I)]
    simp
  rw [← Fintype.card_subtype]
  have e1 : {g : Equiv.Perm (Fin N) // ∀ i ∈ I, g i = i} ≃
      {f : Equiv.Perm (Fin N) // ∀ a, ¬ (a ∉ I) → f a = a} :=
    Equiv.subtypeEquivRight (fun g => by simp)
  rw [Fintype.card_congr e1,
    Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm (fun x : Fin N => x ∉ I)).symm,
    Fintype.card_perm, h1]

lemma exists_perm_of_matching (E : Finset (Fin N × Fin N)) (hE : IsMatching E) :
    ∃ g : Equiv.Perm (Fin N), ∀ e ∈ E, g e.1 = e.2 := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a E ha ih =>
    have hE' : IsMatching E := fun e he e' he' h =>
      hE e (mem_insert_of_mem he) e' (mem_insert_of_mem he') h
    obtain ⟨g, hg⟩ := ih hE'
    refine ⟨Equiv.swap (g a.1) a.2 * g, ?_⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · simp
    · have hne : e ≠ a := fun h => ha (h ▸ he)
      have h1 : e.1 ≠ a.1 := fun h =>
        hne (hE e (mem_insert_of_mem he) a (mem_insert_self _ _) (Or.inl h))
      have h2 : e.2 ≠ a.2 := fun h =>
        hne (hE e (mem_insert_of_mem he) a (mem_insert_self _ _) (Or.inr h))
      rw [Equiv.Perm.mul_apply, hg e he]
      apply Equiv.swap_apply_of_ne_of_ne
      · rw [← hg e he]; exact fun h => h1 (g.injective h)
      · exact h2

lemma card_image_fst (E : Finset (Fin N × Fin N)) (hE : IsMatching E) :
    (E.image Prod.fst).card = E.card :=
  Finset.card_image_of_injOn (fun e he e' he' h => hE e he e' he' (Or.inl h))

lemma card_le_of_matching (E : Finset (Fin N × Fin N)) (hE : IsMatching E) : E.card ≤ N := by
  rw [← card_image_fst E hE]
  exact (Finset.card_le_univ _).trans (by simp)

lemma card_matching (E : Finset (Fin N × Fin N)) (hE : IsMatching E) :
    (univ.filter (fun g : Equiv.Perm (Fin N) => ∀ e ∈ E, g e.1 = e.2)).card =
      (N - E.card).factorial := by
  classical
  obtain ⟨g₀, hg₀⟩ := exists_perm_of_matching E hE
  rw [← card_image_fst E hE, ← card_fix (E.image Prod.fst)]
  apply Finset.card_bij (fun g _ => g₀⁻¹ * g)
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    rw [Equiv.Perm.mul_apply, hg e he, ← hg₀ e he]
    simp
  · intro g _ g' _ h
    exact mul_left_cancel h
  · intro h hh
    simp only [mem_filter, mem_univ, true_and] at hh
    refine ⟨g₀ * h, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and]
    intro e he
    rw [Equiv.Perm.mul_apply, hh e.1 (Finset.mem_image_of_mem _ he), hg₀ e he]

lemma filter_not_matching (E : Finset (Fin N × Fin N)) (hE : ¬ IsMatching E) :
    (univ.filter (fun g : Equiv.Perm (Fin N) => ∀ e ∈ E, g e.1 = e.2)) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro g _ hg
  apply hE
  intro e he e' he' h
  have h1 : e.1 = e'.1 := by
    rcases h with h | h
    · exact h
    · apply g.injective; rw [hg e he, hg e' he', h]
  have h2 : e.2 = e'.2 := by rw [← hg e he, ← hg e' he', h1]
  exact Prod.ext h1 h2

theorem permExp_monomial' (E : Finset (Fin N × Fin N)) :
    permExp N (monomial E) = matchProb N E := by
  classical
  unfold permExp matchProb
  have hsum : ∑ g : Equiv.Perm (Fin N), monomial E g =
      ((univ.filter (fun g : Equiv.Perm (Fin N) => ∀ e ∈ E, g e.1 = e.2)).card : ℝ) := by
    simp only [monomial_eq_ite]
    rw [Finset.sum_boole]
  rw [hsum]
  by_cases hE : IsMatching E
  · rw [if_pos hE, card_matching E hE]
    have hle : E.card ≤ N := card_le_of_matching E hE
    have hfac := Nat.factorial_mul_descFactorial hle
    rw [← hfac]
    push_cast
    have h1 : ((N - E.card).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (N.descFactorial E.card : ℝ) ≠ 0 := by
      have : N.descFactorial E.card ≠ 0 := by
        rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
      exact_mod_cast this
    field_simp
  · rw [if_neg hE, filter_not_matching E hE]
    simp

end CardinCollinsNagatsu2026.Base

namespace CardinCollinsNagatsu2026.Lin

open CardinCollinsNagatsu2026 CardinCollinsNagatsu2026.Base Finset

variable {N : ℕ}

lemma permExp_sum {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm (Fin N) → ℝ) :
    permExp N (fun g => ∑ i ∈ s, f i g) = ∑ i ∈ s, permExp N (f i) := by
  unfold permExp
  rw [Finset.sum_comm, Finset.sum_div]

lemma permExp_mul_const (f : Equiv.Perm (Fin N) → ℝ) (c : ℝ) :
    permExp N (fun g => f g * c) = permExp N f * c := by
  unfold permExp
  rw [← Finset.sum_mul]
  ring

lemma permExp_add (f h : Equiv.Perm (Fin N) → ℝ) :
    permExp N (fun g => f g + h g) = permExp N f + permExp N h := by
  unfold permExp
  rw [Finset.sum_add_distrib, add_div]

lemma permExp_sub (f h : Equiv.Perm (Fin N) → ℝ) :
    permExp N (fun g => f g - h g) = permExp N f - permExp N h := by
  unfold permExp
  rw [Finset.sum_sub_distrib, sub_div]

lemma permExp_const (c : ℝ) : permExp N (fun _ => c) = c := by
  unfold permExp
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have : (N.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma isMatching_singleton (e : Fin N × Fin N) : IsMatching ({e} : Finset (Fin N × Fin N)) := by
  intro a ha b hb _
  rw [Finset.mem_singleton] at ha hb
  rw [ha, hb]

lemma isMatching_subset {A B : Finset (Fin N × Fin N)} (h : A ⊆ B) (hB : IsMatching B) :
    IsMatching A := fun e he e' he' hh => hB e (h he) e' (h he') hh

lemma matchProb_of_matching {E : Finset (Fin N × Fin N)} (hE : IsMatching E) :
    matchProb N E = 1 / (N.descFactorial E.card : ℝ) := by
  unfold matchProb
  rw [if_pos hE]

lemma matchProb_of_not_matching {E : Finset (Fin N × Fin N)} (hE : ¬ IsMatching E) :
    matchProb N E = 0 := by
  unfold matchProb
  rw [if_neg hE]

lemma permExp_entry (e : Fin N × Fin N) : permExp N (entry e) = 1 / (N : ℝ) := by
  have h : entry e = monomial {e} := by
    funext g
    simp [monomial]
  rw [h, permExp_monomial', matchProb_of_matching (isMatching_singleton e)]
  simp

lemma prod_monomial {ι : Type*} (A : Finset ι) (E : ι → Finset (Fin N × Fin N))
    (g : Equiv.Perm (Fin N)) : ∏ t ∈ A, monomial (E t) g = monomial (A.biUnion E) g := by
  classical
  simp only [monomial_eq_ite]
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const_one]
  by_cases h : ∀ t ∈ A, ∀ e ∈ E t, g e.1 = e.2
  · rw [if_pos h, if_pos]
    intro e he
    obtain ⟨t, ht, he⟩ := Finset.mem_biUnion.mp he
    exact h t ht e he
  · rw [if_neg h, if_neg]
    intro h'
    exact h (fun t ht e he => h' e (Finset.mem_biUnion.mpr ⟨t, ht, he⟩))

lemma monomial_eq_prod (A : Finset (Fin N × Fin N)) (g : Equiv.Perm (Fin N)) :
    ∏ e ∈ A, entry e g = monomial A g := rfl

/-- Expansion of a product of centered entries. -/
lemma permExp_prod_centered (S : Finset (Fin N × Fin N)) :
    permExp N (fun g => ∏ e ∈ S, centered N (entry e) g) =
      ∑ A ∈ S.powerset, matchProb N A * (-1 / (N : ℝ)) ^ (S \ A).card := by
  have h1 : ∀ g, ∏ e ∈ S, centered N (entry e) g =
      ∑ A ∈ S.powerset, monomial A g * (-1 / (N : ℝ)) ^ (S \ A).card := by
    intro g
    simp only [centered, permExp_entry, sub_eq_add_neg]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_const, monomial_eq_prod]
    congr 2
    ring
  simp only [h1]
  rw [permExp_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [permExp_mul_const, permExp_monomial']

end CardinCollinsNagatsu2026.Lin

namespace CardinCollinsNagatsu2026.Thm

open CardinCollinsNagatsu2026 CardinCollinsNagatsu2026.Base CardinCollinsNagatsu2026.Lin Finset

theorem power_reduction' {N : ℕ} (_hN : 1 ≤ N) (e : Fin N × Fin N) (ℓ : ℕ)
    (g : Equiv.Perm (Fin N)) :
    (centered N (entry e) g) ^ ℓ = alphaCoef N ℓ * centered N (entry e) g + betaCoef N ℓ ∧
    (centered N (entry e) g) ^ ℓ = alphaCoef N ℓ * entry e g + (-1 / (N : ℝ)) ^ ℓ := by
  unfold centered
  rw [permExp_entry]
  unfold entry alphaCoef betaCoef
  split_ifs
  · constructor <;> ring
  · constructor
    · have : (0 - 1 / (N : ℝ)) = -1 / (N : ℝ) := by ring
      rw [this]; ring
    · have : (0 - 1 / (N : ℝ)) = -1 / (N : ℝ) := by ring
      rw [this]; ring

theorem two_blocks' {N : ℕ} (E1 E2 : Finset (Fin N × Fin N)) :
    permExp N (fun g => centered N (monomial E1) g * centered N (monomial E2) g) =
      matchProb N (E1 ∪ E2) - matchProb N E1 * matchProb N E2 := by
  classical
  have hmul : ∀ g, monomial E1 g * monomial E2 g = monomial (E1 ∪ E2) g := by
    intro g
    have := prod_monomial (N := N) ({true, false} : Finset Bool)
      (fun b => if b then E1 else E2) g
    rw [Finset.prod_pair (by decide)] at this
    simp only [if_true, Bool.false_eq_true, if_false] at this
    rw [this]
    congr 1
    ext e
    simp
  have h1 : ∀ g, centered N (monomial E1) g * centered N (monomial E2) g =
      monomial (E1 ∪ E2) g - monomial E1 g * matchProb N E2 - monomial E2 g * matchProb N E1 +
        matchProb N E1 * matchProb N E2 := by
    intro g
    simp only [centered, permExp_monomial']
    rw [← hmul]
    ring
  simp only [h1]
  rw [permExp_add, permExp_sub, permExp_sub, permExp_mul_const, permExp_mul_const, permExp_const,
    permExp_monomial', permExp_monomial', permExp_monomial']
  ring

theorem prop_2_1' {N T : ℕ} (E : Fin T → Finset (Fin N × Fin N)) :
    permExp N (fun g => ∏ t, centered N (monomial (E t)) g) =
      ∑ A ∈ (univ : Finset (Fin T)).powerset,
        (-1 : ℝ) ^ (T - A.card) * matchProb N (A.biUnion E) *
          ∏ t ∈ univ \ A, matchProb N (E t) := by
  classical
  have h1 : ∀ g, ∏ t, centered N (monomial (E t)) g =
      ∑ A ∈ (univ : Finset (Fin T)).powerset, monomial (A.biUnion E) g *
        ((-1 : ℝ) ^ (T - A.card) * ∏ t ∈ univ \ A, matchProb N (E t)) := by
    intro g
    simp only [centered, permExp_monomial', sub_eq_add_neg]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [prod_monomial, Finset.prod_neg, Finset.card_univ_diff, Fintype.card_fin]
  simp only [h1]
  rw [permExp_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [permExp_mul_const, permExp_monomial']
  ring

theorem disjoint_blocks_eq_H' {N T : ℕ} (E : Fin T → Finset (Fin N × Fin N))
    (hm : ∀ t, IsMatching (E t))
    (hd : ∀ t t', t ≠ t' → ∀ e ∈ E t, ∀ e' ∈ E t', e.1 ≠ e'.1 ∧ e.2 ≠ e'.2) :
    permExp N (fun g => ∏ t, centered N (monomial (E t)) g) =
      Hfun N 0 (fun t => (E t).card) := by
  classical
  rw [prop_2_1']
  unfold Hfun
  refine Finset.sum_congr rfl fun A _ => ?_
  have hU : IsMatching (A.biUnion E) := by
    intro e he e' he' h
    obtain ⟨t, -, het⟩ := Finset.mem_biUnion.mp he
    obtain ⟨t', -, het'⟩ := Finset.mem_biUnion.mp he'
    by_cases htt : t = t'
    · subst htt; exact hm t e het e' het' h
    · have := hd t t' htt e het e' het'
      rcases h with h | h
      · exact absurd h this.1
      · exact absurd h this.2
  have hcard : (A.biUnion E).card = ∑ t ∈ A, (E t).card := by
    apply Finset.card_biUnion
    intro t _ t' _ htt
    show Disjoint (E t) (E t')
    rw [Finset.disjoint_left]
    intro e he he'
    exact (hd t t' htt e he e he').1 rfl
  rw [matchProb_of_matching hU, hcard, zero_add]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [matchProb_of_matching (hm t)]

theorem matching_singletons' {N : ℕ} (S : Finset (Fin N × Fin N)) (hS : IsMatching S) :
    permExp N (fun g => ∏ e ∈ S, centered N (entry e) g) =
      ∑ j ∈ Finset.range (S.card + 1), (S.card.choose j : ℝ) *
        (-1 / (N : ℝ)) ^ (S.card - j) / (N.descFactorial j : ℝ) := by
  classical
  rw [permExp_prod_centered]
  have h1 : ∀ A ∈ S.powerset, matchProb N A * (-1 / (N : ℝ)) ^ (S \ A).card =
      (fun j : ℕ => (-1 / (N : ℝ)) ^ (S.card - j) / (N.descFactorial j : ℝ)) A.card := by
    intro A hA
    have hAS : A ⊆ S := Finset.mem_powerset.mp hA
    rw [matchProb_of_matching (isMatching_subset hAS hS), Finset.card_sdiff_of_subset hAS]
    ring
  rw [Finset.sum_congr rfl h1]
  refine (Finset.sum_powerset_apply_card
    (fun j : ℕ => (-1 / (N : ℝ)) ^ (S.card - j) / (N.descFactorial j : ℝ))).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul]
  ring

end CardinCollinsNagatsu2026.Thm

namespace CardinCollinsNagatsu2026.Thm

open CardinCollinsNagatsu2026 CardinCollinsNagatsu2026.Base CardinCollinsNagatsu2026.Lin Finset

lemma card_filter_lt {N k : ℕ} (hk : k ≤ N) :
    (univ.filter (fun i : Fin N => (i : ℕ) < k)).card = k := by
  have : (univ.filter (fun i : Fin N => (i : ℕ) < k)) =
      (univ : Finset (Fin k)).map (Fin.castLEEmb hk) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro h; exact ⟨⟨i, h⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩; exact j.2
  rw [this, card_map, card_univ, Fintype.card_fin]

def diagSet (N k : ℕ) : Finset (Fin N × Fin N) :=
  (univ.filter (fun i : Fin N => (i : ℕ) < k)).image (fun i => (i, i))

lemma diagSet_matching (N k : ℕ) : IsMatching (diagSet N k) := by
  intro e he e' he' h
  simp only [diagSet, mem_image, mem_filter, mem_univ, true_and] at he he'
  obtain ⟨i, -, rfl⟩ := he
  obtain ⟨i', -, rfl⟩ := he'
  rcases h with h | h <;> simp only at h <;> rw [h]

lemma diagSet_card {N k : ℕ} (hk : k ≤ N) : (diagSet N k).card = k := by
  rw [diagSet, Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).1),
    card_filter_lt hk]

lemma diagMoment_eq (N k : ℕ) :
    diagMoment N k = permExp N (fun g => ∏ e ∈ diagSet N k, centered N (entry e) g) := by
  unfold diagMoment diagSet
  congr 1
  funext g
  rw [Finset.prod_image]
  intro a _ b _ h
  exact (Prod.ext_iff.mp h).1

theorem singleton_binomial' (N k : ℕ) (hk : k ≤ N) :
    diagMoment N k = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (-1 / (N : ℝ)) ^ (k - j) /
      (N.descFactorial j : ℝ) := by
  rw [diagMoment_eq, matching_singletons' _ (diagSet_matching N k), diagSet_card hk]

noncomputable def tseq (N : ℕ) (j : ℕ) : ℝ := (N : ℝ) ^ j / (N.descFactorial j : ℝ)

lemma tseq_rel {N j : ℕ} (hj : j < N) : ((N : ℝ) - j) * tseq N (j + 1) = N * tseq N j := by
  unfold tseq
  have h1 : (N.descFactorial (j + 1) : ℝ) = ((N : ℝ) - j) * (N.descFactorial j : ℝ) := by
    rw [Nat.descFactorial_succ]; push_cast [Nat.cast_sub hj.le]; ring
  have h2 : (N.descFactorial j : ℝ) ≠ 0 := by
    have : N.descFactorial j ≠ 0 := by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    exact_mod_cast this
  have h3 : (N : ℝ) - j ≠ 0 := by
    have : (j : ℝ) < N := by exact_mod_cast hj
    linarith
  rw [h1, pow_succ]
  field_simp

noncomputable def fd (t : ℕ → ℝ) (k : ℕ) : ℕ → ℝ := (fwdDiff 1)^[k] t

lemma fd_zero (t : ℕ → ℝ) (j : ℕ) : fd t 0 j = t j := rfl

lemma fd_succ (t : ℕ → ℝ) (k j : ℕ) : fd t (k + 1) j = fd t k (j + 1) - fd t k j := by
  unfold fd
  rw [Function.iterate_succ_apply']
  rfl

lemma fd_rel0 {N j : ℕ} (hj : j < N) :
    ((N : ℝ) - j) * fd (tseq N) 1 j = j * fd (tseq N) 0 j := by
  have e := fd_succ (tseq N) 0 j
  rw [fd_zero, fd_zero] at e
  rw [e, fd_zero]
  linear_combination tseq_rel hj

lemma fd_rel {N : ℕ} (k : ℕ) : ∀ j : ℕ, j + k + 1 < N →
    ((N : ℝ) - j) * fd (tseq N) (k + 2) j =
      ((k : ℝ) + 1) * fd (tseq N) (k + 1) (j + 1) + j * fd (tseq N) (k + 1) j +
        ((k : ℝ) + 1) * fd (tseq N) k (j + 1) := by
  induction k with
  | zero =>
    intro j hj
    have A := fd_rel0 (N := N) (j := j + 1) (by omega)
    have B := fd_rel0 (N := N) (j := j) (by omega)
    have e1 := fd_succ (tseq N) 1 j
    have e3 := fd_succ (tseq N) 0 j
    push_cast at A ⊢
    linear_combination ((N : ℝ) - j) * e1 + A - B - (j : ℝ) * e3
  | succ k ih =>
    intro j hj
    have A := ih (j + 1) (by omega)
    have B := ih j (by omega)
    have e1 := fd_succ (tseq N) (k + 2) j
    have e2 := fd_succ (tseq N) (k + 1) (j + 1)
    have e3 := fd_succ (tseq N) (k + 1) j
    have e4 := fd_succ (tseq N) k (j + 1)
    push_cast at A ⊢
    linear_combination ((N : ℝ) - j) * e1 + A - B - ((k : ℝ) + 1) * e2 - (j : ℝ) * e3 -
      ((k : ℝ) + 1) * e4

lemma fd_rec {N m : ℕ} (hm : m + 2 ≤ N) :
    ((N : ℝ) - (m + 1)) * fd (tseq N) (m + 2) 0 =
      2 * ((m : ℝ) + 1) * fd (tseq N) (m + 1) 0 + ((m : ℝ) + 1) * fd (tseq N) m 0 := by
  have R := fd_rel (N := N) m 0 (by omega)
  have e1 := fd_succ (tseq N) (m + 1) 0
  have e2 := fd_succ (tseq N) m 0
  push_cast at R
  linear_combination R - ((m : ℝ) + 1) * e1 - ((m : ℝ) + 1) * e2

lemma diag_eq_fd {N k : ℕ} (hk : k ≤ N) (hN : 1 ≤ N) :
    diagMoment N k = fd (tseq N) k 0 / (N : ℝ) ^ k := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [singleton_binomial' N k hk]
  unfold fd
  rw [fwdDiff_iter_eq_sum_shift, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
  have e : (-1 / (N : ℝ)) ^ (k - j) = (-1 : ℝ) ^ (k - j) * (N : ℝ) ^ j / (N : ℝ) ^ k := by
    rw [div_pow, div_eq_div_iff (pow_ne_zero _ hN0) (pow_ne_zero _ hN0), mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hjk]
  rw [e]
  simp only [zsmul_eq_mul, zero_add, smul_eq_mul, mul_one]
  unfold tseq
  push_cast
  ring

end CardinCollinsNagatsu2026.Thm

namespace CardinCollinsNagatsu2026.Thm

open CardinCollinsNagatsu2026 CardinCollinsNagatsu2026.Base CardinCollinsNagatsu2026.Lin Finset
open scoped Nat

noncomputable def Dk (N k : ℕ) : ℝ := fd (tseq N) k 0

lemma Dk_zero (N : ℕ) : Dk N 0 = 1 := by simp [Dk, fd_zero, tseq]

lemma Dk_one {N : ℕ} (hN : 1 ≤ N) : Dk N 1 = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  unfold Dk
  rw [fd_succ, fd_zero, fd_zero]
  simp [tseq, hN0]

lemma Dk_rec {N m : ℕ} (hm : m + 2 ≤ N) :
    ((N : ℝ) - (m + 1)) * Dk N (m + 2) = ((m : ℝ) + 1) * (2 * Dk N (m + 1) + Dk N m) := by
  have := fd_rec (N := N) (m := m) hm
  unfold Dk
  linarith

noncomputable def Ev (N r : ℕ) : ℝ := Dk N (2 * r) * (N : ℝ) ^ r / ((2 * r - 1)‼ : ℝ)

noncomputable def Od (N r : ℕ) : ℝ := Dk N (2 * r + 1) * (N : ℝ) ^ (r + 1) / ((2 * r + 1)‼ : ℝ)

lemma df_step (r : ℕ) : ((2 * r + 1)‼ : ℝ) = (2 * (r : ℝ) + 1) * ((2 * r - 1)‼ : ℝ) := by
  rcases r with _ | r
  · simp
  · rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 from by ring, Nat.doubleFactorial_add_two,
      show 2 * (r + 1) - 1 = 2 * r + 1 from by omega]
    push_cast
    ring

lemma df_step2 (r : ℕ) : ((2 * (r + 1) + 1)‼ : ℝ) = (2 * (r : ℝ) + 3) * ((2 * r + 1)‼ : ℝ) := by
  rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 from by ring, Nat.doubleFactorial_add_two]
  push_cast
  ring

lemma df_ne (n : ℕ) : ((n‼ : ℕ) : ℝ) ≠ 0 := by
  have := Nat.doubleFactorial_pos n
  positivity

lemma Ev_rec {N r : ℕ} (h : 2 * r + 2 ≤ N) :
    ((N : ℝ) - (2 * r + 1)) * Ev N (r + 1) = N * Ev N r + 2 * (2 * r + 1) * Od N r := by
  have R := Dk_rec (N := N) (m := 2 * r) h
  have hN0 : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  have hlt : (2 * (r : ℝ) + 2) ≤ N := by exact_mod_cast h
  have hD : (N : ℝ) - (2 * r + 1) ≠ 0 := by linarith
  have h2r : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
  have hdf := df_ne (2 * r - 1)
  push_cast at R
  have hx : Dk N (2 * r + 2) =
      (2 * (r : ℝ) + 1) * (2 * Dk N (2 * r + 1) + Dk N (2 * r)) / ((N : ℝ) - (2 * r + 1)) := by
    rw [eq_div_iff hD]; linear_combination R
  unfold Ev Od
  rw [show 2 * (r + 1) = 2 * r + 2 from by ring, show 2 * r + 2 - 1 = 2 * r + 1 from rfl,
    df_step r, hx]
  field_simp
  ring

lemma Od_rec {N r : ℕ} (h : 2 * r + 3 ≤ N) :
    (2 * (r : ℝ) + 3) * ((N : ℝ) - (2 * r + 2)) * Od N (r + 1) =
      (2 * r + 2) * N * (2 * Ev N (r + 1) + Od N r) := by
  have R := Dk_rec (N := N) (m := 2 * r + 1) h
  have hN0 : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  have hlt : (2 * (r : ℝ) + 3) ≤ N := by exact_mod_cast h
  have hD : (N : ℝ) - (2 * r + 2) ≠ 0 := by linarith
  have h2r : (2 * (r : ℝ) + 3) ≠ 0 := by positivity
  have h2r' : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
  have hdf := df_ne (2 * r + 1)
  push_cast at R
  have hx : Dk N (2 * r + 3) =
      (2 * (r : ℝ) + 2) * (2 * Dk N (2 * r + 2) + Dk N (2 * r + 1)) / ((N : ℝ) - (2 * r + 2)) := by
    rw [eq_div_iff hD]; linear_combination R
  unfold Ev Od
  rw [show 2 * (r + 1) + 1 = 2 * r + 3 from by ring, show 2 * (r + 1) = 2 * r + 2 from by ring,
    show 2 * r + 2 - 1 = 2 * r + 1 from rfl, hx,
    show ((2 * r + 3)‼ : ℝ) = (2 * (r : ℝ) + 3) * ((2 * r + 1)‼ : ℝ) from df_step2 r]
  have hD' : (N : ℝ) - 2 * ((r : ℝ) + 1) ≠ 0 := by
    intro h0; apply hD; linarith
  field_simp
  ring

noncomputable def pe (r : ℝ) : ℝ := 16 / 9 * r ^ 3 - r ^ 2 / 3 - 4 / 9 * r

end CardinCollinsNagatsu2026.Thm

namespace CardinCollinsNagatsu2026.Thm

open CardinCollinsNagatsu2026 CardinCollinsNagatsu2026.Base CardinCollinsNagatsu2026.Lin Finset
open Asymptotics Filter
open scoped Nat

/-- The first-order coefficient for odd indices, in terms of `r = (k-1)/2`. -/
noncomputable def po (r : ℝ) : ℝ :=
  2 / 27 * (2 * r + 1) ^ 3 + 5 / 36 * (2 * r + 1) ^ 2 - 11 / 270 * (2 * r + 1) - 23 / 180

lemma ratio_even {N r : ℕ} (hr : 1 ≤ r) (hkN : 2 * r ≤ N) :
    diagMoment N (2 * r) / aTilde N (2 * r) = Ev N r := by
  have hN : 1 ≤ N := by omega
  have hNne : (N : ℝ) ≠ 0 := by positivity
  rw [diag_eq_fd hkN hN]
  unfold aTilde Ev Dk
  rw [if_pos (even_two_mul r), Nat.mul_div_cancel_left r two_pos,
    show 3 * r = 2 * r + r from by ring, pow_add]
  have hdf := df_ne (2 * r - 1)
  field_simp

lemma ratio_odd {N r : ℕ} (hr : 1 ≤ r) (hkN : 2 * r + 1 ≤ N) :
    diagMoment N (2 * r + 1) / aTilde N (2 * r + 1) = Od N r / (4 * (r : ℝ) / 3) := by
  have hN : 1 ≤ N := by omega
  have hNne : (N : ℝ) ≠ 0 := by positivity
  rw [diag_eq_fd hkN hN]
  unfold aTilde Od Dk
  rw [if_neg (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one r)),
    show (2 * r + 1) / 2 = r from by omega,
    show 3 * r + 2 = (2 * r + 1) + (r + 1) from by ring, pow_add (N : ℝ) (2 * r + 1) (r + 1)]
  have hdf := df_ne (2 * r + 1)
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### Big-O bookkeeping along `N → ∞` -/

lemma bigO_mul_N {ε : ℕ → ℝ} (h : ε =O[atTop] (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹)) :
    (fun N : ℕ => (N : ℝ) * ε N) =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹) := by
  refine ((isBigO_refl (fun N : ℕ => (N : ℝ)) atTop).mul h).congr_right fun N => ?_
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · simp [h0]
  · have : (N : ℝ) ≠ 0 := by positivity
    field_simp

lemma bigO_sq_le : (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), one_mul]
  apply inv_anti₀ (by positivity)
  nlinarith

lemma bigO_inv_sub (a : ℝ) :
    (fun N : ℕ => ((N : ℝ) - a)⁻¹) =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹) := by
  refine IsBigO.of_bound 2 ?_
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * |a| + 1)
  filter_upwards [eventually_ge_atTop M] with N hN
  have h1 : 2 * |a| + 1 ≤ (N : ℝ) := hM.trans (by exact_mod_cast hN)
  have ha := le_abs_self a
  have ha0 := abs_nonneg a
  have hpos : 0 < (N : ℝ) - a := by linarith
  have hN0 : 0 < (N : ℝ) := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    abs_of_pos (inv_pos.mpr hN0), ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hpos hN0]
  linarith

lemma bigO_div_sub {g : ℕ → ℝ} (hg : g =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹)) (a : ℝ) :
    (fun N : ℕ => g N * ((N : ℝ) - a)⁻¹) =O[atTop] (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) := by
  refine (hg.mul (bigO_inv_sub a)).congr_right fun N => ?_
  rw [sq, mul_inv]

/-! ### First-order expansion of the normalised sequences -/

lemma first_order (r : ℕ) :
    (fun N : ℕ => Ev N r - (1 + pe r / N)) =O[atTop] (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) ∧
    (fun N : ℕ => Od N r - 4 * (r : ℝ) / 3 * (1 + po r / N)) =O[atTop]
      (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) := by
  induction r with
  | zero =>
    constructor
    · refine (isBigO_zero _ _).congr_left fun N => ?_
      simp [Ev, pe, Dk_zero]
    · refine (isBigO_zero (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) atTop).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop 1] with N hN
      simp [Od, Dk_one hN]
  | succ r ih =>
    obtain ⟨hE, hO⟩ := ih
    -- even step
    have hg : (fun N : ℕ => (N : ℝ) * (Ev N r - (1 + pe r / N)) +
          2 * (2 * (r : ℝ) + 1) * (Od N r - 4 * (r : ℝ) / 3 * (1 + po r / N)) +
          (8 * (r : ℝ) / 3 * (2 * r + 1) * po r + (2 * r + 1) * pe ((r : ℝ) + 1)) * (N : ℝ)⁻¹)
        =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹) :=
      ((bigO_mul_N hE).add ((hO.trans bigO_sq_le).const_mul_left _)).add
        ((isBigO_refl _ _).const_mul_left _)
    have hE' : (fun N : ℕ => Ev N (r + 1) - (1 + pe ((r : ℝ) + 1) / N)) =O[atTop]
        (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) := by
      refine (bigO_div_sub hg (2 * (r : ℝ) + 1)).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop (2 * r + 2)] with N hN
      have e := Ev_rec (N := N) (r := r) hN
      have hlt : (2 * (r : ℝ) + 2) ≤ N := by exact_mod_cast hN
      have hpos : (N : ℝ) - (2 * r + 1) ≠ 0 := by linarith
      have hN0 : (N : ℝ) ≠ 0 := by linarith
      have hNN : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN0
      rw [← div_eq_mul_inv, div_eq_iff hpos]
      unfold pe
      linear_combination (-1 : ℝ) * e +
        ((16 / 9 * ((r : ℝ) + 1) ^ 3 - ((r : ℝ) + 1) ^ 2 / 3 - 4 / 9 * ((r : ℝ) + 1)) -
          (16 / 9 * (r : ℝ) ^ 3 - (r : ℝ) ^ 2 / 3 - 4 / 9 * (r : ℝ))) * hNN
    -- odd step
    have hg2 : (fun N : ℕ => (2 * (r : ℝ) + 3)⁻¹ * ((2 * (r : ℝ) + 2) *
          (2 * ((N : ℝ) * (Ev N (r + 1) - (1 + pe ((r : ℝ) + 1) / N))) +
            (N : ℝ) * (Od N r - 4 * (r : ℝ) / 3 * (1 + po r / N))) +
          ((2 * (r : ℝ) + 3) * (4 * ((r : ℝ) + 1) / 3) * (2 * r + 2) * po ((r : ℝ) + 1)) *
            (N : ℝ)⁻¹))
        =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹) :=
      (((((bigO_mul_N hE').const_mul_left 2).add (bigO_mul_N hO)).const_mul_left _).add
        ((isBigO_refl _ _).const_mul_left _)).const_mul_left _
    have hO' : (fun N : ℕ => Od N (r + 1) -
          4 * ((r : ℝ) + 1) / 3 * (1 + po ((r : ℝ) + 1) / N)) =O[atTop]
        (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) := by
      refine (bigO_div_sub hg2 (2 * (r : ℝ) + 2)).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop (2 * r + 3)] with N hN
      have e := Od_rec (N := N) (r := r) hN
      have hlt : (2 * (r : ℝ) + 3) ≤ N := by exact_mod_cast hN
      have hpos : (N : ℝ) - (2 * r + 2) ≠ 0 := by linarith
      have hN0 : (N : ℝ) ≠ 0 := by linarith
      have h2r : (2 * (r : ℝ) + 3) ≠ 0 := by positivity
      have hNN : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN0
      have key : (2 * (r : ℝ) + 2) *
            (2 * ((N : ℝ) * (Ev N (r + 1) - (1 + pe ((r : ℝ) + 1) / N))) +
              (N : ℝ) * (Od N r - 4 * (r : ℝ) / 3 * (1 + po r / N))) +
            ((2 * (r : ℝ) + 3) * (4 * ((r : ℝ) + 1) / 3) * (2 * r + 2) * po ((r : ℝ) + 1)) *
              (N : ℝ)⁻¹ =
          (Od N (r + 1) - 4 * ((r : ℝ) + 1) / 3 * (1 + po ((r : ℝ) + 1) / N)) *
            ((2 * (r : ℝ) + 3) * ((N : ℝ) - (2 * r + 2))) := by
        unfold pe po
        linear_combination (-1 : ℝ) * e +
          ((2 * (r : ℝ) + 3) * (2 * r + 2) * (4 * ((r : ℝ) + 1) / 3)) * hNN
      have hpos' : (N : ℝ) - 2 * ((r : ℝ) + 1) ≠ 0 := by
        intro h0; apply hpos; linarith
      rw [key]
      field_simp
    refine ⟨?_, ?_⟩
    · have : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      rw [this]; exact hE'
    · have : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      rw [this]; exact hO'

theorem singleton_first_correction' (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      |diagMoment N k / aTilde N k - 1 -
          (if Even k then 2 / 9 * (k : ℝ) ^ 3 - 1 / 12 * (k : ℝ) ^ 2 - 2 / 9 * k
            else 2 / 27 * (k : ℝ) ^ 3 + 5 / 36 * (k : ℝ) ^ 2 - 11 / 270 * k - 23 / 180) / N|
        ≤ C / (N : ℝ) ^ 2 := by
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
  · have hr : 1 ≤ r := by omega
    obtain ⟨c, hc⟩ := (first_order r).1.bound
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hc
    refine ⟨c, max N₁ (2 * r), fun N hN => ?_⟩
    have h1 := hN₁ N (le_trans (le_max_left _ _) hN)
    have h2 : 2 * r ≤ N := le_trans (le_max_right _ _) hN
    rw [ratio_even hr h2, if_pos (even_two_mul r)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (N : ℝ)))] at h1
    have e : Ev N r - 1 - (2 / 9 * ((2 * r : ℕ) : ℝ) ^ 3 - 1 / 12 * ((2 * r : ℕ) : ℝ) ^ 2 -
        2 / 9 * ((2 * r : ℕ) : ℝ)) / N = Ev N r - (1 + pe r / N) := by
      unfold pe; push_cast; ring
    rw [e, show c / (N : ℝ) ^ 2 = c * ((N : ℝ) ^ 2)⁻¹ from div_eq_mul_inv _ _]
    exact h1
  · have hr : 1 ≤ r := by omega
    have hr' : (0 : ℝ) < 4 * (r : ℝ) / 3 := by
      have : (0 : ℝ) < r := by exact_mod_cast hr
      positivity
    obtain ⟨c, hc⟩ := (first_order r).2.bound
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hc
    refine ⟨c / (4 * (r : ℝ) / 3), max N₁ (2 * r + 1), fun N hN => ?_⟩
    have h1 := hN₁ N (le_trans (le_max_left _ _) hN)
    have h2 : 2 * r + 1 ≤ N := le_trans (le_max_right _ _) hN
    rw [ratio_odd hr h2, if_neg (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one r))]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (N : ℝ)))] at h1
    have e : Od N r / (4 * (r : ℝ) / 3) - 1 -
        (2 / 27 * ((2 * r + 1 : ℕ) : ℝ) ^ 3 + 5 / 36 * ((2 * r + 1 : ℕ) : ℝ) ^ 2 -
          11 / 270 * ((2 * r + 1 : ℕ) : ℝ) - 23 / 180) / N =
        (Od N r - 4 * (r : ℝ) / 3 * (1 + po r / N)) / (4 * (r : ℝ) / 3) := by
      have hN0 : (N : ℝ) ≠ 0 := by
        have : 0 < N := by omega
        positivity
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      unfold po
      push_cast
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hr']
    calc |Od N r - 4 * (r : ℝ) / 3 * (1 + po r / N)| / (4 * (r : ℝ) / 3)
        ≤ c * ((N : ℝ) ^ 2)⁻¹ / (4 * (r : ℝ) / 3) := div_le_div_of_nonneg_right h1 hr'.le
      _ = c / (4 * (r : ℝ) / 3) / (N : ℝ) ^ 2 := by ring

end CardinCollinsNagatsu2026.Thm

open CardinCollinsNagatsu2026
open Finset

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      |diagMoment N k / aTilde N k - 1 -
          (if Even k then 2 / 9 * (k : ℝ) ^ 3 - 1 / 12 * (k : ℝ) ^ 2 - 2 / 9 * k
            else 2 / 27 * (k : ℝ) ^ 3 + 5 / 36 * (k : ℝ) ^ 2 - 11 / 270 * k - 23 / 180) / N|
        ≤ C / (N : ℝ) ^ 2 :=
  Thm.singleton_first_correction' k hk
