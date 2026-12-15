-- Prove2me | solution 1 for AugmentedRank.eq_varIdeal_of_mem_minimalPrimes
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:25:40.329886+00:00
-- url     : https://prove2.me/submissions/a4c46704-9558-4f04-b95f-5f0371ca409f

import Mathlib
import Definitions.hex_1a.hex_4a.Def_AR_Ideal
import Theorems.hex_56.hex_b5.Thm_AugmentedRank_PowMem_symbMem
import Theorems.hex_7a.hex_ba.Thm_AugmentedRank_mem_sqfreeIdeal_pow_iff

section
open Finset

namespace AugmentedRank

variable {n : ℕ}

variable (E : Finset (Finset (Fin n)))

variable {E}

lemma PowMem.mono {t : ℕ} {a b : Fin n → ℕ} (h : PowMem E t a) (hab : a ≤ b) : PowMem E t b := by
  obtain ⟨P, hP, hc, hs⟩ := h
  exact ⟨P, hP, hc, hs.trans hab⟩

lemma PowMem.nsmul {t : ℕ} {a : Fin n → ℕ} (h : PowMem E t a) (m : ℕ) :
    PowMem E (m * t) (m • a) := by
  induction m with
  | zero => simpa using powMem_zero (E := E) 0
  | succ m ih => simpa [Nat.succ_mul, add_smul] using ih.add h

lemma PowMem.of_succ {t : ℕ} {a : Fin n → ℕ} (h : PowMem E (t + 1) a) : PowMem E t a := by
  obtain ⟨P, hP, hc, hs⟩ := h
  obtain ⟨e, P', rfl⟩ : ∃ e P', P = e ::ₘ P' := by
    obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card P)
    exact ⟨e, _, (Multiset.cons_erase he).symm⟩
  refine ⟨P', fun x hx => hP x (Multiset.mem_cons_of_mem hx), by simpa using hc, ?_⟩
  simp only [Multiset.map_cons, Multiset.sum_cons] at hs
  exact le_trans le_add_self hs

lemma PowMem.of_le {s t : ℕ} {a : Fin n → ℕ} (h : PowMem E t a) (hst : s ≤ t) : PowMem E s a := by
  induction t with
  | zero => simpa [Nat.le_zero.1 hst] using h
  | succ t ih =>
    rcases Nat.lt_or_eq_of_le hst with h' | rfl
    · exact ih h.of_succ (by omega)
    · exact h

lemma powMem_one {e : Finset (Fin n)} (he : e ∈ E) : PowMem E 1 (ind e) :=
  ⟨{e}, by simpa using he, by simp, by simp⟩

end AugmentedRank
end

section
open Finset MvPolynomial Pointwise

namespace AugmentedRank

variable {n : ℕ} {K : Type*} [Field K]

@[simp] lemma coe_indF (e : Finset (Fin n)) : ⇑(indF e) = ind e := by simp [indF]

lemma powMem_singletons_iff {C : Finset (Fin n)} {t : ℕ} {a : Fin n → ℕ} :
    PowMem (C.image ({·})) t a ↔ t ≤ ∑ i ∈ C, a i := by
  classical
  constructor
  · intro h
    refine h.symbMem C fun e he => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    exact ⟨i, mem_singleton_self _, hi⟩
  · intro h
    have hP : PowMem (C.image ({·})) (∑ i ∈ C, a i) (∑ i ∈ C, a i • ind {i}) :=
      PowMem.sum C _ _ fun i hi => by
        simpa using (powMem_one (E := C.image ({·})) (Finset.mem_image_of_mem _ hi)).nsmul (a i)
    refine (hP.of_le h).mono fun j => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ind, mem_singleton, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs <;> simp

lemma mem_varIdeal_pow_iff {C : Finset (Fin n)} {t : ℕ} {f : MvPolynomial (Fin n) K} :
    f ∈ varIdeal K C ^ t ↔ ∀ s ∈ f.support, t ≤ ∑ i ∈ C, s i := by
  rw [varIdeal, mem_sqfreeIdeal_pow_iff]
  exact forall₂_congr fun s _ => powMem_singletons_iff

lemma mem_varIdeal_iff {C : Finset (Fin n)} {f : MvPolynomial (Fin n) K} :
    f ∈ varIdeal K C ↔ ∀ s ∈ f.support, ∃ i ∈ C, s i ≠ 0 := by
  have := mem_varIdeal_pow_iff (K := K) (C := C) (t := 1) (f := f)
  rw [pow_one] at this
  rw [this]
  refine forall₂_congr fun s _ => ?_
  rw [Nat.one_le_iff_ne_zero, Ne, Finset.sum_eq_zero_iff]
  simp

lemma X_mem_varIdeal_iff {C : Finset (Fin n)} {i : Fin n} :
    (X i : MvPolynomial (Fin n) K) ∈ varIdeal K C ↔ i ∈ C := by
  rw [mem_varIdeal_iff]
  simp [X, Finsupp.single_apply]

lemma killVars_monomial (C : Finset (Fin n)) (s : Fin n →₀ ℕ) (c : K) :
    killVars K C (monomial s c) = if ∀ i ∈ C, s i = 0 then monomial s c else 0 := by
  classical
  rw [killVars, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  split_ifs with h
  · rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ C
    · simp [hi, h i hi]
    · simp [hi]
  · push Not at h
    obtain ⟨i, hi, hs⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, zero_pow hs]), mul_zero]

lemma coeff_killVars (C : Finset (Fin n)) (f : MvPolynomial (Fin n) K) (t : Fin n →₀ ℕ) :
    coeff t (killVars K C f) = if ∀ i ∈ C, t i = 0 then coeff t f else 0 := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  simp only [killVars_monomial, coeff_sum]
  rw [Finset.sum_eq_single t]
  · split_ifs <;> simp
  · intro b _ hb
    split_ifs <;> simp [coeff_monomial, hb]
  · intro ht
    rw [mem_support_iff, not_not] at ht
    split_ifs <;> simp [ht]

lemma varIdeal_eq_ker (C : Finset (Fin n)) :
    varIdeal K C = RingHom.ker (killVars K C) := by
  ext f
  rw [mem_varIdeal_iff, RingHom.mem_ker, MvPolynomial.ext_iff]
  simp only [coeff_killVars, coeff_zero]
  constructor
  · intro h t
    split_ifs with ht
    · by_contra hne
      obtain ⟨i, hi, hti⟩ := h t (mem_support_iff.2 hne)
      exact hti (ht i hi)
    · rfl
  · intro h s hs
    by_contra hne
    push Not at hne
    have := h s
    rw [if_pos hne] at this
    exact mem_support_iff.1 hs this

instance varIdeal_isPrime (C : Finset (Fin n)) : (varIdeal K C).IsPrime := by
  rw [varIdeal_eq_ker]
  exact RingHom.ker_isPrime _

lemma monomial_indF_eq_prod (e : Finset (Fin n)) :
    monomial (indF e) (1 : K) = ∏ i ∈ e, X i := by
  classical
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), C_1, one_mul]
  simp only [coe_indF, ind, pow_ite, pow_one, pow_zero]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

lemma sqfreeIdeal_le_iff {E : Finset (Finset (Fin n))} {p : Ideal (MvPolynomial (Fin n) K)} :
    sqfreeIdeal K E ≤ p ↔ ∀ e ∈ E, ∏ i ∈ e, X i ∈ p := by
  rw [sqfreeIdeal, Ideal.span_le, Set.image_image, Set.image_subset_iff]
  simp only [Set.subset_def, Set.mem_preimage, SetLike.mem_coe,
    monomial_indF_eq_prod]

lemma varIdeal_le_iff {C : Finset (Fin n)} {p : Ideal (MvPolynomial (Fin n) K)} :
    varIdeal K C ≤ p ↔ ∀ i ∈ C, X i ∈ p := by
  rw [varIdeal, sqfreeIdeal_le_iff]
  simp

lemma sqfreeIdeal_le_varIdeal {E : Finset (Finset (Fin n))} {C : Finset (Fin n)}
    (hC : IsCover E C) : sqfreeIdeal K E ≤ varIdeal K C := by
  rw [sqfreeIdeal_le_iff]
  intro e he
  obtain ⟨i, hie, hiC⟩ := hC e he
  exact (varIdeal K C).mem_of_dvd (Finset.dvd_prod_of_mem _ hie) (X_mem_varIdeal_iff.2 hiC)

end AugmentedRank
end

open Finset MvPolynomial Pointwise
open AugmentedRank
variable {n : ℕ} {K : Type*} [Field K]
theorem solution {E : Finset (Finset (Fin n))}
    {p : Ideal (MvPolynomial (Fin n) K)} (hp : p ∈ (sqfreeIdeal K E).minimalPrimes) :
    ∃ C, IsCover E C ∧ p = varIdeal K C := by
  classical
  have hpr : p.IsPrime := hp.1.1
  set C := univ.filter fun i => (X i : MvPolynomial (Fin n) K) ∈ p
  have hC : IsCover E C := by
    intro e he
    have := sqfreeIdeal_le_iff.1 hp.1.2 e he
    obtain ⟨i, hie, hi⟩ := hpr.prod_mem_iff.1 this
    exact ⟨i, hie, by simp [C, hi]⟩
  have hle : varIdeal K C ≤ p := varIdeal_le_iff.2 fun i hi => by simpa [C] using hi
  exact ⟨C, hC, le_antisymm (hp.2 ⟨inferInstance, sqfreeIdeal_le_varIdeal hC⟩ hle) hle⟩
