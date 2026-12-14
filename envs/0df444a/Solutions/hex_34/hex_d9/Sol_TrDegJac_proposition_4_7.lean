-- Prove2me | solution 1 for TrDegJac.proposition_4_7
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:42:14.788386+00:00
-- url     : https://prove2.me/submissions/de828d2a-db7f-4f1d-ae75-666c41d54801

import Mathlib
import Definitions.hex_2f.hex_ef.Def_TrDegJac_trDeg
import Definitions.hex_85.hex_14.Def_TrDegJac_jacobian

set_option autoImplicit false

open TrDegJac

namespace P2M_34d9c1b7

open MvPolynomial


lemma pderiv_aeval {F : Type*} [Field F] {n : ℕ} {ι : Type*} [Fintype ι]
    (g : ι → MvPolynomial (Fin n) F) (A : MvPolynomial ι F) (i : Fin n) :
    pderiv i (aeval g A) = ∑ k, aeval g (pderiv k A) * pderiv i (g k) := by
  classical
  induction A using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_eq, pderiv_C]
    simp only [pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p k0 h =>
    have e1 : ∀ k, aeval g (pderiv k (p * X k0)) =
        aeval g (pderiv k p) * g k0 + if k = k0 then aeval g p else 0 := by
      intro k
      rw [pderiv_mul, map_add, map_mul, map_mul, aeval_X, pderiv_X]
      by_cases hk : k = k0
      · subst hk; simp only [Pi.single_eq_same, map_one, mul_one, if_true]
      · rw [Pi.single_apply, if_neg (Ne.symm hk), if_neg hk, map_zero, mul_zero]
    simp only [e1]
    rw [map_mul, aeval_X, pderiv_mul, h]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring


lemma totalDegree_pderiv_le {F : Type*} [Field F] {σ : Type*} (k : σ) (A : MvPolynomial σ F) :
    (pderiv k A).totalDegree ≤ A.totalDegree - 1 := by
  classical
  apply Finset.sup_le
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have h1 : m + Finsupp.single k 1 ∈ A.support := by
    rw [mem_support_iff]; intro h; apply hm; rw [h, zero_mul]
  have h2 := le_totalDegree h1
  have h3 : ((m + Finsupp.single k 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  show (m.sum fun _ e => e) ≤ A.totalDegree - 1
  rw [h3] at h2
  omega

lemma cast_eq_zero_of_pderiv {F : Type*} [Field F] {σ : Type*} (A : MvPolynomial σ F)
    (h : ∀ k, pderiv k A = 0) (e : σ →₀ ℕ) (he : e ∈ A.support) (k : σ) : ((e k : ℕ) : F) = 0 := by
  classical
  by_cases hk : e k = 0
  · simp [hk]
  have h1 := coeff_pderiv (i := k) A (e - Finsupp.single k 1)
  rw [h k, coeff_zero] at h1
  have h2 : e - Finsupp.single k 1 + Finsupp.single k 1 = e := by
    ext j
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    split_ifs with hj
    · subst hj; omega
    · omega
  rw [h2] at h1
  have h3 : ((((e - Finsupp.single k 1 : σ →₀ ℕ) k : ℕ)) : F) + 1 = (e k : F) := by
    rw [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
    rw [Nat.cast_sub (by omega)]; ring
  rw [h3] at h1
  rw [mem_support_iff] at he
  exact (mul_eq_zero.mp h1.symm).resolve_left he

lemma coeff_smul_pow_char {F : Type*} [Field F] {σ : Type*} (p : ℕ) [ExpChar F p] (hp : p ≠ 0)
    (q : MvPolynomial σ F) (d : σ →₀ ℕ) : coeff (p • d) (q ^ p) = (coeff d q) ^ p := by
  rw [← map_frobenius_expand p, coeff_map, coeff_expand_smul p hp, frobenius_def]

lemma exists_expand {F : Type*} [Field F] {σ : Type*} (p : ℕ) (hp : p ≠ 0) (A : MvPolynomial σ F)
    (h : ∀ e ∈ A.support, ∀ k, p ∣ e k) : ∃ A₀ : MvPolynomial σ F, expand p A₀ = A := by
  classical
  refine ⟨∑ e ∈ A.support, monomial (Finsupp.mapRange (fun x => x / p) (Nat.zero_div p) e)
    (coeff e A), ?_⟩
  rw [map_sum]
  conv_rhs => rw [A.as_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [expand_monomial]
  have : p • (Finsupp.mapRange (fun x => x / p) (Nat.zero_div p) e) = e := by
    ext k
    rw [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
    exact Nat.mul_div_cancel' (h e he k)
  rw [this]
lemma descent {F : Type*} [Field F] {n : ℕ} {ι : Type*} [Fintype ι]
    (g : ι → MvPolynomial (Fin n) F) (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (A₀ : MvPolynomial ι F) (hA₀ : A₀ ≠ 0) (h : aeval (g ^ p) A₀ = 0) :
    ∃ C : MvPolynomial ι F, C ≠ 0 ∧ C.totalDegree ≤ A₀.totalDegree ∧ aeval g C = 0 := by
  classical
  have : ExpChar F p := ExpChar.prime hp.out
  set Fp : Subfield F := (frobenius F p).fieldRange with hFp
  obtain ⟨e0, he0⟩ : ∃ e0, e0 ∈ A₀.support := by
    rw [← Finset.nonempty_def, Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
    exact hA₀
  have ha0 : coeff e0 A₀ ≠ 0 := mem_support_iff.mp he0
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero Fp ha0
  have hmem : ∀ a : F, ∃ b : F, b ^ p = (φ a : F) := by
    intro a
    obtain ⟨b, hb⟩ := (RingHom.mem_fieldRange).mp (φ a).2
    exact ⟨b, by rw [← hb, frobenius_def]⟩
  choose β hβ using hmem
  have hψ : ∀ (c a : F), ((φ (c ^ p * a) : Fp) : F) = c ^ p * (φ a : F) := by
    intro c a
    have hc : c ^ p ∈ Fp := ⟨c, by rw [frobenius_def]⟩
    have : c ^ p * a = (⟨c ^ p, hc⟩ : Fp) • a := rfl
    rw [this, map_smul]
    rfl
  let C : MvPolynomial ι F := ∑ e ∈ A₀.support, monomial e (β (coeff e A₀))
  refine ⟨C, ?_, ?_, ?_⟩
  · intro hC
    have h1 : coeff e0 C = β (coeff e0 A₀) := by
      simp only [C, coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single e0]
      · simp
      · intro b _ hb; rw [if_neg hb]
      · intro h; exact absurd he0 h
    rw [hC, coeff_zero] at h1
    apply hφ
    have := hβ (coeff e0 A₀)
    rw [← h1, zero_pow hp.out.ne_zero] at this
    exact Subtype.ext this.symm
  · apply totalDegree_le_of_support_subset
    intro e he
    have := Finset.mem_of_subset support_sum he
    rw [Finset.mem_biUnion] at this
    obtain ⟨e', he', hee'⟩ := this
    have := support_monomial_subset hee'
    rw [Finset.mem_singleton] at this
    rw [this]; exact he'
  · ext d
    rw [coeff_zero]
    set G : (ι →₀ ℕ) → MvPolynomial (Fin n) F := fun e => e.prod (fun k j => g k ^ j) with hG
    have hC : aeval g C = ∑ e ∈ A₀.support, MvPolynomial.C (β (coeff e A₀)) * G e := by
      simp only [C, map_sum, aeval_monomial, algebraMap_eq, G]
    have hA : aeval (g ^ p) A₀ = ∑ e ∈ A₀.support, MvPolynomial.C (coeff e A₀) * G e ^ p := by
      conv_lhs => rw [A₀.as_sum]
      simp only [map_sum, aeval_monomial, algebraMap_eq]
      refine Finset.sum_congr rfl fun e _ => ?_
      congr 1
      simp only [G, Finsupp.prod, Pi.pow_apply, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← pow_mul, ← pow_mul, mul_comm]
    have h1 : ∑ e ∈ A₀.support, coeff e A₀ * (coeff d (G e)) ^ p = 0 := by
      have := congrArg (coeff (p • d)) h
      rw [hA, coeff_zero, coeff_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [coeff_C_mul, coeff_smul_pow_char p hp.out.ne_zero]
    have h2 : (coeff d (aeval g C)) ^ p =
        ((φ (∑ e ∈ A₀.support, coeff e A₀ * (coeff d (G e)) ^ p) : Fp) : F) := by
      rw [map_sum φ, AddSubmonoidClass.coe_finsetSum]
      rw [hC, coeff_sum, sum_pow_char p]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [coeff_C_mul, mul_comm (coeff e A₀), hψ, ← hβ, mul_pow, mul_comm]
    rw [h1, map_zero, ZeroMemClass.coe_zero] at h2
    exact (pow_eq_zero_iff hp.out.ne_zero).mp h2

/-- Jacobian criterion (one direction, any characteristic): linearly independent Jacobian
columns force algebraic independence. -/
lemma key {F : Type*} [Field F] {n : ℕ} {ι : Type*} [Fintype ι]
    (g : ι → MvPolynomial (Fin n) F)
    (h : LinearIndependent (RatFn F n) (fun j : ι => fun i : Fin n => toRatFn (pderiv i (g j)))) :
    AlgebraicIndependent F g := by
  classical
  rw [algebraicIndependent_iff]
  suffices H : ∀ d, ∀ A : MvPolynomial ι F, A.totalDegree ≤ d → aeval g A = 0 → A = 0 from
    fun A hA => H _ A le_rfl hA
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro A hAd hA
  by_cases hA0 : A.totalDegree = 0
  · rw [totalDegree_eq_zero_iff_eq_C] at hA0
    rw [hA0, aeval_C] at hA
    have h0 : coeff 0 A = 0 :=
      (algebraMap F (MvPolynomial (Fin n) F)).injective (by rw [hA, map_zero])
    rw [hA0, h0, C_0]
  have hc : ∀ k, aeval g (pderiv k A) = 0 := by
    have := Fintype.linearIndependent_iff.mp h (fun k => toRatFn (aeval g (pderiv k A))) ?_
    · intro k
      exact IsFractionRing.injective (MvPolynomial (Fin n) F) (RatFn F n)
        (by rw [map_zero]; exact this k)
    · funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simp only [← map_mul, ← map_sum, ← pderiv_aeval, hA, map_zero]
  have hder : ∀ k, pderiv k A = 0 := fun k =>
    ih (d - 1) (by omega) _ (le_trans (totalDegree_pderiv_le k A) (by omega)) (hc k)
  by_contra hAne
  obtain ⟨p, hchar⟩ := CharP.exists F
  rcases CharP.char_is_prime_or_zero F p with hp | hp
  · have : Fact p.Prime := ⟨hp⟩
    have hdiv : ∀ e ∈ A.support, ∀ k, p ∣ e k := fun e he k =>
      (CharP.cast_eq_zero_iff F p _).mp (cast_eq_zero_of_pderiv A hder e he k)
    obtain ⟨A₀, hA₀⟩ := exists_expand p hp.ne_zero A hdiv
    have hA₀ne : A₀ ≠ 0 := by rintro rfl; apply hAne; rw [← hA₀, map_zero]
    have hev : aeval (g ^ p) A₀ = 0 := by rw [← aeval_expand, hA₀, hA]
    obtain ⟨C, hCne, hCdeg, hCev⟩ := descent g p A₀ hA₀ne hev
    have hdeg : A.totalDegree = A₀.totalDegree * p := by rw [← hA₀, totalDegree_expand]
    have hlt : A₀.totalDegree < A.totalDegree := by
      rw [hdeg]
      have h0 : 0 < A₀.totalDegree := by
        rcases Nat.eq_zero_or_pos A₀.totalDegree with h0 | h0
        · rw [h0, zero_mul] at hdeg; omega
        · exact h0
      have := hp.two_le
      nlinarith
    exact hCne (ih A₀.totalDegree (by omega) C hCdeg hCev)
  · subst hp
    have : CharZero F := CharP.charP_to_charZero F
    apply hA0
    have hz : ∀ e ∈ A.support, e = 0 := fun e he => by
      ext k
      have := cast_eq_zero_of_pderiv A hder e he k
      exact_mod_cast this
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro e he
    rw [hz e he]
    simp

end P2M_34d9c1b7

theorem solution {F : Type*} [Field F] {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) F) :
    (jacobian f).rank ≤ trDeg f := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols]
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent'.{0} (RatFn F n) (jacobian f).col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  rw [← hspan, finrank_span_eq_card hli]
  have halg : AlgebraicIndependent F (f ∘ a) := by
    apply P2M_34d9c1b7.key
    have heq : (fun j : κ => fun i : Fin n => toRatFn (MvPolynomial.pderiv i ((f ∘ a) j))) =
        (jacobian f).col ∘ a := by
      funext j i; rfl
    rw [heq]; exact hli
  let S : Finset (Fin m) := Finset.univ.image a
  have hS : S.card = Fintype.card κ := Finset.card_image_of_injective _ ha
  have hSalg : AlgebraicIndependent F (fun i : S => f i) := by
    have hsurj : ∀ i : S, ∃ k, a k = i := fun i => by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp i.2; exact ⟨k, hk⟩
    choose inv hinv using hsurj
    have hinj : Function.Injective inv := fun x y hxy =>
      Subtype.ext (by rw [← hinv x, ← hinv y, hxy])
    have := halg.comp inv hinj
    convert this using 1
    funext i
    simp [hinv]
  unfold trDeg
  apply le_csSup
  · refine ⟨m, ?_⟩
    rintro k ⟨T, rfl, _⟩
    simpa using T.card_le_univ
  · exact ⟨S, hS, hSalg⟩
