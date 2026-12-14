-- Prove2me | solution 2 for ApproxPolySatCH.Main.univariate_substitution
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:44:55.801324+00:00
-- url     : https://prove2.me/submissions/049f9a15-632e-4b2f-b26d-7ea59ed9a132

import Definitions.hex_ae.hex_0a.Def_ApproxPolySatCH_Main_ResultantLanguages

set_option autoImplicit false

open ApproxPolySatCH.Main

namespace P2M_0f86178b

theorem v_one {k : Type} [Field k] (v : EpsilonValuation k) : v.val 1 = 0 := by
  have h := v.constant 1 one_ne_zero
  rwa [map_one] at h

theorem v_neg {k : Type} [Field k] (v : EpsilonValuation k) (x : ValuedClosure k) :
    v.val (-x) = v.val x := by
  have h1 : (-x) = constantsMap k (-1) * x := by rw [map_neg, map_one]; ring
  rw [h1, v.multiply, v.constant (-1) (by simp), zero_add]

theorem v_add_eq_of_lt {k : Type} [Field k] (v : EpsilonValuation k) {x y : ValuedClosure k}
    (h : v.val x < v.val y) : v.val (x + y) = v.val x := by
  apply le_antisymm
  · have h2 := v.add (x + y) (-y)
    rw [add_neg_cancel_right, v_neg] at h2
    rcases min_le_iff.mp h2 with h3 | h3
    · exact h3
    · exact absurd (lt_of_le_of_lt h3 h) (lt_irrefl _)
  · have h2 := v.add x y
    rwa [min_eq_left h.le] at h2

theorem v_sum_ge {k : Type} [Field k] (v : EpsilonValuation k) {ι : Type*} (S : Finset ι)
    (f : ι → ValuedClosure k) (a : WithTop ℚ) (h : ∀ s ∈ S, a ≤ v.val (f s)) :
    a ≤ v.val (∑ s ∈ S, f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, v.zero]; exact le_top
  | insert b S hb ih =>
    rw [Finset.sum_insert hb]
    exact le_trans (le_min (h b (Finset.mem_insert_self b S))
      (ih (fun s hs => h s (Finset.mem_insert_of_mem hs)))) (v.add _ _)

theorem v_eps_pow {k : Type} [Field k] (v : EpsilonValuation k) (n : ℕ) :
    v.val (epsilon k ^ n) = ((n : ℕ) : WithTop ℚ) := by
  induction n with
  | zero => rw [pow_zero, v_one]; simp
  | succ n ih => rw [pow_succ, v.multiply, ih, v.parameter, Nat.cast_succ]

theorem v_term {k : Type} [Field k] (v : EpsilonValuation k) (c : Constants k) (hc : c ≠ 0)
    (n : ℕ) : v.val (constantsMap k c * epsilon k ^ n) = ((n : ℕ) : WithTop ℚ) := by
  rw [v.multiply, v.constant c hc, v_eps_pow, zero_add]

theorem v_sum_term {k : Type} [Field k] (v : EpsilonValuation k) {ι : Type*} (S : Finset ι)
    (w : ι → ℕ) (c : ι → Constants k) (hw : Set.InjOn w S) (hc : ∀ s ∈ S, c s ≠ 0)
    (hS : S.Nonempty) :
    ∃ s0 ∈ S, (∀ s ∈ S, w s0 ≤ w s) ∧
      v.val (∑ s ∈ S, constantsMap k (c s) * epsilon k ^ (w s)) = ((w s0 : ℕ) : WithTop ℚ) := by
  classical
  obtain ⟨s0, hs0, hmin⟩ := S.exists_min_image w hS
  refine ⟨s0, hs0, hmin, ?_⟩
  rw [← Finset.add_sum_erase S _ hs0]
  have hfirst := v_term v (c s0) (hc s0 hs0) (w s0)
  rw [v_add_eq_of_lt v]
  · exact hfirst
  · rw [hfirst]
    have hrest : ((w s0 + 1 : ℕ) : WithTop ℚ) ≤
        v.val (∑ s ∈ S.erase s0, constantsMap k (c s) * epsilon k ^ (w s)) := by
      apply v_sum_ge
      intro s hs
      rw [Finset.mem_erase] at hs
      rw [v_term v (c s) (hc s hs.2) (w s)]
      have hne : w s ≠ w s0 := fun h => hs.1 (hw hs.2 hs0 h)
      have := hmin s hs.2
      exact_mod_cast (by omega : w s0 + 1 ≤ w s)
    refine lt_of_lt_of_le ?_ hrest
    exact_mod_cast (Nat.lt_succ_self (w s0))

theorem coeff_asZ {k : Type} [Field k] (q : Poly (Constants k) 4) (i : ℕ) :
    (asZPolynomial q).coeff i = ∑ e ∈ q.support.filter (fun e => e 0 = 0 ∧ e 1 = 0 ∧ e 3 = i),
      constantsMap k (q.coeff e) * epsilon k ^ (e 2) := by
  unfold asZPolynomial
  rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Fin.prod_univ_four, RingHom.coe_comp, Function.comp_apply]
  have hv0 : (![0, 0, Polynomial.C (epsilon k), Polynomial.X] :
      Fin 4 → Polynomial (ValuedClosure k)) 0 = 0 := rfl
  have hv1 : (![0, 0, Polynomial.C (epsilon k), Polynomial.X] :
      Fin 4 → Polynomial (ValuedClosure k)) 1 = 0 := rfl
  have hv2 : (![0, 0, Polynomial.C (epsilon k), Polynomial.X] :
      Fin 4 → Polynomial (ValuedClosure k)) 2 = Polynomial.C (epsilon k) := rfl
  have hv3 : (![0, 0, Polynomial.C (epsilon k), Polynomial.X] :
      Fin 4 → Polynomial (ValuedClosure k)) 3 = Polynomial.X := rfl
  rw [hv0, hv1, hv2, hv3]
  by_cases h0 : e 0 = 0
  · by_cases h1 : e 1 = 0
    · rw [h0, h1, pow_zero, one_mul, one_mul, ← Polynomial.C_pow, ← mul_assoc,
        ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases h3 : e 3 = i
      · rw [if_pos h3.symm, if_pos ⟨rfl, rfl, h3⟩]
      · rw [if_neg (fun h => h3 h.symm), if_neg (fun h => h3 h.2.2)]
    · rw [zero_pow h1, mul_zero, zero_mul, zero_mul, mul_zero, Polynomial.coeff_zero,
        if_neg (fun h => h1 h.2.1)]
  · rw [zero_pow h0, zero_mul, zero_mul, zero_mul, mul_zero, Polynomial.coeff_zero,
      if_neg (fun h => h0 h.1)]

theorem coeff_coefficientIn {A : Type} [CommRing A] {n : ℕ} (v : Fin n) (j : ℕ) (p : Poly A n)
    (m : Fin n →₀ ℕ) :
    (coefficientIn v j p).coeff m = if m v = 0 then p.coeff (m + Finsupp.single v j) else 0 := by
  classical
  unfold coefficientIn
  rw [MvPolynomial.coeff_sum]
  simp_rw [apply_ite (MvPolynomial.coeff m), MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero]
  split_ifs with hm
  · rw [Finset.sum_eq_single (m + Finsupp.single v j)]
    · have h1 : (m + Finsupp.single v j) v = j := by simp [hm]
      have h2 : m + Finsupp.single v j - Finsupp.single v j = m := add_tsub_cancel_right _ _
      rw [if_pos h1, if_pos h2]
    · intro e _ hne
      split_ifs with h1 h2
      · exfalso; apply hne; rw [← h2]
        exact (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1.ge)).symm
      · rfl
      · rfl
    · intro hnot
      rw [MvPolynomial.notMem_support_iff] at hnot
      simp [hnot]
  · apply Finset.sum_eq_zero
    intro e _
    split_ifs with h1 h2
    · exfalso; apply hm; rw [← h2]; simp [h1]
    · rfl
    · rfl

theorem trailing_spec {A : Type} [CommRing A] {n : ℕ} (v : Fin n) (p : Poly A n) (hp : p ≠ 0) :
    ∃ j, trailing v p = coefficientIn v j p ∧ (∀ e ∈ p.support, j ≤ e v) ∧
      (∃ e ∈ p.support, e v = j) := by
  have h : p.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (fun h => hp (MvPolynomial.support_eq_empty.mp h))
  refine ⟨(p.support.image (fun e => e v)).min' (h.image _), ?_, ?_, ?_⟩
  · unfold trailing; rw [dif_pos h]
  · intro e he; apply Finset.min'_le; exact Finset.mem_image_of_mem _ he
  · have := Finset.min'_mem (p.support.image (fun e => e v)) (h.image _)
    rw [Finset.mem_image] at this
    exact this

theorem Phat_eq {k : Type} [Field k] (D0 : ℕ) (P : Poly k 4) :
    asZPolynomial (MvPolynomial.map (algebraMap k (Constants k)) (kroneckerSubstitution D0 P)) =
      MvPolynomial.eval₂ (Polynomial.C.comp ((constantsMap k).comp (algebraMap k (Constants k))))
        ![Polynomial.C (epsilon k) ^ ((D0+1)^2), Polynomial.C (epsilon k) ^ (D0+1),
          Polynomial.C (epsilon k), Polynomial.X] P := by
  simp only [asZPolynomial, kroneckerSubstitution]
  rw [MvPolynomial.eval₂_map, ← MvPolynomial.eval₂_assoc, RingHom.comp_assoc]
  congr 1
  funext t
  fin_cases t <;> simp [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]

theorem ext4 (e e' : Fin 4 →₀ ℕ) (h0 : e 0 = e' 0) (h1 : e 1 = e' 1) (h2 : e 2 = e' 2)
    (h3 : e 3 = e' 3) : e = e' := by
  ext x
  fin_cases x
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem digit_lt {B a a' u u' : ℕ} (hu : u < B) (h : a < a') : B * a + u < B * a' + u' := by
  calc B * a + u < B * a + B := by omega
    _ = B * (a + 1) := by ring
    _ ≤ B * a' := Nat.mul_le_mul_left B h
    _ ≤ B * a' + u' := Nat.le_add_right _ _

theorem coeff_Phat {k : Type} [Field k] (D0 : ℕ) (P : Poly k 4) (i : ℕ) :
    (asZPolynomial (MvPolynomial.map (algebraMap k (Constants k))
      (kroneckerSubstitution D0 P))).coeff i =
      ∑ e ∈ P.support.filter (fun e => e 3 = i),
        constantsMap k (algebraMap k (Constants k) (P.coeff e)) *
          epsilon k ^ ((D0 + 1) * ((D0 + 1) * e 0 + e 1) + e 2) := by
  rw [Phat_eq, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Fin.prod_univ_four, RingHom.coe_comp, Function.comp_apply]
  have hv0 : (![Polynomial.C (epsilon k) ^ ((D0+1)^2), Polynomial.C (epsilon k) ^ (D0+1),
          Polynomial.C (epsilon k), Polynomial.X] :
      Fin 4 → Polynomial (ValuedClosure k)) 0 = Polynomial.C (epsilon k) ^ ((D0+1)^2) := rfl
  have hv1 : (![Polynomial.C (epsilon k) ^ ((D0+1)^2), Polynomial.C (epsilon k) ^ (D0+1),
          Polynomial.C (epsilon k), Polynomial.X] :
      Fin 4 → Polynomial (ValuedClosure k)) 1 = Polynomial.C (epsilon k) ^ (D0+1) := rfl
  have hv2 : (![Polynomial.C (epsilon k) ^ ((D0+1)^2), Polynomial.C (epsilon k) ^ (D0+1),
          Polynomial.C (epsilon k), Polynomial.X] :
      Fin 4 → Polynomial (ValuedClosure k)) 2 = Polynomial.C (epsilon k) := rfl
  have hv3 : (![Polynomial.C (epsilon k) ^ ((D0+1)^2), Polynomial.C (epsilon k) ^ (D0+1),
          Polynomial.C (epsilon k), Polynomial.X] :
      Fin 4 → Polynomial (ValuedClosure k)) 3 = Polynomial.X := rfl
  rw [hv0, hv1, hv2, hv3, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← Polynomial.C_pow,
    ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
  have hexp : (D0 + 1) ^ 2 * e 0 + (D0 + 1) * e 1 + e 2 =
      (D0 + 1) * ((D0 + 1) * e 0 + e 1) + e 2 := by ring
  rw [hexp]
  by_cases h3 : e 3 = i
  · rw [if_pos h3.symm, if_pos h3]
  · rw [if_neg (fun h => h3 h.symm), if_neg h3]

theorem key {k : Type} [Field k] (v : EpsilonValuation k) (P : Poly k 4) (hP : P ≠ 0) (D0 : ℕ)
    (hT : MvPolynomial.degreeOf 0 P ≤ D0) (hW : MvPolynomial.degreeOf 1 P ≤ D0)
    (heps : MvPolynomial.degreeOf 2 P ≤ D0) :
    let P2 := asZPolynomial (twiceTrailing (MvPolynomial.map (algebraMap k (Constants k)) P))
    let Phat := asZPolynomial (MvPolynomial.map (algebraMap k (Constants k))
      (kroneckerSubstitution D0 P))
    kroneckerSubstitution D0 P ≠ 0 ∧ P2 ≠ 0 ∧ ∃ N : ℕ,
      (∀ i, P2.coeff i ≠ 0 →
        v.val (P2.coeff i) ≤ (D0 : WithTop ℚ) ∧
          v.val (Phat.coeff i) = v.val (P2.coeff i) + (N : WithTop ℚ)) ∧
      (∀ i, P2.coeff i = 0 →
        ((N + D0 : ℕ) : WithTop ℚ) < v.val (Phat.coeff i)) := by
  intro P2 Phat
  classical
  have halg_inj : Function.Injective (algebraMap k (Constants k)) :=
    (algebraMap k (Constants k)).injective
  set Pm := MvPolynomial.map (algebraMap k (Constants k)) P with hPm
  have hPm_supp : Pm.support = P.support := MvPolynomial.support_map_of_injective P halg_inj
  have hPm_coeff : ∀ e, Pm.coeff e = algebraMap k (Constants k) (P.coeff e) :=
    fun e => MvPolynomial.coeff_map _ _ _
  have hc : ∀ e ∈ P.support, algebraMap k (Constants k) (P.coeff e) ≠ 0 := fun e he =>
    (map_ne_zero (algebraMap k (Constants k))).mpr (MvPolynomial.mem_support_iff.mp he)
  have hPm_ne : Pm ≠ 0 := by
    intro h
    apply hP
    rw [← MvPolynomial.support_eq_empty, ← hPm_supp, h, MvPolynomial.support_zero]
  -- degree bounds
  have hbd0 : ∀ e ∈ P.support, e 0 ≤ D0 := MvPolynomial.degreeOf_le_iff.mp hT
  have hbd1 : ∀ e ∈ P.support, e 1 ≤ D0 := MvPolynomial.degreeOf_le_iff.mp hW
  have hbd2 : ∀ e ∈ P.support, e 2 ≤ D0 := MvPolynomial.degreeOf_le_iff.mp heps
  -- first trailing
  obtain ⟨t0, hQ1, ht0_le, ht0_mem⟩ := trailing_spec 0 Pm hPm_ne
  rw [hPm_supp] at ht0_le ht0_mem
  have hQ1coeff : ∀ m, (trailing 0 Pm).coeff m =
      if m 0 = 0 then Pm.coeff (m + Finsupp.single 0 t0) else 0 := by
    intro m; rw [hQ1, coeff_coefficientIn]
  have hQ1ne : trailing 0 Pm ≠ 0 := by
    obtain ⟨e, he, he0⟩ := ht0_mem
    intro h
    have := hQ1coeff (e - Finsupp.single 0 t0)
    rw [h, MvPolynomial.coeff_zero] at this
    have hm0 : (e - Finsupp.single 0 t0 : Fin 4 →₀ ℕ) 0 = 0 := by simp [he0]
    have hme : e - Finsupp.single 0 t0 + Finsupp.single 0 t0 = e :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr he0.ge)
    rw [if_pos hm0, hme, hPm_coeff] at this
    exact hc e he this.symm
  obtain ⟨w0, hQ2, hw0_le, hw0_mem⟩ := trailing_spec 1 (trailing 0 Pm) hQ1ne
  have hQ2coeff : ∀ m, m 0 = 0 → m 1 = 0 →
      (twiceTrailing Pm).coeff m =
        algebraMap k (Constants k) (P.coeff (m + Finsupp.single 1 w0 + Finsupp.single 0 t0)) := by
    intro m hm0 hm1
    unfold twiceTrailing
    rw [hQ2, coeff_coefficientIn, if_pos hm1, hQ1coeff, if_pos (by simp [hm0]), hPm_coeff]
  have hw0_le' : ∀ e ∈ P.support, e 0 = t0 → w0 ≤ e 1 := by
    intro e he he0
    have hmem : e - Finsupp.single 0 t0 ∈ (trailing 0 Pm).support := by
      rw [MvPolynomial.mem_support_iff, hQ1coeff, if_pos (by simp [he0]),
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr he0.ge), hPm_coeff]
      exact hc e he
    have := hw0_le _ hmem
    simpa using this
  have hw0_mem' : ∃ e ∈ P.support, e 0 = t0 ∧ e 1 = w0 := by
    obtain ⟨m, hm, hm1⟩ := hw0_mem
    rw [MvPolynomial.mem_support_iff, hQ1coeff] at hm
    split_ifs at hm with hm0
    · refine ⟨m + Finsupp.single 0 t0, ?_, ?_, ?_⟩
      · rw [MvPolynomial.mem_support_iff]; rw [hPm_coeff] at hm; intro h; apply hm
        rw [h, map_zero]
      · simp [hm0]
      · simp [hm1]
    · exact absurd rfl hm
  have hP2i : ∀ i, P2.coeff i =
      ∑ e ∈ P.support.filter (fun e => e 0 = t0 ∧ e 1 = w0 ∧ e 3 = i),
        constantsMap k (algebraMap k (Constants k) (P.coeff e)) * epsilon k ^ (e 2) := by
    intro i
    show (asZPolynomial (twiceTrailing Pm)).coeff i = _
    rw [coeff_asZ]
    apply Finset.sum_nbij' (fun m => m + Finsupp.single 1 w0 + Finsupp.single 0 t0)
      (fun e => e - Finsupp.single 1 w0 - Finsupp.single 0 t0)
    · intro m hm
      rw [Finset.mem_filter] at hm ⊢
      obtain ⟨hm, hm0, hm1, hm3⟩ := hm
      rw [MvPolynomial.mem_support_iff, hQ2coeff m hm0 hm1] at hm
      refine ⟨MvPolynomial.mem_support_iff.mpr (fun h => hm (by rw [h, map_zero])), ?_, ?_, ?_⟩
      · simp [hm0]
      · simp [hm1]
      · simp [hm3]
    · intro e he
      rw [Finset.mem_filter] at he ⊢
      obtain ⟨he, he0, he1, he3⟩ := he
      have h0 : (e - Finsupp.single 1 w0 - Finsupp.single 0 t0 : Fin 4 →₀ ℕ) 0 = 0 := by
        simp [he0]
      have h1 : (e - Finsupp.single 1 w0 - Finsupp.single 0 t0 : Fin 4 →₀ ℕ) 1 = 0 := by
        simp [he1]
      refine ⟨?_, h0, h1, ?_⟩
      · rw [MvPolynomial.mem_support_iff, hQ2coeff _ h0 h1]
        have : e - Finsupp.single 1 w0 - Finsupp.single 0 t0 + Finsupp.single 1 w0 +
            Finsupp.single 0 t0 = e := by
          apply ext4 <;> simp [he0, he1]
        rw [this]; exact hc e he
      · simp [he3]
    · intro m _
      apply ext4 <;> simp
    · intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨_, he0, he1, _⟩ := he
      apply ext4 <;> simp [he0, he1]
    · intro m hm
      rw [Finset.mem_filter] at hm
      obtain ⟨_, hm0, hm1, _⟩ := hm
      rw [hQ2coeff m hm0 hm1]
      simp
  have hPhati : ∀ i, Phat.coeff i = ∑ e ∈ P.support.filter (fun e => e 3 = i),
        constantsMap k (algebraMap k (Constants k) (P.coeff e)) *
          epsilon k ^ ((D0 + 1) * ((D0 + 1) * e 0 + e 1) + e 2) :=
    fun i => coeff_Phat D0 P i
  obtain ⟨e₁, he₁, he₁0, he₁1⟩ := hw0_mem'
  have hw0_bd : w0 ≤ D0 := he₁1 ▸ hbd1 e₁ he₁
  have hκf : ∀ e ∈ P.support, e 0 = t0 → e 1 = w0 →
      (D0 + 1) * ((D0 + 1) * e 0 + e 1) + e 2 = (D0 + 1) * ((D0 + 1) * t0 + w0) + e 2 := by
    intro e _ h0 h1; rw [h0, h1]
  have hκg : ∀ e ∈ P.support, ¬ (e 0 = t0 ∧ e 1 = w0) →
      (D0 + 1) * ((D0 + 1) * t0 + w0) + D0 < (D0 + 1) * ((D0 + 1) * e 0 + e 1) + e 2 := by
    intro e he hne
    apply digit_lt (by omega)
    have h0 := ht0_le e he
    rcases Nat.lt_or_ge t0 (e 0) with hlt | hge
    · exact digit_lt (by omega) hlt
    · have h0' : e 0 = t0 := le_antisymm hge h0
      have h1 := hw0_le' e he h0'
      have h1' : w0 < e 1 := lt_of_le_of_ne h1 (fun h => hne ⟨h0', h.symm⟩)
      rw [h0']; omega
  have hinjA : ∀ i, Set.InjOn (fun e : Fin 4 →₀ ℕ => (D0 + 1) * ((D0 + 1) * e 0 + e 1) + e 2)
      (P.support.filter (fun e => e 3 = i) : Set (Fin 4 →₀ ℕ)) := by
    intro i e he e' he' heq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at he he'
    obtain ⟨he, he3⟩ := he
    obtain ⟨he', he3'⟩ := he'
    simp only at heq
    have hb1 := hbd1 e he; have hb2 := hbd2 e he
    have hb1' := hbd1 e' he'; have hb2' := hbd2 e' he'
    have hα : (D0 + 1) * e 0 + e 1 = (D0 + 1) * e' 0 + e' 1 := by
      rcases lt_trichotomy ((D0 + 1) * e 0 + e 1) ((D0 + 1) * e' 0 + e' 1) with h | h | h
      · exact absurd heq (ne_of_lt (digit_lt (by omega) h))
      · exact h
      · exact absurd heq.symm (ne_of_lt (digit_lt (by omega) h))
    have h2 : e 2 = e' 2 := by rw [hα] at heq; omega
    have h0 : e 0 = e' 0 := by
      rcases lt_trichotomy (e 0) (e' 0) with h | h | h
      · exact absurd hα (ne_of_lt (digit_lt (by omega) h))
      · exact h
      · exact absurd hα.symm (ne_of_lt (digit_lt (by omega) h))
    have h1 : e 1 = e' 1 := by rw [h0] at hα; omega
    exact ext4 e e' h0 h1 h2 (he3.trans he3'.symm)
  have hinjB : ∀ i, Set.InjOn (fun e : Fin 4 →₀ ℕ => e 2)
      (P.support.filter (fun e => e 0 = t0 ∧ e 1 = w0 ∧ e 3 = i) : Set (Fin 4 →₀ ℕ)) := by
    intro i e he e' he' heq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at he he'
    exact ext4 e e' (he.2.1.trans he'.2.1.symm) (he.2.2.1.trans he'.2.2.1.symm) heq
      (he.2.2.2.trans he'.2.2.2.symm)
  have hBne_of : ∀ i, (P.support.filter (fun e => e 0 = t0 ∧ e 1 = w0 ∧ e 3 = i)).Nonempty →
      ∃ e' ∈ P.support.filter (fun e => e 0 = t0 ∧ e 1 = w0 ∧ e 3 = i),
        (∀ e ∈ P.support.filter (fun e => e 0 = t0 ∧ e 1 = w0 ∧ e 3 = i), e' 2 ≤ e 2) ∧
        v.val (P2.coeff i) = ((e' 2 : ℕ) : WithTop ℚ) := by
    intro i hne
    rw [hP2i i]
    exact v_sum_term v _ (fun e => e 2) (fun e => algebraMap k (Constants k) (P.coeff e))
      (hinjB i) (fun e he => hc e (Finset.mem_filter.mp he).1) hne
  have hAne_of : ∀ i, (P.support.filter (fun e => e 3 = i)).Nonempty →
      ∃ e' ∈ P.support.filter (fun e => e 3 = i),
        (∀ e ∈ P.support.filter (fun e => e 3 = i),
          (D0 + 1) * ((D0 + 1) * e' 0 + e' 1) + e' 2 ≤ (D0 + 1) * ((D0 + 1) * e 0 + e 1) + e 2) ∧
        v.val (Phat.coeff i) = (((D0 + 1) * ((D0 + 1) * e' 0 + e' 1) + e' 2 : ℕ) : WithTop ℚ) := by
    intro i hne
    rw [hPhati i]
    exact v_sum_term v _ (fun e => (D0 + 1) * ((D0 + 1) * e 0 + e 1) + e 2)
      (fun e => algebraMap k (Constants k) (P.coeff e)) (hinjA i)
      (fun e he => hc e (Finset.mem_filter.mp he).1) hne
  have hval_ne : ∀ (x : ValuedClosure k) (n : ℕ), v.val x = ((n : ℕ) : WithTop ℚ) → x ≠ 0 := by
    intro x n h hx; rw [hx, v.zero] at h; exact WithTop.natCast_ne_top n h.symm
  refine ⟨?_, ?_, (D0 + 1) * ((D0 + 1) * t0 + w0), ?_, ?_⟩
  · intro hk
    obtain ⟨e₂, he₂⟩ : P.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (fun h => hP (MvPolynomial.support_eq_empty.mp h))
    have hne : (P.support.filter (fun e => e 3 = e₂ 3)).Nonempty :=
      ⟨e₂, Finset.mem_filter.mpr ⟨he₂, rfl⟩⟩
    obtain ⟨_, _, _, hv⟩ := hAne_of (e₂ 3) hne
    apply hval_ne _ _ hv
    show (asZPolynomial (MvPolynomial.map (algebraMap k (Constants k))
      (kroneckerSubstitution D0 P))).coeff (e₂ 3) = 0
    rw [hk]; simp [asZPolynomial]
  · intro h0
    have hne : (P.support.filter (fun e => e 0 = t0 ∧ e 1 = w0 ∧ e 3 = e₁ 3)).Nonempty :=
      ⟨e₁, Finset.mem_filter.mpr ⟨he₁, he₁0, he₁1, rfl⟩⟩
    obtain ⟨_, _, _, hv⟩ := hBne_of (e₁ 3) hne
    apply hval_ne _ _ hv
    rw [h0, Polynomial.coeff_zero]
  · intro i hi
    have hne : (P.support.filter (fun e => e 0 = t0 ∧ e 1 = w0 ∧ e 3 = i)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hB; apply hi; rw [hP2i i, hB, Finset.sum_empty]
    obtain ⟨e', he', hmin', hv'⟩ := hBne_of i hne
    have hne' : (P.support.filter (fun e => e 3 = i)).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
        (Finset.mem_filter.mp hx).2.2.2⟩⟩
    obtain ⟨es, hes, hmins, hvs⟩ := hAne_of i hne'
    rw [hv', hvs]
    obtain ⟨he'P, he'0, he'1, he'3⟩ := Finset.mem_filter.mp he'
    obtain ⟨hesP, hes3⟩ := Finset.mem_filter.mp hes
    have h1 : e' 2 ≤ D0 := hbd2 e' he'P
    have hle := hmins e' (Finset.mem_filter.mpr ⟨he'P, he'3⟩)
    rw [hκf e' he'P he'0 he'1] at hle
    have h2 : (D0 + 1) * ((D0 + 1) * es 0 + es 1) + es 2 =
        (D0 + 1) * ((D0 + 1) * t0 + w0) + e' 2 := by
      by_cases hcase : es 0 = t0 ∧ es 1 = w0
      · have := hmin' es (Finset.mem_filter.mpr ⟨hesP, hcase.1, hcase.2, hes3⟩)
        rw [hκf es hesP hcase.1 hcase.2] at hle ⊢
        omega
      · have := hκg es hesP hcase
        omega
    constructor
    · exact_mod_cast h1
    · rw [h2, Nat.cast_add, add_comm]
  · intro i hi
    have hBe : P.support.filter (fun e => e 0 = t0 ∧ e 1 = w0 ∧ e 3 = i) = ∅ := by
      by_contra hne
      obtain ⟨_, _, _, hv⟩ := hBne_of i (Finset.nonempty_iff_ne_empty.mpr hne)
      exact hval_ne _ _ hv hi
    by_cases hA : (P.support.filter (fun e => e 3 = i)).Nonempty
    · obtain ⟨es, hes, _, hvs⟩ := hAne_of i hA
      rw [hvs]
      obtain ⟨hesP, hes3⟩ := Finset.mem_filter.mp hes
      have hcase : ¬ (es 0 = t0 ∧ es 1 = w0) := by
        intro h
        have : es ∈ P.support.filter (fun e => e 0 = t0 ∧ e 1 = w0 ∧ e 3 = i) :=
          Finset.mem_filter.mpr ⟨hesP, h.1, h.2, hes3⟩
        rw [hBe] at this
        exact Finset.notMem_empty _ this
      have := hκg es hesP hcase
      exact_mod_cast this
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      rw [hPhati i, hA, Finset.sum_empty, v.zero]
      exact WithTop.natCast_lt_top _

end P2M_0f86178b


namespace P2M_0f86178b

theorem gauss_transfer {k : Type} [Field k] (v : EpsilonValuation k)
    (P2 Phat : Polynomial (ValuedClosure k)) (D0 N : ℕ) (hP2 : P2 ≠ 0)
    (H1 : ∀ i, P2.coeff i ≠ 0 →
        v.val (P2.coeff i) ≤ (D0 : WithTop ℚ) ∧
          v.val (Phat.coeff i) = v.val (P2.coeff i) + (N : WithTop ℚ))
    (H2 : ∀ i, P2.coeff i = 0 → ((N + D0 : ℕ) : WithTop ℚ) < v.val (Phat.coeff i)) :
    gaussValuation v P2 < v.val (P2.eval 0) ↔ gaussValuation v Phat < v.val (Phat.eval 0) := by
  have hsupp : P2.support.Nonempty := Polynomial.support_nonempty.mpr hP2
  obtain ⟨i0, hi0, hinf⟩ := Finset.exists_mem_eq_inf P2.support hsupp (fun i => v.val (P2.coeff i))
  have hg2 : gaussValuation v P2 = v.val (P2.coeff i0) := hinf
  have hi0' : P2.coeff i0 ≠ 0 := Polynomial.mem_support_iff.mp hi0
  obtain ⟨hD, hi0eq⟩ := H1 i0 hi0'
  have hgD : gaussValuation v P2 ≤ (D0 : WithTop ℚ) := by rw [hg2]; exact hD
  have hgle : ∀ i, P2.coeff i ≠ 0 → gaussValuation v P2 ≤ v.val (P2.coeff i) := fun i hi =>
    Finset.inf_le (f := fun i => v.val (P2.coeff i)) (Polynomial.mem_support_iff.mpr hi)
  have hND : gaussValuation v P2 + (N : WithTop ℚ) ≤ ((N + D0 : ℕ) : WithTop ℚ) := by
    rw [Nat.cast_add, add_comm (N : WithTop ℚ)]
    gcongr
  have hghat : gaussValuation v Phat = gaussValuation v P2 + (N : WithTop ℚ) := by
    apply le_antisymm
    · have hi0hat : Phat.coeff i0 ≠ 0 := by
        intro h
        rw [h, v.zero] at hi0eq
        have hne : v.val (P2.coeff i0) + (N : WithTop ℚ) ≠ ⊤ :=
          WithTop.add_ne_top.mpr ⟨ne_top_of_le_ne_top (WithTop.natCast_ne_top D0) hD,
            WithTop.natCast_ne_top N⟩
        exact hne hi0eq.symm
      calc gaussValuation v Phat ≤ v.val (Phat.coeff i0) :=
            Finset.inf_le (f := fun i => v.val (Phat.coeff i)) (Polynomial.mem_support_iff.mpr hi0hat)
        _ = v.val (P2.coeff i0) + (N : WithTop ℚ) := hi0eq
        _ = gaussValuation v P2 + (N : WithTop ℚ) := by rw [hg2]
    · apply Finset.le_inf
      intro j _
      by_cases hj2 : P2.coeff j = 0
      · exact le_of_lt (lt_of_le_of_lt hND (H2 j hj2))
      · show gaussValuation v P2 + (N : WithTop ℚ) ≤ v.val (Phat.coeff j)
        rw [(H1 j hj2).2]
        gcongr
        exact hgle j hj2
  rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero, hghat]
  by_cases h0 : P2.coeff 0 = 0
  · rw [h0, v.zero]
    have hlt : gaussValuation v P2 < ⊤ := lt_of_le_of_lt hgD (WithTop.natCast_lt_top D0)
    constructor
    · intro _
      exact lt_of_le_of_lt hND (H2 0 h0)
    · intro _; exact hlt
  · rw [(H1 0 h0).2]
    exact (WithTop.add_lt_add_iff_right (WithTop.natCast_ne_top N)).symm

end P2M_0f86178b

theorem solution {k : Type} [Field k] (v : EpsilonValuation k)
    (P : Poly k 4) (hP : P ≠ 0) (D0 : ℕ)
    (hT : MvPolynomial.degreeOf 0 P ≤ D0) (hW : MvPolynomial.degreeOf 1 P ≤ D0)
    (heps : MvPolynomial.degreeOf 2 P ≤ D0) :
    kroneckerSubstitution D0 P ≠ 0 ∧
      (let P2 := asZPolynomial (twiceTrailing (MvPolynomial.map (algebraMap k (Constants k)) P))
       let Phat := asZPolynomial (MvPolynomial.map (algebraMap k (Constants k))
         (kroneckerSubstitution D0 P))
       gaussValuation v P2 < v.val (P2.eval 0) ↔
         gaussValuation v Phat < v.val (Phat.eval 0)) := by
  obtain ⟨hk, hP2, N, H1, H2⟩ := P2M_0f86178b.key v P hP D0 hT hW heps
  exact ⟨hk, P2M_0f86178b.gauss_transfer v _ _ D0 N hP2 H1 H2⟩
