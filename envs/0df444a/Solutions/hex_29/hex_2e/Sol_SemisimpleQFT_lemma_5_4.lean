-- Prove2me | solution 1 for SemisimpleQFT.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:05:22.071695+00:00
-- url     : https://prove2.me/submissions/c59dde99-7f20-4225-a948-c136f5ea9403

import Definitions.hex_f3.hex_f6.Def_SemisimpleQFT_Fourier

open scoped BigOperators ComplexConjugate

open SemisimpleQFT

namespace P2M_292ec1eb

open scoped Matrix.Norms.L2Operator in
theorem entry_le_specNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (i : m) (j : n) : ‖M i j‖ ≤ QAlgorithms.specNorm M := by
  have h := M.l2_opNorm_mulVec (WithLp.toLp 2 (Pi.single j (1:ℂ)))
  have h1 : ‖(WithLp.toLp 2 (Pi.single j (1:ℂ)) : EuclideanSpace ℂ n)‖ = 1 := by
    have := PiLp.norm_single (p := 2) (β := fun _ : n => ℂ) j (1:ℂ)
    simp
  rw [h1, mul_one] at h
  refine le_trans ?_ h
  have h2 := PiLp.norm_apply_le ((EuclideanSpace.equiv m ℂ).symm
    (M.mulVec (WithLp.toLp 2 (Pi.single j (1:ℂ)) : EuclideanSpace ℂ n).ofLp)) i
  have h3 : ((EuclideanSpace.equiv m ℂ).symm
      (M.mulVec (WithLp.toLp 2 (Pi.single j (1:ℂ)) : EuclideanSpace ℂ n).ofLp)).ofLp i
        = M i j := by
    simp [EuclideanSpace.equiv]
  rw [h3] at h2
  exact h2

open scoped Matrix.Norms.L2Operator in
theorem specNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) : 0 ≤ QAlgorithms.specNorm M := by
  unfold QAlgorithms.specNorm
  exact norm_nonneg _

section CB

variable {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} [Fintype ι]

theorem norm_sq_eq (c : CompBasis A ι) (x : A) :
    c.norm x ^ 2 = ∑ a, ‖c.coord x a‖ ^ 2 := by
  unfold CompBasis.norm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))]

theorem norm_sq_complex (c : CompBasis A ι) (x : A) :
    ((c.norm x ^ 2 : ℝ) : ℂ) = c.inner x x := by
  rw [norm_sq_eq]
  unfold CompBasis.inner
  push_cast
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Complex.conj_mul']

theorem coord_eq_zero_of_norm (c : CompBasis A ι) (x : A) (h : c.norm x = 0) (a : ι) :
    c.coord x a = 0 := by
  have h2 : c.norm x ^ 2 = 0 := by rw [h]; ring
  rw [norm_sq_eq] at h2
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).1 h2 a
    (Finset.mem_univ _)
  simpa using this

theorem inner_eq_zero_left (c : CompBasis A ι) (x y : A) (h : c.norm x = 0) :
    c.inner x y = 0 := by
  unfold CompBasis.inner
  simp [coord_eq_zero_of_norm c x h]

theorem inner_eq_zero_right (c : CompBasis A ι) (x y : A) (h : c.norm y = 0) :
    c.inner x y = 0 := by
  unfold CompBasis.inner
  simp [coord_eq_zero_of_norm c y h]

theorem inner_sum_sum {κ : Type*} (c : CompBasis A ι) (S : Finset κ) (v : κ → A) :
    c.inner (∑ p ∈ S, v p) (∑ q ∈ S, v q) = ∑ p ∈ S, ∑ q ∈ S, c.inner (v p) (v q) := by
  unfold CompBasis.inner
  simp only [map_sum, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Finset.sum_comm]

theorem main_ineq {κ : Type*} [DecidableEq κ] (c : CompBasis A ι) (S : Finset κ) (v : κ → A)
    (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hb : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ‖c.inner (v p) (v q)‖ ≤ δ * c.norm (v p) * c.norm (v q)) :
    |c.norm (∑ p ∈ S, v p) ^ 2 - ∑ p ∈ S, c.norm (v p) ^ 2| ≤
      ((S.card : ℝ) - 1) * δ * ∑ p ∈ S, c.norm (v p) ^ 2 := by
  set r := c.norm (∑ p ∈ S, v p) ^ 2 - ∑ p ∈ S, c.norm (v p) ^ 2 with hr
  have hrC : (r : ℂ) = ∑ p ∈ S, ∑ q ∈ S, (if p = q then 0 else c.inner (v p) (v q)) := by
    have e1 : (r : ℂ) = ((c.norm (∑ p ∈ S, v p) ^ 2 : ℝ) : ℂ) -
        ∑ p ∈ S, ((c.norm (v p) ^ 2 : ℝ) : ℂ) := by
      rw [hr]; push_cast; ring
    rw [e1, norm_sq_complex, inner_sum_sum]
    simp_rw [norm_sq_complex]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have e2 : ∀ q ∈ S, (if p = q then (0:ℂ) else c.inner (v p) (v q)) =
        c.inner (v p) (v q) - (if p = q then c.inner (v p) (v q) else 0) := by
      intro q _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e2, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp [hp]
  have h1 : |r| ≤ ∑ p ∈ S, ∑ q ∈ S,
      (if p = q then 0 else δ * c.norm (v p) * c.norm (v q)) := by
    have : ‖(r : ℂ)‖ = |r| := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← this, hrC]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum (fun p hp => ?_)
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum (fun q hq => ?_)
    split_ifs with hpq
    · simp
    · exact hb p hp q hq hpq
  have h2 : ∑ p ∈ S, ∑ q ∈ S, (if p = q then 0 else δ * c.norm (v p) * c.norm (v q)) =
      δ * ((∑ p ∈ S, c.norm (v p)) ^ 2 - ∑ p ∈ S, c.norm (v p) ^ 2) := by
    have e3 : ∀ p ∈ S, (∑ q ∈ S, (if p = q then 0 else δ * c.norm (v p) * c.norm (v q))) =
        δ * (c.norm (v p) * ∑ q ∈ S, c.norm (v q)) - δ * c.norm (v p) ^ 2 := by
      intro p hp
      have e4 : ∀ q ∈ S, (if p = q then (0:ℝ) else δ * c.norm (v p) * c.norm (v q)) =
          δ * c.norm (v p) * c.norm (v q) -
            (if p = q then δ * c.norm (v p) * c.norm (v q) else 0) := by
        intro q _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl e4, Finset.sum_sub_distrib, Finset.sum_ite_eq]
      simp only [hp, if_true]
      rw [Finset.mul_sum, Finset.mul_sum]
      ring_nf
    rw [Finset.sum_congr rfl e3, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, sq]
    ring
  have h3 : (∑ p ∈ S, c.norm (v p)) ^ 2 ≤ (S.card : ℝ) * ∑ p ∈ S, c.norm (v p) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  calc |r| ≤ _ := h1
    _ = _ := h2
    _ ≤ δ * ((S.card : ℝ) * ∑ p ∈ S, c.norm (v p) ^ 2 - ∑ p ∈ S, c.norm (v p) ^ 2) := by
        gcongr
    _ = _ := by ring

end CB

theorem inner_bound {A : Type*} [Ring A] [Algebra ℂ A] {Λ J : Type*} [Fintype J] [DecidableEq J]
    {ι : Type*} [Fintype ι]
    (F : FourierData A Λ J) (c : CompBasis A ι) (δ : ℝ) (hδ : F.IsNice c δ) (p q : F.Idx)
    (hpq : p ≠ q) :
    ‖c.inner (F.EI p) (F.EI q)‖ ≤ δ * c.norm (F.EI p) * c.norm (F.EI q) := by
  have hentry : ‖(F.gram c - 1) p q‖ ≤ δ := (entry_le_specNorm _ p q).trans hδ
  rw [Matrix.sub_apply, Matrix.one_apply_ne hpq, sub_zero] at hentry
  simp only [FourierData.gram, Matrix.of_apply] at hentry
  by_cases hp : c.norm (F.EI p) = 0
  · rw [inner_eq_zero_left c _ _ hp]; simp [hp]
  by_cases hq : c.norm (F.EI q) = 0
  · rw [inner_eq_zero_right c _ _ hq]; simp [hq]
  have hp0 : 0 < c.norm (F.EI p) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hp)
  have hq0 : 0 < c.norm (F.EI q) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hq)
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp0.le,
    Real.norm_of_nonneg hq0.le, div_le_iff₀ (by positivity)] at hentry
  linarith

open Classical in
theorem key {R : Type*} [Ring R] [Algebra ℂ R] {A B : Subalgebra ℂ R} (hBA : B ≤ A)
    {ΛA ΛB : Type*} {JA JB : Type*} [Fintype JA] [DecidableEq JA] [Fintype JB] [DecidableEq JB]
    (FA : FourierData A ΛA JA) (FB : FourierData B ΛB JB) (tr : JA → JB)
    (h : IsAdapted hBA FA FB tr) (k l : JB) (hkl : FB.lab k = FB.lab l) :
    (⟨((FB.E k l : B) : R), hBA (FB.E k l).2⟩ : A) =
      ∑ P : JA, ∑ Q : JA,
        if FA.lab P = FA.lab Q ∧ tr P = k ∧ tr Q = l then FA.E P Q else 0 := by
  have rep_entry : ∀ P Q : JA,
      FA.rep (⟨((FB.E k l : B) : R), hBA (FB.E k l).2⟩ : A) P Q =
        if FA.lab P = FA.lab Q ∧ tr P = k ∧ tr Q = l then 1 else 0 := by
    intro P Q
    by_cases hPQ : FA.lab P = FA.lab Q
    · by_cases hB : FB.lab (tr P) = FB.lab (tr Q)
      · rw [h.rep_eq _ (FB.E k l).2 P Q hPQ hB]
        have : (⟨((FB.E k l : B) : R), (FB.E k l).2⟩ : B) = FB.E k l := rfl
        rw [this, FB.rep_E hkl, Matrix.single_apply]
        by_cases h1 : tr P = k ∧ tr Q = l
        · simp [hPQ, h1]
        · have h2 : ¬ (k = tr P ∧ l = tr Q) := by
            rintro ⟨rfl, rfl⟩; exact h1 ⟨rfl, rfl⟩
          simp only [h2, if_false]
          rw [if_neg]
          rintro ⟨_, h3⟩; exact h1 h3
      · rw [h.rep_zero _ (FB.E k l).2 P Q hPQ hB]
        rw [if_neg]
        rintro ⟨_, rfl, rfl⟩
        exact hB hkl
    · rw [FA.rep_block _ P Q hPQ, if_neg]
      rintro ⟨h1, _⟩; exact hPQ h1
  apply FA.rep_injective
  ext P' Q'
  rw [rep_entry P' Q']
  rw [map_sum, Matrix.sum_apply]
  simp_rw [map_sum, Matrix.sum_apply]
  have hterm : ∀ P Q : JA,
      FA.rep (if FA.lab P = FA.lab Q ∧ tr P = k ∧ tr Q = l then FA.E P Q else 0) P' Q' =
        if (FA.lab P = FA.lab Q ∧ tr P = k ∧ tr Q = l) ∧ P = P' ∧ Q = Q' then 1 else 0 := by
    intro P Q
    split_ifs with h1 h2 h2
    · rw [FA.rep_E h1.1, Matrix.single_apply, if_pos h2.2]
    · rw [FA.rep_E h1.1, Matrix.single_apply, if_neg (fun h3 => h2 ⟨h1, h3⟩)]
    · exact absurd h2.1 h1
    · simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single P']
  · rw [Finset.sum_eq_single Q']
    · simp
    · intro b _ hb; simp [hb]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    simp [hb]
  · intro hb; exact absurd (Finset.mem_univ _) hb

end P2M_292ec1eb

open Classical in
theorem solution {R : Type*} [Ring R] [Algebra ℂ R] {A B : Subalgebra ℂ R} (hBA : B ≤ A)
    {ΛA ΛB : Type*} {JA JB : Type*} [Fintype JA] [DecidableEq JA] [Fintype JB] [DecidableEq JB]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (FA : FourierData A ΛA JA) (FB : FourierData B ΛB JB) (tr : JA → JB)
    (h : IsAdapted hBA FA FB tr) (c : CompBasis A ι) (δ : ℝ) (hδ : FA.IsNice c δ)
    (k l : JB) (hkl : FB.lab k = FB.lab l) :
    |c.norm (⟨((FB.E k l : B) : R), hBA (FB.E k l).2⟩ : A) ^ 2 -
        ∑ P : JA, ∑ Q : JA,
          if FA.lab P = FA.lab Q ∧ tr P = k ∧ tr Q = l then c.norm (FA.E P Q) ^ 2 else 0| ≤
      ((Nat.card {PQ : JA × JA // FA.lab PQ.1 = FA.lab PQ.2 ∧ tr PQ.1 = k ∧ tr PQ.2 = l} : ℝ) - 1) *
        δ * ∑ P : JA, ∑ Q : JA,
          if FA.lab P = FA.lab Q ∧ tr P = k ∧ tr Q = l then c.norm (FA.E P Q) ^ 2 else 0 := by
  rw [P2M_292ec1eb.key hBA FA FB tr h k l hkl]
  set S := Finset.univ.filter
    (fun p : JA × JA => FA.lab p.1 = FA.lab p.2 ∧ tr p.1 = k ∧ tr p.2 = l) with hS
  have hsum1 : (∑ P : JA, ∑ Q : JA,
      if FA.lab P = FA.lab Q ∧ tr P = k ∧ tr Q = l then FA.E P Q else 0) =
        ∑ p ∈ S, FA.E p.1 p.2 := by
    rw [hS, Finset.sum_filter, Fintype.sum_prod_type]
  have hsum2 : (∑ P : JA, ∑ Q : JA,
      if FA.lab P = FA.lab Q ∧ tr P = k ∧ tr Q = l then c.norm (FA.E P Q) ^ 2 else 0) =
        ∑ p ∈ S, c.norm (FA.E p.1 p.2) ^ 2 := by
    rw [hS, Finset.sum_filter, Fintype.sum_prod_type]
  have hcard : Nat.card {PQ : JA × JA // FA.lab PQ.1 = FA.lab PQ.2 ∧ tr PQ.1 = k ∧ tr PQ.2 = l}
      = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsum1, hsum2, hcard]
  apply P2M_292ec1eb.main_ineq c S (fun p => FA.E p.1 p.2) δ
  · exact le_trans (P2M_292ec1eb.specNorm_nonneg _) hδ
  · intro p hp q hq hpq
    have hp' := (Finset.mem_filter.1 hp).2
    have hq' := (Finset.mem_filter.1 hq).2
    exact P2M_292ec1eb.inner_bound FA c δ hδ ⟨p, hp'.1⟩ ⟨q, hq'.1⟩
      (fun h => hpq (congrArg Subtype.val h))
