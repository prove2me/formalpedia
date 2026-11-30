-- Prove2me | solution 1 for WildeQIT.Packing.lemma_16_6_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T08:00:46.072295+00:00
-- url     : https://prove2.me/submissions/6cc39773-9b71-498d-933b-6eeb23f12f99

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Matrix
open scoped ComplexOrder

private noncomputable def hsRe {n : Type} [Fintype n] (A B : Matrix n n ℂ) : ℝ :=
  (Aᴴ * B).trace.re

private noncomputable def hsSq {n : Type} [Fintype n] (A : Matrix n n ℂ) : ℝ :=
  (Aᴴ * A).trace.re

private lemma hsRe_eq_sum {n : Type} [Fintype n] (A B : Matrix n n ℂ) :
    hsRe A B = ∑ t : (n × n) × Bool,
      (if t.2 then (A t.1.1 t.1.2).re else (A t.1.1 t.1.2).im) *
      (if t.2 then (B t.1.1 t.1.2).re else (B t.1.1 t.1.2).im) := by
  unfold hsRe
  change (∑ j : n, (Aᴴ * B) j j).re = _
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

private lemma hsSq_eq_sum {n : Type} [Fintype n] (A : Matrix n n ℂ) :
    hsSq A = ∑ t : (n × n) × Bool,
      (if t.2 then (A t.1.1 t.1.2).re else (A t.1.1 t.1.2).im) ^ 2 := by
  change hsRe A A = _
  rw [hsRe_eq_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

private lemma hsSq_nonneg {n : Type} [Fintype n] (A : Matrix n n ℂ) : 0 ≤ hsSq A := by
  rw [hsSq_eq_sum]
  exact Finset.sum_nonneg fun t _ => sq_nonneg _

private lemma hsRe_self {n : Type} [Fintype n] (A : Matrix n n ℂ) : hsRe A A = hsSq A := rfl

private lemma hsRe_comm {n : Type} [Fintype n] (A B : Matrix n n ℂ) : hsRe A B = hsRe B A := by
  rw [hsRe_eq_sum, hsRe_eq_sum]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

private lemma hsRe_sub_right {n : Type} [Fintype n] (A B C : Matrix n n ℂ) :
    hsRe A (B - C) = hsRe A B - hsRe A C := by
  simp [hsRe, mul_sub, Matrix.trace_sub]

private lemma hsRe_sum_right {n : Type} [Fintype n] {ι : Type*} (s : Finset ι)
    (A : Matrix n n ℂ) (f : ι → Matrix n n ℂ) :
    hsRe A (∑ i ∈ s, f i) = ∑ i ∈ s, hsRe A (f i) := by
  simp [hsRe, Finset.mul_sum, Matrix.trace_sum]

private lemma hsRe_le_sqrt_mul {n : Type} [Fintype n] (A B : Matrix n n ℂ) :
    hsRe A B ≤ Real.sqrt (hsSq A) * Real.sqrt (hsSq B) := by
  have hsq : (hsRe A B) ^ 2 ≤ hsSq A * hsSq B := by
    rw [hsRe_eq_sum, hsSq_eq_sum, hsSq_eq_sum]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  rw [← Real.sqrt_mul (hsSq_nonneg A)]
  exact Real.le_sqrt_of_sq_le hsq

private lemma hsSq_add_pythag {n : Type} [Fintype n] [DecidableEq n] (P X : Matrix n n ℂ)
    (hP : IsStarProjection P) :
    hsSq X = hsSq (P * X) + hsSq ((1 - P) * X) := by
  have hPsa : Pᴴ = P := hP.isSelfAdjoint
  have hPidem : P * P = P := hP.isIdempotentElem
  have h1Psa : (1 - P)ᴴ = 1 - P := hP.one_sub.isSelfAdjoint
  have h1Pidem : (1 - P) * (1 - P) = 1 - P := hP.one_sub.isIdempotentElem
  have hsum : (P * X)ᴴ * (P * X) + ((1 - P) * X)ᴴ * ((1 - P) * X) = Xᴴ * X := by
    rw [conjTranspose_mul, conjTranspose_mul, hPsa, h1Psa]
    calc Xᴴ * P * (P * X) + Xᴴ * (1 - P) * ((1 - P) * X)
        = Xᴴ * ((P * P) + (1 - P) * (1 - P)) * X := by
          simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
      _ = Xᴴ * (P + (1 - P)) * X := by rw [hPidem, h1Pidem]
      _ = Xᴴ * 1 * X := by congr 2; abel
      _ = Xᴴ * X := by rw [Matrix.mul_one]
  unfold hsSq
  rw [← Complex.add_re, ← Matrix.trace_add, hsum]

private lemma hsRe_one_sub_left {n : Type} [Fintype n] [DecidableEq n] (P A B : Matrix n n ℂ)
    (hP : IsStarProjection P) :
    hsRe A ((1 - P) * B) = hsRe ((1 - P) * A) ((1 - P) * B) := by
  have h1Psa : (1 - P)ᴴ = 1 - P := hP.one_sub.isSelfAdjoint
  have h1Pidem : (1 - P) * (1 - P) = 1 - P := hP.one_sub.isIdempotentElem
  unfold hsRe
  rw [conjTranspose_mul, h1Psa]
  have hmat : Aᴴ * (1 - P) * ((1 - P) * B) = Aᴴ * ((1 - P) * B) := by
    calc Aᴴ * (1 - P) * ((1 - P) * B)
        = Aᴴ * ((1 - P) * (1 - P)) * B := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * (1 - P) * B := by rw [h1Pidem]
      _ = Aᴴ * ((1 - P) * B) := by simp only [Matrix.mul_assoc]
  rw [hmat]

private lemma list_reverse_prod_conjTranspose {n : Type} [Fintype n] [DecidableEq n]
    (l : List (Matrix n n ℂ)) (hl : ∀ M ∈ l, Mᴴ = M) :
    l.reverse.prodᴴ = l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : aᴴ = a := hl a (by simp)
    have ht : ∀ M ∈ t, Mᴴ = M := fun M hM => hl M (by simp [hM])
    rw [List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      conjTranspose_mul, ha, ih ht, List.prod_cons]

private lemma packing_from_factor {n : Type} [Fintype n] [DecidableEq n] {L : ℕ} (ω S : Matrix n n ℂ)
    (hS : S * Sᴴ = ω) (htr : ω.trace.re ≤ 1) (P : Fin L → Matrix n n ℂ)
    (hP : ∀ i, IsStarProjection (P i)) :
    ω.trace.re - ((List.ofFn P).reverse.prod * ω * (List.ofFn P).prod).trace.re ≤
      2 * Real.sqrt (∑ i, ((1 - P i) * ω).trace.re) := by
  have hω_tr : ω.trace.re = hsSq S := by
    unfold hsSq
    rw [← hS, Matrix.trace_mul_comm]
  let v : ∀ m : ℕ, m ≤ L → Matrix n n ℂ := fun m _ =>
    (List.ofFn (fun i : Fin m => P ⟨i.1, by omega⟩)).reverse.prod * S
  let v' : ℕ → Matrix n n ℂ :=
    Nat.rec S (fun k acc => if hk : k < L then P ⟨k, hk⟩ * acc else acc)
  have hv'_eq : ∀ m (hm : m ≤ L), v' m = v m hm := by
    intro m
    induction m with
    | zero =>
      intro hm
      simp [v', v]
    | succ k ih =>
      intro hm
      have hk : k < L := by omega
      have hsub : v' (k + 1) = P ⟨k, hk⟩ * v' k := by
        simp [v', hk]
      rw [hsub, ih (Nat.le_of_lt hk)]
      dsimp [v]
      have hlist : List.ofFn (fun i : Fin (k + 1) => P ⟨i.1, by omega⟩) =
          (List.ofFn (fun i : Fin k => P ⟨i.1, by omega⟩)).concat (P ⟨k, hk⟩) := by
        rw [List.ofFn_succ']
        rfl
      rw [hlist, List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.prod_cons, Matrix.mul_assoc]
  have hvL : v' L = (List.ofFn P).reverse.prod * S := by
    rw [hv'_eq L le_rfl]
  have hQ_conj : ((List.ofFn P).reverse.prod)ᴴ = (List.ofFn P).prod := by
    apply list_reverse_prod_conjTranspose
    intro M hM
    rw [List.mem_ofFn] at hM
    rcases hM with ⟨i, rfl⟩
    exact (hP i).isSelfAdjoint
  have hQωQ_tr : ((List.ofFn P).reverse.prod * ω * (List.ofFn P).prod).trace.re = hsSq (v' L) := by
    unfold hsSq
    rw [hvL, ← hS]
    calc (((List.ofFn P).reverse.prod * (S * Sᴴ) * (List.ofFn P).prod).trace).re
        = ((((List.ofFn P).reverse.prod * S) * (Sᴴ * (List.ofFn P).prod)).trace).re := by
          simp only [Matrix.mul_assoc]
      _ = (((Sᴴ * (List.ofFn P).prod) * ((List.ofFn P).reverse.prod * S)).trace).re := by
          rw [Matrix.trace_mul_comm]
      _ = (((((List.ofFn P).reverse.prod * S)ᴴ) * ((List.ofFn P).reverse.prod * S)).trace).re := by
          conv_rhs => rw [conjTranspose_mul, hQ_conj]
  let w : Fin L → Matrix n n ℂ := fun k => (1 - P k) * v' k.1
  have htele : ∀ m, m ≤ L →
      S - v' m = ∑ k : Fin L, if k.1 < m then w k else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [v']
    | succ k ih =>
      intro hm
      have hk : k < L := by omega
      have ih' := ih (Nat.le_of_lt hk)
      have hv_step : v' (k + 1) = P ⟨k, hk⟩ * v' k := by simp [v', hk]
      have hdiff_step : v' k - v' (k + 1) = w ⟨k, hk⟩ := by
        rw [hv_step]
        dsimp [w]
        rw [sub_mul, one_mul]
      have hsum_step : (∑ j : Fin L, if j.1 < k + 1 then w j else 0) =
          (∑ j : Fin L, if j.1 < k then w j else 0) + w ⟨k, hk⟩ := by
        have hsplit : ∀ j : Fin L,
            (if j.1 < k + 1 then w j else 0) =
              (if j.1 < k then w j else 0) + (if j = ⟨k, hk⟩ then w j else 0) := by
          intro j
          by_cases hj1 : j.1 < k
          · have hne : j ≠ ⟨k, hk⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hj1
            have hj2 : j.1 < k + 1 := Nat.lt_succ_of_lt hj1
            simp [hj1, hj2, hne]
          · by_cases hj_eq : j = ⟨k, hk⟩
            · subst hj_eq; simp
            · have hj_ge : k < j.1 := by
                rcases Fin.ext_iff.not.mp hj_eq with hne
                exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt hj1) (Ne.symm hne)
              have hnot : ¬ j.1 < k + 1 := by omega
              simp [hj1, hnot, hj_eq]
        simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      calc S - v' (k + 1) = (S - v' k) + (v' k - v' (k + 1)) := by abel
        _ = (∑ j : Fin L, if j.1 < k then w j else 0) + w ⟨k, hk⟩ := by rw [ih', hdiff_step]
        _ = ∑ j : Fin L, if j.1 < k + 1 then w j else 0 := hsum_step.symm
  have hpyth_tele : ∀ m, m ≤ L →
      hsSq S - hsSq (v' m) = ∑ k : Fin L, if k.1 < m then hsSq (w k) else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [v']
    | succ k ih =>
      intro hm
      have hk : k < L := by omega
      have ih' := ih (Nat.le_of_lt hk)
      have hv_step : v' (k + 1) = P ⟨k, hk⟩ * v' k := by simp [v', hk]
      have hpy : hsSq (v' k) = hsSq (v' (k + 1)) + hsSq (w ⟨k, hk⟩) := by
        rw [hv_step]
        exact hsSq_add_pythag (P ⟨k, hk⟩) (v' k) (hP ⟨k, hk⟩)
      have hsum_step : (∑ j : Fin L, if j.1 < k + 1 then hsSq (w j) else 0) =
          (∑ j : Fin L, if j.1 < k then hsSq (w j) else 0) + hsSq (w ⟨k, hk⟩) := by
        have hsplit : ∀ j : Fin L,
            (if j.1 < k + 1 then hsSq (w j) else 0) =
              (if j.1 < k then hsSq (w j) else 0) + (if j = ⟨k, hk⟩ then hsSq (w j) else 0) := by
          intro j
          by_cases hj1 : j.1 < k
          · have hne : j ≠ ⟨k, hk⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hj1
            simp [hj1, Nat.lt_succ_of_lt hj1, hne]
          · by_cases hj_eq : j = ⟨k, hk⟩
            · subst hj_eq; simp
            · have hnot : ¬ j.1 < k + 1 := by
                have hne : j.1 ≠ k := fun h => hj_eq (Fin.ext h)
                omega
              simp [hj1, hnot, hj_eq]
        simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith [ih', hpy, hsum_step]
  have hS_sub_vL : S - v' L = ∑ k : Fin L, w k := by
    have h := htele L le_rfl
    refine h.trans (Finset.sum_congr rfl fun k _ => if_pos k.2)
  have hD_eq : hsSq S - hsSq (v' L) = ∑ k : Fin L, hsSq (w k) := by
    have h := hpyth_tele L le_rfl
    refine h.trans (Finset.sum_congr rfl fun k _ => if_pos k.2)
  have hErr_eq : ∀ i : Fin L, ((1 - P i) * ω).trace.re = hsSq ((1 - P i) * S) := by
    intro i
    have h1Psa : (1 - P i)ᴴ = 1 - P i := (hP i).one_sub.isSelfAdjoint
    have h1Pidem : (1 - P i) * (1 - P i) = 1 - P i := (hP i).one_sub.isIdempotentElem
    unfold hsSq
    rw [← hS]
    have hm1 : ((1 - P i) * (S * Sᴴ)).trace = ((1 - P i) * (((1 - P i) * S) * Sᴴ)).trace := by
      congr 1
      calc (1 - P i) * (S * Sᴴ) = ((1 - P i) * (1 - P i)) * (S * Sᴴ) := by nth_rw 1 [← h1Pidem]
        _ = (1 - P i) * (((1 - P i) * S) * Sᴴ) := by simp only [Matrix.mul_assoc]
    have hm2 : ((1 - P i) * (((1 - P i) * S) * Sᴴ)).trace =
        ((((1 - P i) * S) * Sᴴ) * (1 - P i)).trace :=
      Matrix.trace_mul_comm _ _
    have hm3 : ((((1 - P i) * S) * Sᴴ) * (1 - P i)).trace =
        ((Sᴴ * (1 - P i)) * ((1 - P i) * S)).trace := by
      rw [Matrix.mul_assoc]
      exact Matrix.trace_mul_comm _ _
    have hm4 : (Sᴴ * (1 - P i)) * ((1 - P i) * S) = ((1 - P i) * S)ᴴ * ((1 - P i) * S) := by
      rw [conjTranspose_mul, h1Psa]
    rw [hm1, hm2, hm3, hm4]
  set D : ℝ := hsSq S - hsSq (v' L)
  set E : ℝ := ∑ k : Fin L, hsSq ((1 - P k) * S)
  have hD0 : 0 ≤ D := by
    rw [hD_eq]
    exact Finset.sum_nonneg fun k _ => hsSq_nonneg (w k)
  have hD1 : D ≤ 1 := by
    have hv_nonneg : 0 ≤ hsSq (v' L) := hsSq_nonneg (v' L)
    linarith [hω_tr, htr]
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun k _ => hsSq_nonneg ((1 - P k) * S)
  set T : ℝ := ∑ k : Fin L, hsRe S (w k)
  have hT_eq : T = hsSq S - hsRe S (v' L) := by
    dsimp [T]
    rw [← hsRe_sum_right Finset.univ S w, ← hS_sub_vL, hsRe_sub_right, hsRe_self]
  have hD_le_2T : D ≤ 2 * T := by
    have hcs : hsRe S (v' L) ≤ Real.sqrt (hsSq S) * Real.sqrt (hsSq (v' L)) :=
      hsRe_le_sqrt_mul S (v' L)
    have hS0 : 0 ≤ hsSq S := hsSq_nonneg S
    have hv0 : 0 ≤ hsSq (v' L) := hsSq_nonneg (v' L)
    have hsqrt_le : Real.sqrt (hsSq (v' L)) ≤ Real.sqrt (hsSq S) := by
      exact Real.sqrt_le_sqrt (by linarith [hD0])
    have hD_fact : D = (Real.sqrt (hsSq S) + Real.sqrt (hsSq (v' L))) *
        (Real.sqrt (hsSq S) - Real.sqrt (hsSq (v' L))) := by
      have h1 : Real.sqrt (hsSq S) * Real.sqrt (hsSq S) = hsSq S := Real.mul_self_sqrt hS0
      have h2 : Real.sqrt (hsSq (v' L)) * Real.sqrt (hsSq (v' L)) = hsSq (v' L) :=
        Real.mul_self_sqrt hv0
      dsimp [D]; linarith
    have h2S : D ≤ 2 * Real.sqrt (hsSq S) * (Real.sqrt (hsSq S) - Real.sqrt (hsSq (v' L))) := by
      rw [hD_fact]
      exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hsqrt_le)
    have hS_sq : Real.sqrt (hsSq S) * Real.sqrt (hsSq S) = hsSq S := Real.mul_self_sqrt hS0
    linarith [hT_eq, hcs, h2S, hS_sq]
  have hT_le : T ≤ ∑ k : Fin L, Real.sqrt (hsSq ((1 - P k) * S)) * Real.sqrt (hsSq (w k)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    calc hsRe S (w k) = hsRe S ((1 - P k) * v' k.1) := rfl
      _ = hsRe ((1 - P k) * S) (w k) := hsRe_one_sub_left (P k) S (v' k.1) (hP k)
      _ ≤ Real.sqrt (hsSq ((1 - P k) * S)) * Real.sqrt (hsSq (w k)) :=
          hsRe_le_sqrt_mul ((1 - P k) * S) (w k)
  have hT_sq : T ^ 2 ≤ E * D := by
    have hT0 : 0 ≤ T := by linarith [hD0, hD_le_2T]
    have hcs_sum : (∑ k : Fin L, Real.sqrt (hsSq ((1 - P k) * S)) * Real.sqrt (hsSq (w k))) ^ 2 ≤
        (∑ k : Fin L, (Real.sqrt (hsSq ((1 - P k) * S))) ^ 2) *
          (∑ k : Fin L, (Real.sqrt (hsSq (w k))) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hE' : (∑ k : Fin L, (Real.sqrt (hsSq ((1 - P k) * S))) ^ 2) = E := by
      refine Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hsSq_nonneg _)
    have hD' : (∑ k : Fin L, (Real.sqrt (hsSq (w k))) ^ 2) = D := by
      rw [hD_eq]
      refine Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hsSq_nonneg _)
    rw [hE', hD'] at hcs_sum
    have hT_sq1 : T ^ 2 ≤
        (∑ k : Fin L, Real.sqrt (hsSq ((1 - P k) * S)) * Real.sqrt (hsSq (w k))) ^ 2 := by
      nlinarith
    exact hT_sq1.trans hcs_sum
  have hD_sq_le : D ^ 2 ≤ 4 * E * D := by
    calc D ^ 2 ≤ (2 * T) ^ 2 := pow_le_pow_left₀ hD0 hD_le_2T 2
      _ = 4 * T ^ 2 := by ring
      _ ≤ 4 * (E * D) := by linarith
      _ = 4 * E * D := by ring
  have hD_le_4E : D ≤ 4 * E := by
    rcases eq_or_lt_of_le hD0 with h0 | hpos
    · rw [← h0]; exact mul_nonneg (by norm_num) hE0
    · by_contra hlt
      have hgt : 4 * E < D := lt_of_not_ge hlt
      have hmul : (4 * E) * D < D * D := mul_lt_mul_of_pos_right hgt hpos
      linarith [hD_sq_le, show D * D = D ^ 2 by ring]
  have hgoal_sq : D ^ 2 ≤ (2 * Real.sqrt E) ^ 2 := by
    calc D ^ 2 = D * D := by ring
      _ ≤ 1 * (4 * E) := mul_le_mul hD1 hD_le_4E hD0 (by norm_num)
      _ = 4 * (Real.sqrt E) ^ 2 := by rw [Real.sq_sqrt hE0]; ring
      _ = (2 * Real.sqrt E) ^ 2 := by ring
  have hgoal : D ≤ 2 * Real.sqrt E := by
    have hsqrt0 : 0 ≤ 2 * Real.sqrt E := mul_nonneg zero_le_two (Real.sqrt_nonneg E)
    nlinarith [hgoal_sq]
  rw [hω_tr, hQωQ_tr]
  change D ≤ _
  have hsum_err : ∑ i : Fin L, ((1 - P i) * ω).trace.re = E := by
    refine Finset.sum_congr rfl fun i _ => hErr_eq i
  rwa [hsum_err]

theorem solution {n : Type} [Fintype n] [DecidableEq n] {L : ℕ} (ω : Matrix n n ℂ)
    (hω : ω.PosSemidef) (htr : ω.trace.re ≤ 1) (P : Fin L → Matrix n n ℂ)
    (hP : ∀ i, IsStarProjection (P i)) :
    ω.trace.re - ((List.ofFn P).reverse.prod * ω * (List.ofFn P).prod).trace.re ≤
      2 * Real.sqrt (∑ i, ((1 - P i) * ω).trace.re) := by
  let U : Matrix n n ℂ := hω.isHermitian.eigenvectorUnitary
  let ev : n → ℝ := hω.isHermitian.eigenvalues
  let Dhalf : Matrix n n ℂ := diagonal (fun i => ((Real.sqrt (ev i) : ℝ) : ℂ))
  let S : Matrix n n ℂ := U * Dhalf
  have hS : S * Sᴴ = ω := by
    have hDhalf_sa : Dhalfᴴ = Dhalf := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Dhalf]
      · simp [Dhalf, hij, Ne.symm hij]
    have hDD : Dhalf * Dhalf = diagonal (fun i => ((ev i : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]
      refine congrArg diagonal (funext fun i => ?_)
      have hsq : Real.sqrt (ev i) * Real.sqrt (ev i) = ev i :=
        Real.mul_self_sqrt (hω.eigenvalues_nonneg i)
      exact_mod_cast hsq
    calc S * Sᴴ = (U * Dhalf) * (Dhalfᴴ * Uᴴ) := by simp [S, conjTranspose_mul]
      _ = U * (Dhalf * Dhalf) * Uᴴ := by rw [hDhalf_sa]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (RCLike.ofReal ∘ ev) * star (U : Matrix n n ℂ) := by
        rw [hDD]; rfl
      _ = Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hω.isHermitian.eigenvectorUnitary
          (diagonal (RCLike.ofReal ∘ ev)) := by rfl
      _ = ω := hω.isHermitian.spectral_theorem.symm
  exact packing_from_factor ω S hS htr P hP
