-- Prove2me | solution 1 for FourWayStream.ARHM.Supplement.hidden_matching_as_regression
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:15:46.160939+00:00
-- url     : https://prove2.me/submissions/0c6747c4-22dd-4631-8b0d-11b1b29ca2de

import Mathlib
import Definitions.hex_ee.hex_2c.Def_FourWayStream_ARHM_Stream
import Definitions.hex_d4.hex_42.Def_FourWayStream_ARHM_Supplement_Regression

set_option autoImplicit false
open Classical

open FourWayStream.ARHM FourWayStream.ARHM.Supplement
open QAlgorithms
open scoped Matrix

namespace P2M_27c5a270

lemma pinv_eq_of_inv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (B : Matrix α β ℝ) (X : Matrix β α ℝ) (h1 : B * X = 1) (h2 : X * B = 1) : pinv B = X := by
  have hX : IsPseudoinverse B X := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1, Matrix.one_mul]
    · rw [h2, Matrix.one_mul]
    · rw [h1, Matrix.transpose_one]
    · rw [h2, Matrix.transpose_one]
  have hex : ∃ X, IsPseudoinverse B X := ⟨X, hX⟩
  unfold pinv
  rw [dif_pos hex]
  have hZ := hex.choose_spec
  calc hex.choose = (X * B) * hex.choose * (B * X) := by
        rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    _ = X * (B * hex.choose * B) * X := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hZ.1, h2, Matrix.one_mul]

lemma sum_sq_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (hA : Aᵀ * A = 1) (x : n → ℝ) : ∑ i, (A.mulVec x i) ^ 2 = ∑ j, x j ^ 2 := by
  have h : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hA,
      Matrix.one_mulVec]
  simpa [dotProduct, sq] using h

variable {N : ℕ}

lemma ori_spec {M : Finset (Sym2 (Fin N))} (hM : IsPerfectMatching M)
    {ori : Sym2 (Fin N) → Fin N × Fin N} (hori : IsOrientation ori) {e : Sym2 (Fin N)}
    (he : e ∈ M) : s((ori e).1, (ori e).2) = e ∧ (ori e).1 ≠ (ori e).2 := by
  have hnd := hM.1 e he
  have h := hori e hnd
  refine ⟨h, fun heq => hnd ?_⟩
  rw [← h, Sym2.mk_isDiag_iff]
  exact heq

lemma mem_of_rowSet {M : Finset (Sym2 (Fin N))} (p : rowSet M) : p.1.1 ∈ M :=
  (Finset.mem_filter.mp p.2).2

lemma eq_of_mem {M : Finset (Sym2 (Fin N))} (hM : IsPerfectMatching M) {v : Fin N}
    {e e' : Sym2 (Fin N)} (he : e ∈ M) (hv : v ∈ e) (he' : e' ∈ M) (hv' : v ∈ e') : e = e' :=
  (hM.2 v).unique ⟨he, hv⟩ ⟨he', hv'⟩

lemma card_rowSet {M : Finset (Sym2 (Fin N))} (hM : IsPerfectMatching M) :
    (rowSet M).card = N := by
  have h1 : rowSet M = M ×ˢ (Finset.univ : Finset Bool) := by
    ext ⟨e, b⟩; simp [rowSet]
  have h2 : M.card * 2 = N := by
    have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (r := fun (e : Sym2 (Fin N)) (v : Fin N) => v ∈ e) (s := M) (t := Finset.univ)
    have hl : ∀ e ∈ M, (Finset.univ.bipartiteAbove
        (fun (e : Sym2 (Fin N)) (v : Fin N) => v ∈ e) e).card = 2 := by
      intro e he
      have : Finset.univ.bipartiteAbove (fun (e : Sym2 (Fin N)) (v : Fin N) => v ∈ e) e =
          e.toFinset := by
        ext v; simp [Finset.mem_bipartiteAbove]
      rw [this, Sym2.card_toFinset_of_not_isDiag e (hM.1 e he)]
    have hr : ∀ v : Fin N, (M.bipartiteBelow
        (fun (e : Sym2 (Fin N)) (v : Fin N) => v ∈ e) v).card = 1 := by
      intro v
      obtain ⟨e, ⟨he, hve⟩, huniq⟩ := hM.2 v
      rw [Finset.card_eq_one]
      refine ⟨e, ?_⟩
      ext e'
      simp only [Finset.mem_bipartiteBelow, Finset.mem_singleton]
      exact ⟨fun h => huniq e' h, fun h => h ▸ ⟨he, hve⟩⟩
    rw [Finset.sum_congr rfl hl, Finset.sum_congr rfl (fun v _ => hr v)] at key
    simpa [mul_comm] using key
  rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_bool, h2]

lemma U_apply (M : Finset (Sym2 (Fin N))) (ori : Sym2 (Fin N) → Fin N × Fin N) (p : rowSet M)
    (j : Fin N) :
    hmU M ori p j = (if j = (ori p.1.1).1 then 1 / Real.sqrt 2 else 0) +
      (if j = (ori p.1.1).2 then (if p.1.2 then -1 else 1) / Real.sqrt 2 else 0) := rfl

lemma sum_U_mul (M : Finset (Sym2 (Fin N))) (ori : Sym2 (Fin N) → Fin N × Fin N) (p : rowSet M)
    (w : Fin N → ℝ) :
    ∑ j, hmU M ori p j * w j = 1 / Real.sqrt 2 * w (ori p.1.1).1 +
      (if p.1.2 then -1 else 1) / Real.sqrt 2 * w (ori p.1.1).2 := by
  simp only [U_apply, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

lemma U_ne_zero_iff {M : Finset (Sym2 (Fin N))} (hM : IsPerfectMatching M)
    {ori : Sym2 (Fin N) → Fin N × Fin N} (hori : IsOrientation ori) (p : rowSet M) (j : Fin N) :
    hmU M ori p j ≠ 0 ↔ (j = (ori p.1.1).1 ∨ j = (ori p.1.1).2) := by
  have huv := (ori_spec hM hori (mem_of_rowSet p)).2
  rw [U_apply]
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  by_cases h1 : j = (ori p.1.1).1
  · have h2 : ¬ j = (ori p.1.1).2 := fun h => huv (h1 ▸ h)
    rw [if_pos h1, if_neg h2, add_zero]
    simp only [h1, true_or, iff_true]
    positivity
  · by_cases h2 : j = (ori p.1.1).2
    · rw [if_neg h1, if_pos h2, zero_add]
      simp only [h2, or_true, iff_true]
      split_ifs
      · have : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
        intro h; rw [neg_div] at h; linarith
      · positivity
    · rw [if_neg h1, if_neg h2, add_zero]
      simp [h1, h2]

lemma U_abs {M : Finset (Sym2 (Fin N))} (hM : IsPerfectMatching M)
    {ori : Sym2 (Fin N) → Fin N × Fin N} (hori : IsOrientation ori) (p : rowSet M) (j : Fin N)
    (h : hmU M ori p j ≠ 0) : |hmU M ori p j| = 1 / Real.sqrt 2 := by
  have huv := (ori_spec hM hori (mem_of_rowSet p)).2
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  rw [U_apply] at h ⊢
  by_cases h1 : j = (ori p.1.1).1
  · have h2 : ¬ j = (ori p.1.1).2 := fun h => huv (h1 ▸ h)
    rw [if_pos h1, if_neg h2, add_zero, abs_of_pos (by positivity)]
  · by_cases h2 : j = (ori p.1.1).2
    · rw [if_neg h1, if_pos h2, zero_add]
      split_ifs
      · rw [abs_div, abs_neg, abs_one, abs_of_pos hs]
      · rw [abs_of_pos (by positivity)]
    · rw [if_neg h1, if_neg h2, add_zero] at h
      exact absurd rfl h

lemma row_card {M : Finset (Sym2 (Fin N))} (hM : IsPerfectMatching M)
    {ori : Sym2 (Fin N) → Fin N × Fin N} (hori : IsOrientation ori) (p : rowSet M) :
    (Finset.univ.filter (fun j => hmU M ori p j ≠ 0)).card = 2 := by
  have huv := (ori_spec hM hori (mem_of_rowSet p)).2
  have : Finset.univ.filter (fun j => hmU M ori p j ≠ 0) = {(ori p.1.1).1, (ori p.1.1).2} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact U_ne_zero_iff hM hori p j
  rw [this, Finset.card_pair huv]

lemma col_card {M : Finset (Sym2 (Fin N))} (hM : IsPerfectMatching M)
    {ori : Sym2 (Fin N) → Fin N × Fin N} (hori : IsOrientation ori) (j : Fin N) :
    (Finset.univ.filter (fun p : rowSet M => hmU M ori p j ≠ 0)).card = 2 := by
  obtain ⟨e, ⟨he, hje⟩, huniq⟩ := hM.2 j
  have h0 : (e, false) ∈ rowSet M := by simp [rowSet, he]
  have h1 : (e, true) ∈ rowSet M := by simp [rowSet, he]
  have : Finset.univ.filter (fun p : rowSet M => hmU M ori p j ≠ 0) =
      {⟨(e, false), h0⟩, ⟨(e, true), h1⟩} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [U_ne_zero_iff hM hori p j]
    have hp := ori_spec hM hori (mem_of_rowSet p)
    have hiff : (j = (ori p.1.1).1 ∨ j = (ori p.1.1).2) ↔ j ∈ p.1.1 := by
      rw [← Sym2.mem_iff, hp.1]
    rw [hiff]
    constructor
    · intro hj
      have := huniq p.1.1 ⟨mem_of_rowSet p, hj⟩
      obtain ⟨⟨e', b⟩, hp'⟩ := p
      simp only at this
      subst this
      cases b
      · left; rfl
      · right; rfl
    · rintro (h | h) <;> (rw [h]; exact hje)
  rw [this, Finset.card_pair (by simp)]

lemma U_mul_Ut {M : Finset (Sym2 (Fin N))} (hM : IsPerfectMatching M)
    {ori : Sym2 (Fin N) → Fin N × Fin N} (hori : IsOrientation ori) :
    hmU M ori * (hmU M ori)ᵀ = 1 := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  have hp := ori_spec hM hori (mem_of_rowSet p)
  have hq := ori_spec hM hori (mem_of_rowSet q)
  rw [sum_U_mul M ori p (fun j => hmU M ori q j)]
  rw [U_apply, U_apply, Matrix.one_apply]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  by_cases he : p.1.1 = q.1.1
  · have hu : (ori q.1.1).1 = (ori p.1.1).1 := by rw [he]
    have hv : (ori q.1.1).2 = (ori p.1.1).2 := by rw [he]
    rw [hu, hv, if_pos rfl, if_neg hp.2, if_neg (Ne.symm hp.2), if_pos rfl]
    obtain ⟨⟨e, b⟩, hp'⟩ := p
    obtain ⟨⟨e', b'⟩, hq'⟩ := q
    simp only at he
    subst he
    cases b <;> cases b' <;> simp <;> field_simp <;> linarith
  · have hpq : p ≠ q := fun h => he (h ▸ rfl)
    rw [if_neg hpq]
    have hnotq : ∀ w, w ∈ p.1.1 → w ≠ (ori q.1.1).1 ∧ w ≠ (ori q.1.1).2 := by
      intro w hw
      have hq1 := Sym2.mem_mk_left (ori q.1.1).1 (ori q.1.1).2
      have hq2 := Sym2.mem_mk_right (ori q.1.1).1 (ori q.1.1).2
      rw [hq.1] at hq1 hq2
      constructor
      · intro h; apply he; exact eq_of_mem hM (mem_of_rowSet p) hw (mem_of_rowSet q) (h ▸ hq1)
      · intro h; apply he; exact eq_of_mem hM (mem_of_rowSet p) hw (mem_of_rowSet q) (h ▸ hq2)
    have hp1 := Sym2.mem_mk_left (ori p.1.1).1 (ori p.1.1).2
    have hp2 := Sym2.mem_mk_right (ori p.1.1).1 (ori p.1.1).2
    rw [hp.1] at hp1 hp2
    rw [if_neg (hnotq _ hp1).1, if_neg (hnotq _ hp1).2, if_neg (hnotq _ hp2).1,
      if_neg (hnotq _ hp2).2]
    simp

lemma flat_norm (hN : 0 < N) (x : Fin N → Bool) : ∑ j, flatVec x j ^ 2 = 1 := by
  have hsN : Real.sqrt N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hterm : ∀ j, flatVec x j ^ 2 = 1 / N := by
    intro j
    simp only [flatVec, div_pow, hsN]
    split_ifs <;> norm_num
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma U_mulVec_flat {M : Finset (Sym2 (Fin N))} (hM : IsPerfectMatching M)
    {ori : Sym2 (Fin N) → Fin N × Fin N} (hori : IsOrientation ori) (hN : 0 < N)
    (x : Fin N → Bool) (p : rowSet M) :
    ((hmU M ori).mulVec (flatVec x) p) ^ 2 =
      2 / (N : ℝ) * (if p.1.2 = edgeParity x p.1.1 then 1 else 0) := by
  have hp := ori_spec hM hori (mem_of_rowSet p)
  have hep : edgeParity x p.1.1 = xor (x (ori p.1.1).1) (x (ori p.1.1).2) := by
    have : edgeParity x s((ori p.1.1).1, (ori p.1.1).2) =
        xor (x (ori p.1.1).1) (x (ori p.1.1).2) := rfl
    rwa [hp.1] at this
  rw [hep]
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_U_mul M ori p]
  simp only [flatVec]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsN : Real.sqrt N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  have hs2' : Real.sqrt 2 ≠ 0 := by positivity
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hsN' : Real.sqrt N ≠ 0 := by
    rw [Real.sqrt_ne_zero']; exact_mod_cast hN
  have key : ∀ α β γ : ℝ, (1 / Real.sqrt 2 * (α / Real.sqrt N) +
      β / Real.sqrt 2 * (γ / Real.sqrt N)) ^ 2 = (α + β * γ) ^ 2 / (2 * N) := by
    intro α β γ
    rw [show 1 / Real.sqrt 2 * (α / Real.sqrt N) + β / Real.sqrt 2 * (γ / Real.sqrt N) =
      (α + β * γ) / (Real.sqrt 2 * Real.sqrt N) by field_simp]
    rw [div_pow, mul_pow, hs2, hsN]
  rw [key]
  generalize x (ori p.1.1).1 = a
  generalize x (ori p.1.1).2 = c
  generalize p.1.2 = b
  cases a <;> cases b <;> cases c <;> norm_num <;> field_simp <;> ring

end P2M_27c5a270

open P2M_27c5a270 in
theorem solution (N : ℕ) (hN : Even N)
    (F : Fin (N - 1) → Finset (Sym2 (Fin N))) (hF : IsOneFactorization F)
    (ori : Sym2 (Fin N) → Fin N × Fin N) (hori : IsOrientation ori) (k : Fin (N - 1)) :
    (hmB F ori k * (hmB F ori k)ᵀ = 1 ∧ (hmB F ori k)ᵀ * hmB F ori k = 1) ∧
    (∀ β : rowSet (F k) → ℝ, ∑ j, ((hmB F ori k).mulVec β j) ^ 2 = ∑ p, β p ^ 2) ∧
    (∀ j : Fin N, (Finset.univ.filter (fun p => hmB F ori k j p ≠ 0)).card = 2) ∧
    (∀ p : rowSet (F k), (Finset.univ.filter (fun j => hmB F ori k j p ≠ 0)).card = 2) ∧
    (∀ j p, hmB F ori k j p ≠ 0 → |hmB F ori k j p| = 1 / Real.sqrt 2) ∧
    ∀ x : Fin N → Bool,
      (pinv (hmB F ori k)).mulVec (flatVec x) = (hmU (F k) ori).mulVec (flatVec x) ∧
      ∑ p, ((pinv (hmB F ori k)).mulVec (flatVec x) p) ^ 2 = 1 ∧
      ∀ p : rowSet (F k), lsProb (hmB F ori k) (flatVec x) p =
        2 / (N : ℝ) * (if p.1.2 = edgeParity x p.1.1 then 1 else 0) := by
  have hM := hF.1 k
  have hN0 : 0 < N := by have := k.2; omega
  have hBdef : hmB F ori k = (hmU (F k) ori)ᵀ := rfl
  have hC1 : (hmB F ori k)ᵀ * hmB F ori k = 1 := by
    rw [hBdef, Matrix.transpose_transpose]; exact U_mul_Ut hM hori
  have hcard : Fintype.card (rowSet (F k)) = Fintype.card (Fin N) := by
    rw [Fintype.card_coe, Fintype.card_fin, card_rowSet hM]
  have hC2 : hmB F ori k * (hmB F ori k)ᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hcard).mp hC1
  have hpinv : pinv (hmB F ori k) = hmU (F k) ori := by
    rw [pinv_eq_of_inv (hmB F ori k) (hmB F ori k)ᵀ hC2 hC1, hBdef, Matrix.transpose_transpose]
  have hUtU : (hmU (F k) ori)ᵀ * hmU (F k) ori = 1 := by
    have := hC2
    rw [hBdef, Matrix.transpose_transpose] at this
    exact this
  refine ⟨⟨hC2, hC1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro β
    exact sum_sq_mulVec _ hC1 β
  · intro j
    exact col_card hM hori j
  · intro p
    exact row_card hM hori p
  · intro j p h
    exact U_abs hM hori p j h
  · intro x
    rw [hpinv]
    refine ⟨rfl, ?_, ?_⟩
    · rw [sum_sq_mulVec _ hUtU, flat_norm hN0]
    · intro p
      unfold lsProb
      rw [hpinv, sum_sq_mulVec _ hUtU, flat_norm hN0, div_one]
      exact U_mulVec_flat hM hori hN0 x p
