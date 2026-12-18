-- Prove2me | solution 1 for WernerNondistill.corollary_6_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:54:57.87308+00:00
-- url     : https://prove2.me/submissions/648fa791-5e83-4a24-8e55-c87f808f2350

import Mathlib
import Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Theorems.hex_7b.hex_4e.Thm_WernerNondistill_theorem_6_1

open Matrix
open scoped ComplexOrder

namespace C63aux

open WernerNondistill WernerTwoCopy

lemma hcast (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `‖Π⁰X‖² = ‖X‖² − |Tr X|²/n`. -/
lemma frob_traceless {m : Type} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    frobSq (tracelessPart X) = frobSq X - ‖X.trace‖ ^ 2 / (Fintype.card m : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card m) with h0 | hpos
  · have hE : IsEmpty m := Fintype.card_eq_zero_iff.mp h0
    simp [frobSq, h0]
  apply Complex.ofReal_injective
  set n : ℂ := (Fintype.card m : ℂ) with hn
  have hn0 : n ≠ 0 := by rw [hn]; exact_mod_cast hpos.ne'
  set c : ℂ := X.trace / n with hc
  unfold frobSq tracelessPart
  push_cast
  simp only [← Complex.ofReal_pow, hcast, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  rw [← hn, ← hc]
  have e : ∀ i j : m, star (X i j - c * (if i = j then 1 else 0)) * (X i j - c * (if i = j then 1 else 0)) =
      star (X i j) * X i j - (if i = j then 1 else 0) * (star c * X i j + c * star (X i j) - star c * c) := by
    intro i j
    by_cases h : i = j
    · simp only [h, if_true, mul_one, star_sub, star_mul', star_one]; ring
    · simp only [h, if_false, mul_zero, sub_zero, star_zero, zero_mul]
  simp only [e, Finset.sum_sub_distrib]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← star_sum]
  have hT : ∑ i, X i i = X.trace := rfl
  rw [hT, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
  rw [hc, star_div₀]
  have hsn : star n = n := by rw [hn]; simp
  rw [hsn]
  field_simp
  ring

lemma trace_tr1 {U V : Type} [Fintype U] [Fintype V] (C : Matrix (U × V) (U × V) ℂ) :
    (tr1 C).trace = C.trace := by
  simp only [Matrix.trace, Matrix.diag, tr1]
  rw [Finset.sum_comm, Fintype.sum_prod_type]

lemma trace_tr2 {U V : Type} [Fintype U] [Fintype V] (C : Matrix (U × V) (U × V) ℂ) :
    (tr2 C).trace = C.trace := by
  simp only [Matrix.trace, Matrix.diag, tr2]
  rw [Fintype.sum_prod_type]

section sharp

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- `C = P ⊗ |v⟩⟨w|` with `P = |u0⟩⟨u0| + |u1⟩⟨u1|`, written as a product through `ℂ²`. -/
def Cex (u0 u1 : U) (v w : V) : Matrix (U × V) (U × V) ℂ :=
  (Matrix.of fun (x : U × V) (i : Fin 2) => if x = (![u0, u1] i, v) then (1 : ℂ) else 0) *
    (Matrix.of fun (i : Fin 2) (y : U × V) => if y = (![u0, u1] i, w) then (1 : ℂ) else 0)

lemma Cex_rank (u0 u1 : U) (v w : V) : (Cex u0 u1 v w).rank ≤ 2 :=
  (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))

lemma Cex_apply (u0 u1 : U) (v w : V) (x y : U × V) :
    Cex u0 u1 v w x y = (if x = (u0, v) ∧ y = (u0, w) then 1 else 0) +
      (if x = (u1, v) ∧ y = (u1, w) then 1 else 0) := by
  simp only [Cex, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, ite_zero_mul_ite_zero, one_mul]
  rfl

lemma Cex_tr1 (u0 u1 : U) (hu : u0 ≠ u1) (v w : V) :
    frobSq (tr1 (Cex u0 u1 v w)) = 4 := by
  have h : ∀ b b', tr1 (Cex u0 u1 v w) b b' = if b = v ∧ b' = w then 2 else 0 := by
    intro b b'
    simp only [tr1, Cex_apply]
    rw [Finset.sum_add_distrib]
    by_cases hb : b = v ∧ b' = w
    · obtain ⟨rfl, rfl⟩ := hb
      rw [if_pos ⟨rfl, rfl⟩]
      rw [Finset.sum_eq_single u0, Finset.sum_eq_single u1]
      · simp [Ne.symm hu]; norm_num
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hb]
      have z : ∀ a, ¬ ((a, b) = (u0, v) ∧ (a, b') = (u0, w)) ∧ ¬ ((a, b) = (u1, v) ∧ (a, b') = (u1, w)) := by
        intro a
        constructor
        · intro h; simp at h; exact hb ⟨h.1.2, h.2.2⟩
        · intro h; simp at h; exact hb ⟨h.1.2, h.2.2⟩
      rw [Finset.sum_eq_zero (fun a _ => if_neg (z a).1), Finset.sum_eq_zero (fun a _ => if_neg (z a).2),
        add_zero]
  unfold frobSq
  simp only [h]
  rw [Finset.sum_eq_single v, Finset.sum_eq_single w]
  · simp; norm_num
  · intro b' _ hb'; simp [hb']
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun b' _ => ?_
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Cex_tr2_ne (u0 u1 : U) (v w : V) (hvw : v ≠ w) : frobSq (tr2 (Cex u0 u1 v w)) = 0 := by
  have h : ∀ a a', tr2 (Cex u0 u1 v w) a a' = 0 := by
    intro a a'
    simp only [tr2, Cex_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    have z1 : ¬ ((a, b) = (u0, v) ∧ (a', b) = (u0, w)) := by
      intro h; simp at h; exact hvw (h.1.2.symm.trans h.2.2)
    have z2 : ¬ ((a, b) = (u1, v) ∧ (a', b) = (u1, w)) := by
      intro h; simp at h; exact hvw (h.1.2.symm.trans h.2.2)
    rw [if_neg z1, if_neg z2, add_zero]
  unfold frobSq; simp [h]

lemma Cex_tr2_eq (u0 u1 : U) (hu : u0 ≠ u1) (v : V) : frobSq (tr2 (Cex u0 u1 v v)) = 2 := by
  have h : ∀ a a', tr2 (Cex u0 u1 v v) a a' =
      (if a = u0 ∧ a' = u0 then 1 else 0) + (if a = u1 ∧ a' = u1 then 1 else 0) := by
    intro a a'
    simp only [tr2, Cex_apply]
    rw [Finset.sum_add_distrib, Finset.sum_eq_single v, Finset.sum_eq_single v]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold frobSq
  simp only [h]
  have e : ∀ a a' : U, ‖(if a = u0 ∧ a' = u0 then (1 : ℂ) else 0) + (if a = u1 ∧ a' = u1 then 1 else 0)‖ ^ 2 =
      (if a = u0 ∧ a' = u0 then 1 else 0) + (if a = u1 ∧ a' = u1 then 1 else 0) := by
    intro a a'
    by_cases h0 : a = u0 ∧ a' = u0
    · have h1 : ¬ (a = u1 ∧ a' = u1) := by intro h1; exact hu (h0.1.symm.trans h1.1)
      rw [if_pos h0, if_neg h1, if_pos h0, if_neg h1]; simp
    · by_cases h1 : a = u1 ∧ a' = u1
      · rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1]; simp
      · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]; simp
  simp only [e, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single u0, Finset.sum_eq_single u0, Finset.sum_eq_single u1, Finset.sum_eq_single u1]
  · simp
    norm_num
  all_goals first
    | (intro h; exact absurd (Finset.mem_univ _) h)
    | (intro b _ hb; simp [hb])
    | (intro b _ hb; refine Finset.sum_eq_zero fun b' _ => ?_; simp [hb])

lemma Cex_frob (u0 u1 : U) (hu : u0 ≠ u1) (v w : V) : frobSq (Cex u0 u1 v w) = 2 := by
  unfold frobSq
  simp only [Cex_apply]
  have hne : ((u0, v) : U × V) ≠ (u1, v) := by intro h; simp at h; exact hu h
  have e : ∀ x y : U × V, ‖(if x = (u0, v) ∧ y = (u0, w) then (1 : ℂ) else 0) +
      (if x = (u1, v) ∧ y = (u1, w) then 1 else 0)‖ ^ 2 =
      (if x = (u0, v) ∧ y = (u0, w) then 1 else 0) + (if x = (u1, v) ∧ y = (u1, w) then 1 else 0) := by
    intro x y
    by_cases h0 : x = (u0, v) ∧ y = (u0, w)
    · have h1 : ¬ (x = (u1, v) ∧ y = (u1, w)) := by intro h1; exact hne (h0.1.symm.trans h1.1)
      rw [if_pos h0, if_neg h1, if_pos h0, if_neg h1]; simp
    · by_cases h1 : x = (u1, v) ∧ y = (u1, w)
      · rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1]; simp
      · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]; simp
  simp only [e, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single (u0, v), Finset.sum_eq_single (u0, w), Finset.sum_eq_single (u1, v),
    Finset.sum_eq_single (u1, w)]
  · simp; norm_num
  all_goals first
    | (intro h; exact absurd (Finset.mem_univ _) h)
    | (intro b _ hb; simp [hb])
    | (intro b _ hb; refine Finset.sum_eq_zero fun b' _ => ?_; simp [hb])

lemma Cex_trace_ne (u0 u1 : U) (v w : V) (hvw : v ≠ w) : (Cex u0 u1 v w).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, Cex_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  have z1 : ¬ (x = (u0, v) ∧ x = (u0, w)) := by
    rintro ⟨h1, h2⟩; rw [h1] at h2; simp at h2; exact hvw h2
  have z2 : ¬ (x = (u1, v) ∧ x = (u1, w)) := by
    rintro ⟨h1, h2⟩; rw [h1] at h2; simp at h2; exact hvw h2
  rw [if_neg z1, if_neg z2, add_zero]

lemma Cex_trace_eq (u0 u1 : U) (hu : u0 ≠ u1) (v : V) : (Cex u0 u1 v v).trace = 2 := by
  simp only [Matrix.trace, Matrix.diag, Cex_apply, and_self]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp; norm_num

end sharp

end C63aux

open WernerNondistill WernerTwoCopy C63aux in
/-- **Corollary 6.3** (sharp traceless partial-trace inequality). -/
theorem solution {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] :
    (∀ C : Matrix (U × V) (U × V) ℂ, C.rank ≤ 2 →
      frobSq (tracelessPart (tr1 C)) + frobSq (tracelessPart (tr2 C)) ≤
        2 * frobSq C + (1 / 2 - 1 / (Fintype.card U : ℝ) - 1 / (Fintype.card V : ℝ)) *
          ‖C.trace‖ ^ 2) ∧
    (2 ≤ Fintype.card U → 2 ≤ Fintype.card V →
      (∀ a b : ℝ, a < 2 → ∃ C : Matrix (U × V) (U × V) ℂ, C.rank ≤ 2 ∧ C.trace = 0 ∧
        a * frobSq C + b * ‖C.trace‖ ^ 2 <
          frobSq (tracelessPart (tr1 C)) + frobSq (tracelessPart (tr2 C))) ∧
      (∀ b : ℝ, b < 1 / 2 - 1 / (Fintype.card U : ℝ) - 1 / (Fintype.card V : ℝ) →
        ∃ C : Matrix (U × V) (U × V) ℂ, C.rank ≤ 2 ∧
          2 * frobSq C + b * ‖C.trace‖ ^ 2 <
            frobSq (tracelessPart (tr1 C)) + frobSq (tracelessPart (tr2 C)))) := by
  refine ⟨fun C hC => ?_, fun hU hV => ?_⟩
  · have h61 := (WernerNondistill.theorem_6_1 (U := U) (V := V)).1 C hC
    rw [frob_traceless, frob_traceless, trace_tr1, trace_tr2]
    have e : (1 / 2 - 1 / (Fintype.card U : ℝ) - 1 / (Fintype.card V : ℝ)) * ‖C.trace‖ ^ 2 =
        1 / 2 * ‖C.trace‖ ^ 2 - ‖C.trace‖ ^ 2 / (Fintype.card U : ℝ) -
          ‖C.trace‖ ^ 2 / (Fintype.card V : ℝ) := by ring
    rw [e]; linarith
  · obtain ⟨u0, u1, hu⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card U)
    obtain ⟨v0, v1, hv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    refine ⟨fun a b ha => ⟨Cex u0 u1 v0 v1, Cex_rank _ _ _ _, Cex_trace_ne _ _ _ _ hv, ?_⟩,
      fun b hb => ⟨Cex u0 u1 v0 v0, Cex_rank _ _ _ _, ?_⟩⟩
    · rw [frob_traceless, frob_traceless, trace_tr1, trace_tr2, Cex_frob _ _ hu,
        Cex_trace_ne _ _ _ _ hv, Cex_tr1 _ _ hu, Cex_tr2_ne _ _ _ _ hv]
      simp; linarith
    · rw [frob_traceless, frob_traceless, trace_tr1, trace_tr2, Cex_frob _ _ hu,
        Cex_trace_eq _ _ hu, Cex_tr1 _ _ hu, Cex_tr2_eq _ _ hu]
      have h2 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [h2]
      have e : 1 / 2 - 1 / (Fintype.card U : ℝ) - 1 / (Fintype.card V : ℝ) =
          1 / 2 - 1 / (Fintype.card U : ℝ) - 1 / (Fintype.card V : ℝ) := rfl
      have hm : (0 : ℝ) < Fintype.card U := by exact_mod_cast (by omega : 0 < Fintype.card U)
      have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
      have k1 : (2 : ℝ) ^ 2 / (Fintype.card V : ℝ) = 4 * (1 / (Fintype.card V : ℝ)) := by ring
      have k2 : (2 : ℝ) ^ 2 / (Fintype.card U : ℝ) = 4 * (1 / (Fintype.card U : ℝ)) := by ring
      rw [k1, k2]
      nlinarith
