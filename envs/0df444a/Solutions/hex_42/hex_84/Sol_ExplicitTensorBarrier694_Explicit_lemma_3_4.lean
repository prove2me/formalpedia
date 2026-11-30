-- Prove2me | solution 1 for ExplicitTensorBarrier694.Explicit.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:42:31.191972+00:00
-- url     : https://prove2.me/submissions/f69dad0c-eb2c-43a5-9005-711074d8dcaf

import Mathlib
import Definitions.hex_3c.hex_53.Def_ExplicitTensorBarrier694_Explicit_Construction
import Theorems.hex_7e.hex_ec.Thm_ExplicitTensorBarrier694_Explicit_proposition_2_3
import Theorems.hex_48.hex_ba.Thm_ExplicitTensorBarrier694_Explicit_lemma_3_3
import Theorems.hex_a7.hex_95.Thm_ExplicitTensorBarrier694_Explicit_Found_borderRank_transform_le
import Theorems.hex_f7.hex_6f.Thm_ExplicitTensorBarrier694_Explicit_L34_selection
import Theorems.hex_18.hex_1f.Thm_ExplicitTensorBarrier694_Explicit_L34_block_rank

open ExplicitTensorBarrier694.Explicit

namespace L34Aux

/-- Rank plus nullity of the square Koszul matrix `M_f(t)`. -/
lemma rank_add_nullity {e : ℕ} (f : Fin (2 * e - 1) → Polynomial ℂ) (t : ℂ) :
    (polynomialKoszul f t).rank + polynomialNullity f t =
      Nat.choose (2 * e - 1) (e - 1) * e := by
  unfold polynomialNullity Matrix.rank
  rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin, Fintype.card_fin]

lemma choose_identity (e : ℕ) (he : 2 ≤ e) :
    e * Nat.choose (2 * e - 1) (e - 1) = (2 * e - 1) * Nat.choose (2 * e - 1 - 1) (e - 1) := by
  have h1 := Nat.add_one_mul_choose_eq (2 * e - 2) (e - 1)
  have h2 : 2 * e - 2 + 1 = 2 * e - 1 := by omega
  have h3 : e - 1 + 1 = e := by omega
  rw [h2, h3] at h1
  have h4 : Nat.choose (2 * e - 1) e = Nat.choose (2 * e - 1) (e - 1) := by
    rw [← Nat.choose_symm (by omega : e ≤ 2 * e - 1)]
    congr 1; omega
  rw [show 2 * e - 1 - 1 = 2 * e - 2 by omega, h1, h4, mul_comm]

lemma pow_two_injective (L : ℕ) : Function.Injective (fun j : Fin L => (2 : ℂ) ^ (j : ℕ)) := by
  intro j k h
  simp only at h
  have h' : ((2 ^ (j : ℕ) : ℕ) : ℂ) = ((2 ^ (k : ℕ) : ℕ) : ℂ) := by push_cast; exact h
  have := Nat.pow_right_injective (le_refl 2) (Nat.cast_injective h')
  exact Fin.ext this

/-- Final arithmetic. -/
lemma arith (e m i : ℕ) (hi : i < m) (he : 2 ≤ e) (hm : e ^ 2 ≤ m)
    (C C' R : ℕ) (hC' : 0 < C') (hid : (e : ℝ) * C = (2 * e - 1) * C')
    (hR : (e : ℝ) * C * ((m * e - i : ℕ) : ℝ) - (e : ℝ) * C * ((e : ℝ) ^ 2 - 1) ≤ R)
    (x : ℝ) (hx : (R : ℝ) / C' ≤ x) :
    (2 * (e : ℝ) - 1) * ((m : ℝ) * e - m - (e : ℝ) ^ 2) ≤ x := by
  have hC'r : (0 : ℝ) < C' := by exact_mod_cast hC'
  have hmi : i ≤ m * e := by nlinarith
  have hL : ((m * e - i : ℕ) : ℝ) = (m : ℝ) * e - i := by
    rw [Nat.cast_sub hmi]; push_cast; ring
  rw [hL, hid] at hR
  have h1 : (2 * (e : ℝ) - 1) * ((m : ℝ) * e - i - ((e : ℝ) ^ 2 - 1)) ≤ R / C' := by
    rw [le_div_iff₀ hC'r]; nlinarith
  have hi' : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
  have he' : (2 : ℝ) ≤ e := by exact_mod_cast he
  nlinarith

end L34Aux

theorem solution (e m : ℕ) (he : 2 ≤ e) (hm : e ^ 2 ≤ m)
    (W : Submodule ℂ (Fin (m * e ^ 2) → ℂ))
    (hW : Module.finrank ℂ W = m * (2 * e - 1)) :
    (2 * (e : ℤ) - 1) * ((m : ℤ) * (e : ℤ) - (m : ℤ) - (e : ℤ) ^ 2) ≤
      (borderRank (restrict (blockTensor e m) W) : ℤ) := by
  obtain ⟨i, hi, φ, hφW, hφF, hpd⟩ := L34.selection e m he hm W hW
  set f : Fin (2 * e - 1) → Polynomial ℂ := fun l => ∑ a : Fin (m * e ^ 2),
    if a.val / e ^ 2 = i then Polynomial.C (φ l a) * Polynomial.X ^ (a.val % e ^ 2) else 0
    with hf
  set S : Tensor (2 * e - 1) (m * e ^ 2) (m * e ^ 2) :=
    fun l b c => ∑ a, φ l a * blockTensor e m a b c with hS
  -- Step 1: S is a restriction of T|_W.
  have h1 : borderRank S ≤ borderRank (restrict (blockTensor e m) W) := by
    let bW := Module.finBasis ℂ W
    let P : Matrix (Fin (2 * e - 1)) (Fin (Module.finrank ℂ W)) ℂ :=
      fun l k => bW.repr ⟨φ l, hφW l⟩ k
    have key := Found.borderRank_transform_le (restrict (blockTensor e m) W) P
      (1 : Matrix (Fin (m * e ^ 2)) (Fin (m * e ^ 2)) ℂ) (1 : Matrix (Fin (m * e ^ 2)) (Fin (m * e ^ 2)) ℂ)
    convert key using 2
    funext l b c
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hrep := bW.sum_repr ⟨φ l, hφW l⟩
    have hcoe : φ l = ∑ k, P l k • (bW k : Fin (m * e ^ 2) → ℂ) := by
      have := congrArg (fun v : W => (v : Fin (m * e ^ 2) → ℂ)) hrep
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    simp only [hS, restrict, contract]
    conv_lhs => rw [hcoe]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
  -- Step 2: Proposition 2.3.
  have hpos : 0 < 2 * e - 1 := by omega
  have hNpos : 0 < m * e ^ 2 := Nat.mul_pos (by nlinarith) (by positivity)
  have h2 := (proposition_2_3 (2 * e - 1) (m * e ^ 2) (m * e ^ 2) (e - 1) hpos hNpos hNpos
    (by omega)).2 S
  -- Step 3: block triangular rank.
  have h3 := L34.block_rank e m he i hi φ hφF
  -- Step 4: Lemma 3.3.
  have h4 := lemma_3_3 e he f hpd (m * e - i) (fun j => (2 : ℂ) ^ (j : ℕ))
    (L34Aux.pow_two_injective _)
  rw [Fin.sum_univ_eq_sum_range (fun j => polynomialNullity f ((2 : ℂ) ^ j))] at h4
  -- Step 5: rank + nullity.
  have h5 : (∑ j ∈ Finset.range (m * e - i), (polynomialKoszul f ((2 : ℂ) ^ j)).rank) +
      (∑ j ∈ Finset.range (m * e - i), polynomialNullity f ((2 : ℂ) ^ j)) =
      (m * e - i) * (Nat.choose (2 * e - 1) (e - 1) * e) := by
    rw [← Finset.sum_add_distrib]
    simp only [L34Aux.rank_add_nullity, Finset.sum_const, Finset.card_range, smul_eq_mul]
  set C := Nat.choose (2 * e - 1) (e - 1)
  set R := (koszul (e - 1) S).rank
  have hRnat : (m * e - i) * (C * e) ≤ R + e * C * (e ^ 2 - 1) := by
    have : (∑ j ∈ Finset.range (m * e - i), (polynomialKoszul f ((2 : ℂ) ^ j)).rank) ≤ R := h3
    omega
  have hRreal : (e : ℝ) * C * ((m * e - i : ℕ) : ℝ) - (e : ℝ) * C * ((e : ℝ) ^ 2 - 1) ≤ R := by
    have := (Nat.cast_le (α := ℝ)).2 hRnat
    have he2 : ((e ^ 2 - 1 : ℕ) : ℝ) = (e : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; push_cast; ring
    push_cast [he2] at this
    nlinarith
  have hid : (e : ℝ) * C = (2 * e - 1) * (Nat.choose (2 * e - 1 - 1) (e - 1) : ℕ) := by
    have := L34Aux.choose_identity e he
    have h' : ((2 * e - 1 : ℕ) : ℝ) = 2 * e - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← h']; exact_mod_cast this
  have hC' : 0 < Nat.choose (2 * e - 1 - 1) (e - 1) := Nat.choose_pos (by omega)
  have hfinal := L34Aux.arith e m i hi he hm C _ R hC' hid hRreal
    ((borderRank (restrict (blockTensor e m) W) : ℕ) : ℝ)
    (h2.trans (by exact_mod_cast h1))
  have : ((2 * (e : ℤ) - 1) * ((m : ℤ) * (e : ℤ) - (m : ℤ) - (e : ℤ) ^ 2) : ℝ) ≤
      ((borderRank (restrict (blockTensor e m) W) : ℤ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this
