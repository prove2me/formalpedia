-- Prove2me | solution 1 for FoundationsML.MultiClass.multiclass_loss_lipschitz_constants_examples
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:55:09.364216+00:00
-- url     : https://prove2.me/submissions/7d4a0b67-fcfc-405a-8bf1-79956cfa1bd4

import Mathlib

open Finset

namespace LDZEAux

lemma sup'_sub_le {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℝ) :
    |s.sup' hs f - s.sup' hs g| ≤ s.sup' hs (fun j => |f j - g j|) := by
  rw [abs_le]
  constructor
  · have : s.sup' hs g ≤ s.sup' hs f + s.sup' hs (fun j => |f j - g j|) := by
      refine Finset.sup'_le _ _ fun j hj => ?_
      have h1 := Finset.le_sup' f hj
      have h2 := Finset.le_sup' (fun j => |f j - g j|) hj
      have h3 := neg_abs_le (f j - g j)
      linarith [abs_sub_comm (f j) (g j), le_abs_self (g j - f j)]
    linarith
  · have : s.sup' hs f ≤ s.sup' hs g + s.sup' hs (fun j => |f j - g j|) := by
      refine Finset.sup'_le _ _ fun j hj => ?_
      have h1 := Finset.le_sup' g hj
      have h2 := Finset.le_sup' (fun j => |f j - g j|) hj
      linarith [le_abs_self (f j - g j)]
    linarith

lemma coord_le_inf {c : ℕ} [NeZero c] (t t' : Fin c → ℝ) (j : Fin c) :
    |t j - t' j| ≤ univ.sup' univ_nonempty (fun k => |t k - t' k|) :=
  Finset.le_sup' (fun k => |t k - t' k|) (mem_univ j)

lemma inf_le_two {c : ℕ} [NeZero c] (t t' : Fin c → ℝ) :
    univ.sup' univ_nonempty (fun k => |t k - t' k|) ≤ Real.sqrt (∑ j, (t j - t' j) ^ 2) := by
  refine Finset.sup'_le _ _ fun j _ => ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => (t k - t' k) ^ 2)
    (fun k _ => sq_nonneg _) (mem_univ j))

lemma sum_abs_le {c : ℕ} (s : Finset (Fin c)) (t t' : Fin c → ℝ) :
    ∑ j ∈ s, |t j - t' j| ≤ Real.sqrt c * Real.sqrt (∑ j, (t j - t' j) ^ 2) := by
  have hcs : (∑ j ∈ s, |t j - t' j|) ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, |t j - t' j| ^ 2 := by
    exact sq_sum_le_card_mul_sum_sq
  have hsq : ∑ j ∈ s, |t j - t' j| ^ 2 ≤ ∑ j, (t j - t' j) ^ 2 := by
    simp_rw [sq_abs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ s) fun j _ _ => sq_nonneg _
  have hcard : (s.card : ℝ) ≤ c := by
    have := card_le_univ s; simp at this; exact_mod_cast this
  have h0 : 0 ≤ ∑ j ∈ s, |t j - t' j| := sum_nonneg fun j _ => abs_nonneg _
  rw [← Real.sqrt_mul (Nat.cast_nonneg c)]
  apply Real.le_sqrt_of_sq_le
  calc (∑ j ∈ s, |t j - t' j|) ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, |t j - t' j| ^ 2 := hcs
    _ ≤ c * ∑ j, (t j - t' j) ^ 2 := mul_le_mul hcard hsq (sum_nonneg fun j _ => sq_nonneg _)
        (Nat.cast_nonneg c)

end LDZEAux

open LDZEAux

theorem solution (c : ℕ) (hc : 2 ≤ c) (y : Fin c) (ℓ : ℝ → ℝ) (Lℓ : ℝ) (hLℓ : 0 ≤ Lℓ)
    (hanti : Antitone ℓ) (hlip : ∀ a b, |ℓ a - ℓ b| ≤ Lℓ * |a - b|) :
    haveI : NeZero c := ⟨by omega⟩
    let ninf : (Fin c → ℝ) → (Fin c → ℝ) → ℝ :=
      fun t t' => univ.sup' univ_nonempty (fun j => |t j - t' j|)
    let n2 : (Fin c → ℝ) → (Fin c → ℝ) → ℝ := fun t t' => Real.sqrt (∑ j, (t j - t' j) ^ 2)
    ∀ hne : (univ.erase y).Nonempty,
    -- Example 1: Ψ(t) = max_{y' ≠ y} ℓ(t_y - t_{y'})
    ((∀ t t' : Fin c → ℝ, |(univ.erase y).sup' hne (fun j => ℓ (t y - t j)) -
          (univ.erase y).sup' hne (fun j => ℓ (t' y - t' j))| ≤ 2 * Lℓ * ninf t t') ∧
      (∀ t t' : Fin c → ℝ, |(univ.erase y).sup' hne (fun j => ℓ (t y - t j)) -
          (univ.erase y).sup' hne (fun j => ℓ (t' y - t' j))| ≤ 2 * Lℓ * n2 t t') ∧
      (∀ t : Fin c → ℝ, (univ.erase y).sup' hne (fun j => ℓ (t y - t j)) =
          ℓ (t y - (univ.erase y).sup' hne t))) ∧
    -- Example 2: multinomial logistic loss
    ((∀ t t' : Fin c → ℝ, |Real.log (∑ j, Real.exp (t j - t y)) - Real.log (∑ j, Real.exp (t' j - t' y))| ≤
          2 * ninf t t') ∧
      (∀ t t' : Fin c → ℝ, |Real.log (∑ j, Real.exp (t j - t y)) - Real.log (∑ j, Real.exp (t' j - t' y))| ≤
          2 * n2 t t')) ∧
    -- Example 3: Weston–Watkins loss ∑_j ℓ(t_y - t_j)
    ((∀ t t' : Fin c → ℝ, |∑ j, ℓ (t y - t j) - ∑ j, ℓ (t' y - t' j)| ≤
          Lℓ * Real.sqrt c * n2 t t' + Lℓ * c * |t y - t' y|) ∧
      (∀ t t' : Fin c → ℝ, |∑ j, ℓ (t y - t j) - ∑ j, ℓ (t' y - t' j)| ≤ 2 * Lℓ * c * ninf t t')) ∧
    -- Example 4: ∑_{j ≠ y} ℓ(-t_j)
    ((∀ t t' : Fin c → ℝ, |∑ j ∈ univ.erase y, ℓ (-t j) - ∑ j ∈ univ.erase y, ℓ (-t' j)| ≤
          Lℓ * Real.sqrt c * n2 t t') ∧
      (∀ t t' : Fin c → ℝ, |∑ j ∈ univ.erase y, ℓ (-t j) - ∑ j ∈ univ.erase y, ℓ (-t' j)| ≤
          Lℓ * c * ninf t t')) ∧
    -- Example 5: ℓ(t_y)
    ((∀ t t' : Fin c → ℝ, |ℓ (t y) - ℓ (t' y)| ≤ 0 * n2 t t' + Lℓ * |t y - t' y|) ∧
      (∀ t t' : Fin c → ℝ, |ℓ (t y) - ℓ (t' y)| ≤ Lℓ * ninf t t')) := by
  have : NeZero c := ⟨by omega⟩
  intro ninf n2 hne
  have hI : ∀ t t' : Fin c → ℝ, ninf t t' ≤ n2 t t' := inf_le_two
  have hco : ∀ t t' j, |t j - t' j| ≤ ninf t t' := coord_le_inf
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  -- Example 1
  have e1 : ∀ t t' : Fin c → ℝ, |(univ.erase y).sup' hne (fun j => ℓ (t y - t j)) -
      (univ.erase y).sup' hne (fun j => ℓ (t' y - t' j))| ≤ 2 * Lℓ * ninf t t' := by
    intro t t'
    refine (sup'_sub_le _ hne _ _).trans (Finset.sup'_le _ _ fun j _ => ?_)
    refine (hlip _ _).trans ?_
    have : |t y - t j - (t' y - t' j)| ≤ 2 * ninf t t' := by
      calc |t y - t j - (t' y - t' j)| = |(t y - t' y) - (t j - t' j)| := by ring_nf
        _ ≤ |t y - t' y| + |t j - t' j| := abs_sub _ _
        _ ≤ 2 * ninf t t' := by linarith [hco t t' y, hco t t' j]
    nlinarith
  have e1c : ∀ t : Fin c → ℝ, (univ.erase y).sup' hne (fun j => ℓ (t y - t j)) =
      ℓ (t y - (univ.erase y).sup' hne t) := by
    intro t
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun j hj => hanti (by linarith [Finset.le_sup' t hj])
    · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hne t
      rw [hjeq]; exact Finset.le_sup' (fun j => ℓ (t y - t j)) hj
  -- Example 2
  have lse : ∀ a b : Fin c → ℝ, Real.log (∑ j, Real.exp (a j)) - Real.log (∑ j, Real.exp (b j)) ≤
      univ.sup' univ_nonempty (fun j => |a j - b j|) := by
    intro a b
    set M := univ.sup' univ_nonempty (fun j => |a j - b j|)
    have hb : 0 < ∑ j, Real.exp (b j) := sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
    have ha : 0 < ∑ j, Real.exp (a j) := sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
    have hle : ∑ j, Real.exp (a j) ≤ Real.exp M * ∑ j, Real.exp (b j) := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have := Finset.le_sup' (fun j => |a j - b j|) (mem_univ j)
      linarith [le_abs_self (a j - b j)]
    rw [sub_le_iff_le_add, ← Real.log_exp M, ← Real.log_mul (Real.exp_pos M).ne' hb.ne']
    exact Real.log_le_log ha hle
  have e2 : ∀ t t' : Fin c → ℝ, |Real.log (∑ j, Real.exp (t j - t y)) - Real.log (∑ j, Real.exp (t' j - t' y))| ≤
      2 * ninf t t' := by
    intro t t'
    have hd : univ.sup' univ_nonempty (fun j => |(t j - t y) - (t' j - t' y)|) ≤ 2 * ninf t t' := by
      refine Finset.sup'_le _ _ fun j _ => ?_
      calc |(t j - t y) - (t' j - t' y)| = |(t j - t' j) - (t y - t' y)| := by ring_nf
        _ ≤ |t j - t' j| + |t y - t' y| := abs_sub _ _
        _ ≤ 2 * ninf t t' := by linarith [hco t t' y, hco t t' j]
    rw [abs_le]; constructor
    · have := lse (fun j => t' j - t' y) (fun j => t j - t y)
      have hsym : univ.sup' univ_nonempty (fun j => |(t' j - t' y) - (t j - t y)|) ≤ 2 * ninf t t' := by
        refine (le_of_eq ?_).trans hd
        congr 1; funext j; exact abs_sub_comm _ _
      linarith
    · have := lse (fun j => t j - t y) (fun j => t' j - t' y)
      linarith
  -- Example 3
  have e3a : ∀ t t' : Fin c → ℝ, |∑ j, ℓ (t y - t j) - ∑ j, ℓ (t' y - t' j)| ≤
      Lℓ * Real.sqrt c * n2 t t' + Lℓ * c * |t y - t' y| := by
    intro t t'
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hs := sum_abs_le univ t t'
    calc ∑ j, |ℓ (t y - t j) - ℓ (t' y - t' j)| ≤ ∑ j, Lℓ * (|t y - t' y| + |t j - t' j|) := by
          refine sum_le_sum fun j _ => (hlip _ _).trans ?_
          apply mul_le_mul_of_nonneg_left _ hLℓ
          calc |t y - t j - (t' y - t' j)| = |(t y - t' y) - (t j - t' j)| := by ring_nf
            _ ≤ _ := abs_sub _ _
      _ = Lℓ * c * |t y - t' y| + Lℓ * ∑ j, |t j - t' j| := by
          rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ Lℓ * c * |t y - t' y| + Lℓ * (Real.sqrt c * n2 t t') := by gcongr
      _ = _ := by ring
  have e3b : ∀ t t' : Fin c → ℝ, |∑ j, ℓ (t y - t j) - ∑ j, ℓ (t' y - t' j)| ≤ 2 * Lℓ * c * ninf t t' := by
    intro t t'
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |ℓ (t y - t j) - ℓ (t' y - t' j)| ≤ ∑ _j : Fin c, Lℓ * (2 * ninf t t') := by
          refine sum_le_sum fun j _ => (hlip _ _).trans ?_
          apply mul_le_mul_of_nonneg_left _ hLℓ
          calc |t y - t j - (t' y - t' j)| = |(t y - t' y) - (t j - t' j)| := by ring_nf
            _ ≤ |t y - t' y| + |t j - t' j| := abs_sub _ _
            _ ≤ 2 * ninf t t' := by linarith [hco t t' y, hco t t' j]
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Example 4
  have e4pre : ∀ t t' : Fin c → ℝ, |∑ j ∈ univ.erase y, ℓ (-t j) - ∑ j ∈ univ.erase y, ℓ (-t' j)| ≤
      Lℓ * ∑ j ∈ univ.erase y, |t j - t' j| := by
    intro t t'
    rw [← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => (hlip _ _).trans (le_of_eq ?_))
    congr 1; rw [show -t j - -t' j = -(t j - t' j) by ring, abs_neg]
  have e4a : ∀ t t' : Fin c → ℝ, |∑ j ∈ univ.erase y, ℓ (-t j) - ∑ j ∈ univ.erase y, ℓ (-t' j)| ≤
      Lℓ * Real.sqrt c * n2 t t' := by
    intro t t'
    refine (e4pre t t').trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (sum_abs_le _ t t') hLℓ
  have e4b : ∀ t t' : Fin c → ℝ, |∑ j ∈ univ.erase y, ℓ (-t j) - ∑ j ∈ univ.erase y, ℓ (-t' j)| ≤
      Lℓ * c * ninf t t' := by
    intro t t'
    refine (e4pre t t').trans ?_
    have : ∑ j ∈ univ.erase y, |t j - t' j| ≤ c * ninf t t' := by
      calc ∑ j ∈ univ.erase y, |t j - t' j| ≤ ∑ j, |t j - t' j| :=
            sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => abs_nonneg _
        _ ≤ ∑ _j : Fin c, ninf t t' := sum_le_sum fun j _ => hco t t' j
        _ = c * ninf t t' := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hLℓ
  refine ⟨⟨e1, fun t t' => (e1 t t').trans ?_, e1c⟩, ⟨e2, fun t t' => (e2 t t').trans ?_⟩,
    ⟨e3a, e3b⟩, ⟨e4a, e4b⟩, ⟨fun t t' => by simpa using hlip (t y) (t' y),
      fun t t' => (hlip _ _).trans (mul_le_mul_of_nonneg_left (hco t t' y) hLℓ)⟩⟩
  · have := hI t t'; nlinarith
  · have := hI t t'; linarith
