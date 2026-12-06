-- Prove2me | Definitions.hex_6b.hex_71.Def_RNotes_PartI_Chapter12_Entry_12_5_1
-- name    : RNotes_PartI_Chapter12_Entry_12_5_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:02:52.648495+00:00
-- url     : https://prove2.me/theorems/6b716275-c5d9-5b8d-abf2-b0a7c09d8348
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_5_1
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_5_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 33 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_5_1 of the rnote repository at 163a232e.

import Definitions.hex_2e.hex_67.Def_RNotes_PartI_Chapter12_Statements
import Definitions.hex_89.hex_9b.Def_RNotes_PartI_Chapter12_PFNotation
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 12.5.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 12.5.1.
The statement is the proposition `RNotes.PartI.Chapter12.entry_12_5_1` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter12.Entry_12_5_1

open RNotes RNotes.PartI.Chapter12
open Filter
open scoped Topology BigOperators

noncomputable section

private abbrev D (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch q (q ^ 2) n

private abbrev A (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) n

private abbrev E (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) (q ^ 2) n

private def t (q : ℂ) (k : ℕ) : ℂ :=
  q * (q ^ 2) ^ k

private def term (q : ℂ) (k n : ℕ) : ℂ :=
  A q n * t q k ^ n / D q (k + n + 1)

private def H (q : ℂ) (k : ℕ) : ℂ :=
  ∑' n : ℕ, term q k n

private def w (q : ℂ) (k : ℕ) : ℂ :=
  E q k * q ^ ((k + 1) ^ 2) / D q k

private def R (q : ℂ) (k : ℕ) : ℂ :=
  w q k * H q k

private def G (q : ℂ) (k : ℕ) : ℂ :=
  E q k * q ^ ((k + 1) ^ 2) / D q (k + 1) ^ 2

private theorem square_disk (q : ℂ) (hq : ‖q‖ < 1) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

private theorem D_ne (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    D q n ≠ 0 :=
  finiteQPoch_ne_zero_of_norm_lt_one q (q ^ 2) hq (square_disk q hq) n

private theorem D_succ (q : ℂ) (k : ℕ) :
    D q (k + 1) = D q k * (1 - t q k) := by
  simp only [D, Upstream.finiteQPoch_succ, t]

private theorem A_succ (q : ℂ) (n : ℕ) :
    A q (n + 1) = A q n * (1 + q ^ 2 * (q ^ 2) ^ n) := by
  simp only [A, Upstream.finiteQPoch_succ, neg_mul, sub_neg_eq_add]

private theorem E_succ (q : ℂ) (k : ℕ) :
    E q (k + 1) = E q k * (1 + t q k) := by
  simp only [E, Upstream.finiteQPoch_succ, neg_mul, sub_neg_eq_add, t]

private theorem t_ne (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    1 - t q k ≠ 0 := by
  intro hz
  have hd := D_succ q k
  rw [hz, mul_zero] at hd
  exact D_ne q hq (k + 1) hd

private theorem t_succ (q : ℂ) (k : ℕ) :
    t q (k + 1) = t q k * q ^ 2 := by
  unfold t
  rw [pow_succ (q ^ 2) k] <;> ring

private theorem t_add (q : ℂ) (k n : ℕ) :
    t q (k + n + 1) = t q k * (q ^ 2 * (q ^ 2) ^ n) := by
  unfold t
  rw [show k + n + 1 = k + (n + 1) by omega,
    pow_add (q ^ 2) k (n + 1), pow_succ (q ^ 2) n] <;> ring

private theorem t_norm (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    ‖t q k‖ ≤ ‖q‖ := by
  unfold t
  rw [norm_mul, norm_pow]
  have hk : ‖q ^ 2‖ ^ k ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (square_disk q hq).le
  calc
    ‖q‖ * ‖q ^ 2‖ ^ k ≤ ‖q‖ * 1 :=
      mul_le_mul_of_nonneg_left hk (norm_nonneg q)
    _ = ‖q‖ := mul_one _

/-! ## Uniform estimates for the shifted series -/

private theorem D_infinity_ne (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity q (q ^ 2) ≠ 0 :=
  qPochhammerInfinity_ne_zero_of_finiteQPoch q (q ^ 2)
    (square_disk q hq) (D_ne q hq)

private theorem term_majorant (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k n : ℕ, ‖term q k n‖ ≤ C * ‖q‖ ^ n := by
  have hQ := square_disk q hq
  obtain ⟨U, hU⟩ := (Metric.isBounded_range_of_tendsto (A q)
    (tendsto_finiteQPoch_atTop (-(q ^ 2)) (q ^ 2) hQ)).exists_norm_le
  have hI := (tendsto_finiteQPoch_atTop q (q ^ 2) hQ).inv₀ (D_infinity_ne q hq)
  obtain ⟨V, hV⟩ := (Metric.isBounded_range_of_tendsto
    (fun n : ℕ => (D q n)⁻¹) hI).exists_norm_le
  have hU0 : 0 ≤ U := (norm_nonneg (A q 0)).trans (hU _ ⟨0, rfl⟩)
  have hV0 : 0 ≤ V := (norm_nonneg ((D q 0)⁻¹)).trans (hV _ ⟨0, rfl⟩)
  refine ⟨U * V, mul_nonneg hU0 hV0, ?_⟩
  intro k n
  have ht : ‖t q k‖ ^ n ≤ ‖q‖ ^ n :=
    pow_le_pow_left₀ (norm_nonneg _) (t_norm q hq k) n
  rw [term, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
  calc
    ‖A q n‖ * ‖t q k‖ ^ n * ‖(D q (k + n + 1))⁻¹‖ ≤
        (U * ‖q‖ ^ n) * V := by
      exact mul_le_mul
        (mul_le_mul (hU _ ⟨n, rfl⟩) ht (pow_nonneg (norm_nonneg _) _) hU0)
        (hV _ ⟨k + n + 1, rfl⟩) (norm_nonneg _)
        (mul_nonneg hU0 (pow_nonneg (norm_nonneg q) n))
    _ = (U * V) * ‖q‖ ^ n := by ring

private theorem H_summable (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Summable (term q k) := by
  obtain ⟨C, _, hC⟩ := term_majorant q hq
  have hs : Summable (fun n : ℕ => C * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  exact Summable.of_norm_bounded hs (hC k)

private theorem H_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖H q k‖ ≤ M := by
  obtain ⟨C, _, hC⟩ := term_majorant q hq
  have hs : Summable (fun n : ℕ => C * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  have hb (k : ℕ) : ‖H q k‖ ≤ ∑' n : ℕ, C * ‖q‖ ^ n := by
    unfold H
    exact tsum_of_norm_bounded hs.hasSum (hC k)
  exact ⟨_, (norm_nonneg (H q 0)).trans (hb 0), hb⟩

/-! ## The first-order recurrence and the telescoping remainder -/

private theorem term_step (q : ℂ) (hq : ‖q‖ < 1) (k n : ℕ) :
    term q k (n + 1) - t q k * term q k n =
      t q k * q ^ 2 * (1 + t q k) * term q (k + 1) n := by
  have hd := D_ne q hq (k + n + 1)
  have hf := t_ne q hq (k + n + 1)
  rw [t_add q k n] at hf
  unfold term
  rw [show k + (n + 1) + 1 = (k + n + 1) + 1 by omega,
    show k + 1 + n + 1 = (k + n + 1) + 1 by omega,
    A_succ q n, D_succ q (k + n + 1),
    pow_succ (t q k) n, t_succ q k, mul_pow, t_add q k n]
  have hcancel : (1 - t q k * (q ^ 2 * (q ^ 2) ^ n)) *
      (1 - t q k * (q ^ 2 * (q ^ 2) ^ n))⁻¹ = 1 :=
    mul_inv_cancel₀ hf
  simp only [div_eq_mul_inv, mul_inv_rev]
  linear_combination (A q n * t q k * t q k ^ n * (D q (k + n + 1))⁻¹) * hcancel

private theorem term_zero (q : ℂ) (k : ℕ) :
    term q k 0 = 1 / D q (k + 1) := by
  simp [term, A, Upstream.finiteQPoch_zero]

private theorem H_step (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    (1 - t q k) * H q k =
      1 / D q (k + 1) + t q k * q ^ 2 * (1 + t q k) * H q (k + 1) := by
  have hs := H_summable q hq k
  have ht : Summable (fun n : ℕ => term q k (n + 1)) :=
    (summable_nat_add_iff 1).2 hs
  have he :
      (∑' n : ℕ, (term q k (n + 1) - t q k * term q k n)) =
        ∑' n : ℕ, t q k * q ^ 2 * (1 + t q k) * term q (k + 1) n :=
    tsum_congr (term_step q hq k)
  rw [ht.tsum_sub (hs.mul_left (t q k)), tsum_mul_left, tsum_mul_left] at he
  change (∑' n : ℕ, term q k (n + 1)) - t q k * H q k =
    t q k * q ^ 2 * (1 + t q k) * H q (k + 1) at he
  have hh : H q k = term q k 0 + ∑' n : ℕ, term q k (n + 1) :=
    hs.tsum_eq_zero_add
  rw [term_zero] at hh
  linear_combination he + hh

private theorem w_step (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    (1 - t q k) * w q (k + 1) =
      w q k * (t q k * q ^ 2 * (1 + t q k)) := by
  have hp : q ^ (2 * k + 3) = t q k * q ^ 2 := by
    unfold t
    rw [show 2 * k + 3 = (1 + 2 * k) + 2 by omega,
      pow_add q (1 + 2 * k) 2, pow_add q 1 (2 * k), pow_one, pow_mul q 2 k] <;> ring
  unfold w
  rw [E_succ q k, D_succ q k,
    show (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + (2 * k + 3) by ring,
    pow_add q ((k + 1) ^ 2) (2 * k + 3), hp]
  field_simp [D_ne q hq k, t_ne q hq k] <;> ring

private theorem w_head (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    (1 - t q k) * G q k = w q k / D q (k + 1) := by
  unfold G w
  rw [D_succ q k]
  field_simp [D_ne q hq k, t_ne q hq k] <;> ring

private theorem R_step (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    R q k = G q k + R q (k + 1) := by
  apply mul_left_cancel₀ (t_ne q hq k)
  calc
    (1 - t q k) * R q k = w q k * ((1 - t q k) * H q k) := by
      unfold R
      ring
    _ = w q k / D q (k + 1) +
        (w q k * (t q k * q ^ 2 * (1 + t q k))) * H q (k + 1) := by
      rw [H_step q hq k]
      ring
    _ = (1 - t q k) * G q k +
        ((1 - t q k) * w q (k + 1)) * H q (k + 1) := by
      rw [← w_head q hq k, ← w_step q hq k]
    _ = (1 - t q k) * (G q k + R q (k + 1)) := by
      unfold R
      ring

/-! ## Absolute convergence of the remainder sequence -/

private theorem w_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (w q) := by
  have hQ := square_disk q hq
  have ht : Tendsto (fun n : ℕ => E q n / D q n) atTop
      (𝓝 (qPochhammerInfinity (-q) (q ^ 2) /
        qPochhammerInfinity q (q ^ 2))) :=
    (tendsto_finiteQPoch_atTop (-q) (q ^ 2) hQ).div
      (tendsto_finiteQPoch_atTop q (q ^ 2) hQ) (D_infinity_ne q hq)
  have hs := PF.summable_pow_mul_of_tendsto hq
    (k := fun n => (n + 1) ^ 2) (fun n => by nlinarith) ht
  apply hs.congr
  intro n
  unfold w
  ring

private theorem R_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (R q) := by
  obtain ⟨M, _, hM⟩ := H_bound q hq
  have hs := (w_summable q hq).norm.mul_left M
  apply hs.of_norm_bounded
  intro n
  rw [R, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _)

private theorem G_tsum (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, G q n) = R q 0 := by
  have hs := R_summable q hq
  have ht : Summable (fun n : ℕ => R q (n + 1)) :=
    (summable_nat_add_iff 1).2 hs
  calc
    (∑' n : ℕ, G q n) =
        ∑' n : ℕ, (R q n - R q (n + 1)) := by
      apply tsum_congr
      intro n
      have he := R_step q hq n
      linear_combination -he
    _ = (∑' n : ℕ, R q n) - (∑' n : ℕ, R q (n + 1)) :=
      hs.tsum_sub ht
    _ = R q 0 := by
      rw [hs.tsum_eq_zero_add]
      ring

private theorem R_zero (q : ℂ) :
    (∑' n : ℕ, A q n * q ^ (n + 1) / D q (n + 1)) = R q 0 := by
  have hw : w q 0 = q := by
    simp [w, E, D, Upstream.finiteQPoch_zero]
  rw [R, hw, H, ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [term, t, pow_zero, mul_one, zero_add]
  rw [pow_succ q n]
  ring

/-- Entry 12.5.1: `entry_12_5_1` holds for all parameters. -/
theorem entry_12_5_1 (q : ℂ) : RNotes.PartI.Chapter12.entry_12_5_1 q := by
  unfold RNotes.PartI.Chapter12.entry_12_5_1
  intro hq
  change ‖q‖ < 1 at hq
  change (∑' n : ℕ, A q n * q ^ (n + 1) / D q (n + 1)) =
    ∑' n : ℕ, G q n
  exact (R_zero q).trans (G_tsum q hq).symm

end

end RNotes.PartI.Chapter12.Entry_12_5_1


