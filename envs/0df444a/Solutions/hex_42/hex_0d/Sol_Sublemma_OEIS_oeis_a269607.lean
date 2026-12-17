-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a269607
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:17.164835+00:00
-- url     : https://prove2.me/submissions/88fff8e6-46a2-480d-8dd2-cb69f8253123

import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_91.hex_ec.Def_Sublemma_Rem_oeis_a269607

set_option autoImplicit false

open Problem
open PowerSeries

namespace A269607Proof

open Problem

open scoped Classical

abbrev Word (n : ℕ) := Fin 4 → Fin (n + 1)

private def tuple {α : Type*} (a b c d : α) (i : Fin 4) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private theorem valid_iff {n : ℕ} (w : Word n) :
    valid w ↔ ((pair w 0 → pair w 1 → allowed w 0 1) ∧
      (pair w 0 → pair w 2 → ¬ pair w 1 → allowed w 0 2)) ∧
      (pair w 1 → pair w 2 → allowed w 1 2) := by
  simp +decide [valid, Fin.forall_fin_succ]

private noncomputable def ind (p : Prop) : ℤ := if p then 1 else 0

private def triple0 {n : ℕ} (w : Word n) : Prop :=
  w 0 = w 1 ∧ w 1 = w 2

private def triple1 {n : ℕ} (w : Word n) : Prop :=
  w 1 = w 2 ∧ w 2 = w 3

private def same {n : ℕ} (w : Word n) : Prop :=
  w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3

private def up1 {n : ℕ} (w : Word n) : Prop :=
  w 0 = w 1 ∧ w 2 = w 3 ∧ (w 0).val + 1 = (w 2).val

private def down1 {n : ℕ} (w : Word n) : Prop :=
  w 0 = w 1 ∧ w 2 = w 3 ∧ (w 2).val + 1 = (w 0).val

set_option maxHeartbeats 2000000 in
private theorem indicators {n : ℕ} (w : Word n) :
    ind (valid w) = 1 - ind (triple0 w) - ind (triple1 w) + ind (same w) - ind (up1 w) - ind (down1 w) := by
  simp [ind, valid_iff, pair, allowed, triple0, triple1, same, up1, down1, Fin.ext_iff]
  split_ifs <;> omega

private noncomputable abbrev count {n : ℕ} (p : Word n → Prop) := Nat.card {w // p w}

private theorem counts (n : ℕ) :
    count (@triple0 n) = Nat.card (Fin (n + 1) × Fin (n + 1)) ∧
    count (@triple1 n) = Nat.card (Fin (n + 1) × Fin (n + 1)) ∧
    count (@same n) = Nat.card (Fin (n + 1)) ∧
    count (@up1 n) = Nat.card (Fin n) ∧ count (@down1 n) = Nat.card (Fin n) := by
  refine ⟨Nat.card_congr ⟨fun w => (w.1 0, w.1 3),
      fun x => ⟨tuple x.1 x.1 x.1 x.2, rfl, rfl⟩, ?_, fun _ => rfl⟩,
    Nat.card_congr ⟨fun w => (w.1 0, w.1 1),
      fun x => ⟨tuple x.1 x.2 x.2 x.2, rfl, rfl⟩, ?_, fun _ => rfl⟩,
    Nat.card_congr ⟨fun w => w.1 0, fun x => ⟨fun _ => x, rfl, rfl, rfl⟩, ?_, fun _ => rfl⟩,
    Nat.card_congr ⟨fun w => ⟨(w.1 0).val, ?_⟩,
      fun x => ⟨tuple x.castSucc x.castSucc x.succ x.succ, rfl, rfl, rfl⟩, ?_, fun _ => rfl⟩,
    Nat.card_congr ⟨fun w => ⟨(w.1 2).val, ?_⟩,
      fun x => ⟨tuple x.succ x.succ x.castSucc x.castSucc, rfl, rfl, rfl⟩, ?_, fun _ => rfl⟩⟩
  all_goals first
    | have h := w.2.2.2; have h0 := (w.1 0).isLt; have h2 := (w.1 2).isLt; omega
    | intro w
      have h := w.2
      apply Subtype.ext
      funext i
      fin_cases i <;> simp_all [triple0, triple1, same, up1, down1, tuple, Fin.ext_iff] <;> omega

open scoped BigOperators

private theorem sum_ind {ι : Type*} [Fintype ι] (p : ι → Prop) :
    (∑ x, ind (p x)) = (Nat.card {x // p x} : ℤ) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Finset.sum_boole p _

private def poly (x : ℤ) : ℤ :=
  x ^ 4 + 4 * x ^ 3 + 4 * x ^ 2 - x

private theorem a_poly (n : ℕ) (hn : 0 < n) : a n = poly n := by
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Word n))) rfl
    (fun w _ => indicators w)
  obtain ⟨ht, hu, hs, hp, hm⟩ := counts n
  unfold count at ht hu hs hp hm
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ind,
    ht, hu, hs, hp, hm, Nat.card_prod, Nat.card_fin,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
    Fintype.card_fin] at h
  rw [a, if_neg (show n ≠ 0 by omega), h]
  push_cast
  unfold poly
  ring

private theorem recurrence (n : ℕ) (hn : 5 < n) :
    a n = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) -
      5 * a (n - 4) + a (n - 5) := by
  simp (disch := omega) [a_poly, poly]
  ring

private theorem a_at_all (n : ℕ) : a n = if n = 0 then 0 else poly n := by
  by_cases hn : n = 0
  · simp [a, hn]
  · simpa [hn] using a_poly n (by omega)

open PowerSeries

private theorem generating_function : (1 - X) ^ 5 * mk a = 2 * X * (4 + 11 * X - 4 * X ^ 2 + X ^ 3) := by
  have hd : ((1 - X) : PowerSeries ℤ) ^ 5 =
      1 - C 5 * X ^ 1 + C 10 * X ^ 2 - C 10 * X ^ 3 + C 5 * X ^ 4 - X ^ 5 := by
    norm_num
    ring
  have hq : (2 * X * (4 + 11 * X - 4 * X ^ 2 + X ^ 3) : PowerSeries ℤ) = C 8 * X ^ 1 + C 22 * X ^ 2 - C 8 * X ^ 3 + C 2 * X ^ 4 := by
    norm_num
    ring
  rw [hd, hq]
  ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub,
    coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  by_cases hn : n < 6
  · interval_cases n <;> norm_num [a_at_all, poly]
  · simp (disch := omega)
    have hr := recurrence n (by omega)
    omega

end A269607Proof

theorem solution :
    ((1 - X) ^ 5 * mk a = 2 * X * (4 + 11 * X - 4 * X ^ 2 + X ^ 3)) ∧
    (∀ n : ℕ, 5 < n →
      a n = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) -
        5 * a (n - 4) + a (n - 5)) :=
  ⟨A269607Proof.generating_function, A269607Proof.recurrence⟩
