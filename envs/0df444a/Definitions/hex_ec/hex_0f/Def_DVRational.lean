-- Prove2me | Definitions.hex_ec.hex_0f.Def_DVRational
-- name    : DVRational
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:32:05.44587+00:00
-- url     : https://prove2.me/theorems/ec0fc48f-6abd-5eca-8878-7601067bf1fa
-- title:
--   Computable arithmetic on signed fractions
-- statement:
--   A triple of natural numbers encodes the difference of the first two entries divided by one plus the last. The code admits primitive recursive arithmetic, exact comparisons, finite sums and digit extraction. Total search selects a witness whenever a decidable relation has one for every input.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include Noncomputability.Rational, Noncomputability.ChoiPower, Noncomputability.GramSearch, Noncomputability.FractionSum.

import Mathlib.Tactic.Ring
import Mathlib.Computability.Halting
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify

section

/- Noncomputability.Rational -/
/-!
# Rational outputs of partial recursive algorithms

A triple of naturals represents a signed fraction. We prove computability
of the comparisons used in Section VII by arithmetic on the codes. There
is no oracle for comparison, approximation or exact arithmetic on reals.
-/
namespace Noncomputability

abbrev Fraction := ℕ × ℕ × ℕ

namespace Fraction

def rat (q : Fraction) : ℚ := ((q.1 : ℚ) - q.2.1) / (q.2.2 + 1 : ℚ)

noncomputable def val (q : Fraction) : ℝ := (q.rat : ℝ)

theorem val_eq (q : Fraction) :
    q.val = ((q.1 : ℝ) - q.2.1) / (q.2.2 + 1 : ℝ) := by
  simp [val, rat]

theorem rat_surjective : Function.Surjective rat := by
  intro q
  refine ⟨(q.num.toNat, (-q.num).toNat, q.den - 1), ?_⟩
  have hd := q.den_pos
  have he : ((q.num.toNat : ℤ) - (-q.num).toNat) = q.num := by omega
  have he' : (q.num.toNat : ℚ) - (-q.num).toNat = q.num := by exact_mod_cast he
  change ((q.num.toNat : ℚ) - (-q.num).toNat) / (↑(q.den - 1) + 1 : ℚ) = q
  rw [he', ← Nat.cast_one (R := ℚ), ← Nat.cast_add, Nat.sub_add_cancel hd, Rat.num_div_den]

def flip (x : Fraction) : Fraction := (x.2.1, x.1, x.2.2)
def scale (n : ℕ) (x : Fraction) : Fraction := (n * x.1, n * x.2.1, x.2.2)
def plus (x y : Fraction) : Fraction :=
  (x.1 * (y.2.2+1) + y.1 * (x.2.2+1), x.2.1 * (y.2.2+1) + y.2.1 * (x.2.2+1),
    x.2.2 * (y.2.2+1) + y.2.2)

theorem val_flip (x : Fraction) : x.flip.val = - x.val := by
  simp only [val_eq, flip]
  ring

theorem val_scale (n : ℕ) (x : Fraction) : (scale n x).val = n * x.val := by
  simp only [val_eq, scale, Nat.cast_mul]
  ring

theorem val_plus (x y : Fraction) : (plus x y).val = x.val + y.val := by
  simp only [val_eq, plus, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  field_simp
  ring

theorem val_lt (x y : Fraction) :
    x.val < y.val ↔ x.1 * (y.2.2+1) + y.2.1 * (x.2.2+1) <
      y.1 * (x.2.2+1) + x.2.1 * (y.2.2+1) := by
  rw [val_eq, val_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h
  · rify
    linarith
  · rify at h
    linarith

section
open Primrec

theorem flip_rec : Primrec flip :=
  ((fst.comp snd).pair (fst.pair (snd.comp snd)))

theorem scale_rec : Primrec₂ scale :=
  (nat_mul.comp fst (fst.comp snd)).pair
    ((nat_mul.comp fst (fst.comp (snd.comp snd))).pair (snd.comp (snd.comp snd)))

private theorem num : Primrec (fun x : Fraction => x.1) := fst
private theorem negNum : Primrec (fun x : Fraction => x.2.1) := fst.comp snd
private theorem den : Primrec (fun x : Fraction => x.2.2 + 1) := succ.comp (snd.comp snd)

theorem plus_rec : Primrec₂ plus :=
  (nat_add.comp (nat_mul.comp (num.comp fst) (den.comp snd))
    (nat_mul.comp (num.comp snd) (den.comp fst))).pair
  ((nat_add.comp (nat_mul.comp (negNum.comp fst) (den.comp snd))
    (nat_mul.comp (negNum.comp snd) (den.comp fst))).pair
  (nat_add.comp (nat_mul.comp ((snd.comp snd).comp fst) (den.comp snd))
    ((snd.comp snd).comp snd)))

theorem lt_rec : PrimrecRel (fun x y : Fraction => x.val < y.val) := by
  have h : PrimrecPred (fun p : Fraction × Fraction =>
      p.1.1 * (p.2.2.2+1) + p.2.2.1 * (p.1.2.2+1) <
      p.2.1 * (p.1.2.2+1) + p.1.2.1 * (p.2.2.2+1)) :=
    nat_lt.comp
      (nat_add.comp (nat_mul.comp (num.comp fst) (den.comp snd))
        (nat_mul.comp (negNum.comp snd) (den.comp fst)))
      (nat_add.comp (nat_mul.comp (num.comp snd) (den.comp fst))
        (nat_mul.comp (negNum.comp fst) (den.comp snd)))
  exact h.of_eq fun p => (val_lt p.1 p.2).symm

end
end Fraction
end Noncomputability

end

section

/- Noncomputability.ChoiPower -/
namespace Noncomputability

namespace Fraction

/-- Multiplication of signed fractions without cancellation or gcd. -/
def times (x y : Fraction) : Fraction :=
  (x.1 * y.1 + x.2.1 * y.2.1, x.1 * y.2.1 + x.2.1 * y.1, x.2.2 * (y.2.2 + 1) + y.2.2)

theorem rat_times (x y : Fraction) : (x.times y).rat = x.rat * y.rat := by
  simp only [rat, times, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  field_simp
  ring

open Primrec in
theorem times_rec : Primrec₂ times := by
  have a : Primrec (fun x : Fraction => x.1) := fst
  have b : Primrec (fun x : Fraction => x.2.1) := fst.comp snd
  have c : Primrec (fun x : Fraction => x.2.2) := snd.comp snd
  exact (nat_add.comp (nat_mul.comp (a.comp fst) (a.comp snd))
      (nat_mul.comp (b.comp fst) (b.comp snd))).pair
    ((nat_add.comp (nat_mul.comp (a.comp fst) (b.comp snd))
      (nat_mul.comp (b.comp fst) (a.comp snd))).pair
    (nat_add.comp (nat_mul.comp (c.comp fst) (succ.comp (c.comp snd))) (c.comp snd)))

end Fraction
end Noncomputability

end

section

/- Noncomputability.GramSearch -/
namespace Noncomputability
open Encodable

theorem comp_pred {α β : Type} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a => p (f a) := by
  obtain ⟨d, h⟩ := hp
  exact ⟨fun a => d (f a), h.comp hf⟩

/-- An exhaustive search through codes, total when the relation has a
witness on every input. The selected witness need not be unique. -/
theorem computable_witness {α β : Type} [Primcodable α] [Primcodable β] [Inhabited β]
    (R : α → β → Prop) (hr : ComputablePred (fun x : α × β => R x.1 x.2))
    (exists_witness : ∀ a, ∃ b, R a b) :
    ∃ f : α → β, Computable f ∧ ∀ a, R a (f a) := by
  let d := fun i : ℕ => (decode (α := β) i).getD default
  have hd : Computable d := Primrec.option_getD_default.to_comp.comp Computable.decode
  let p := fun t : α × ℕ => R t.1 (d t.2)
  have hp : ComputablePred p := comp_pred hr (Computable.fst.pair (hd.comp Computable.snd))
  obtain ⟨dec, h⟩ := hp
  let search := fun a => Nat.rfind fun j => Part.some (decide (p (a,j)))
  have hs : Partrec search := Partrec.rfind h.partrec
  have hh (a) : (search a).Dom := by
    obtain ⟨b,hb⟩ := exists_witness a
    unfold search
    exact ⟨encode b, by simp [p,d,hb], fun _ _ => trivial⟩
  let g := fun a => (search a).get (hh a)
  have hg (a) : g a ∈ search a := Part.get_mem _
  refine ⟨fun a => d (g a), hd.comp (hs.of_eq_tot hg), fun a => ?_⟩
  have he := Nat.rfind_spec (hg a)
  simpa [p] using he

namespace GramCode

section
open Primrec
variable {α : Type} [Primcodable α]

theorem bounded {f : α → ℕ} {p : α → ℕ → Prop} (hf : Primrec f)
    (hp : PrimrecPred (fun z : α × ℕ => p z.1 z.2)) :
    PrimrecPred fun a => ∀ i < f a, p a i := by
  have h : PrimrecRel (fun i a => p a i) := hp.comp (snd.pair fst)
  exact (h.forall_mem_list.comp (list_range.comp hf) .id).of_eq fun a => by simp

theorem rat_eq_rec {a b : α → Fraction} (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun x => (a x).rat = (b x).rat := by
  refine ((Fraction.lt_rec.comp ha hb).not.and (Fraction.lt_rec.comp hb ha).not).of_eq ?_
  intro x
  simp only [not_lt, Fraction.val, Rat.cast_le]
  exact (and_comm.trans le_antisymm_iff.symm)
end
end GramCode
end Noncomputability

end

section

/- Noncomputability.FractionSum -/
namespace Noncomputability.Fraction

def sum (n : ℕ) (f : ℕ → Fraction) : Fraction :=
  Nat.rec (motive := fun _ => Fraction) (0,0,0) (fun i x => x.plus (f i)) n

def over (x : Fraction) (n : ℕ) : Fraction :=
  (x.1, x.2.1, (x.2.2+1)*n - 1)

theorem rat_sum (n : ℕ) (f : ℕ → Fraction) :
    (sum n f).rat = ∑ i : Fin n, (f i).rat := by
  induction n with
  | zero => simp [sum,rat]
  | succ n ih =>
    have add (u v : Fraction) : (u.plus v).rat = u.rat + v.rat := by
      exact_mod_cast (show ((u.plus v).rat : ℝ) = (u.rat : ℝ) + v.rat from u.val_plus v)
    rw [Fin.sum_univ_castSucc, show sum (n+1) f = (sum n f).plus (f n) by rfl, add, ih]
    rfl

theorem rat_over (x : Fraction) (n : ℕ) (hn : 0 < n) :
    (over x n).rat = x.rat / (n : ℚ) := by
  have h : 1 ≤ (x.2.2+1)*n := Nat.mul_pos (Nat.succ_pos _) hn
  simp only [rat, over, ← Nat.cast_one (R := ℚ), ← Nat.cast_add, Nat.sub_add_cancel h,
    Nat.cast_mul, div_div]

variable {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → Fraction}

open Primrec in
theorem over_rec : Primrec₂ over :=
  (fst.comp fst).pair ((fst.comp (snd.comp fst)).pair
    (nat_sub.comp (nat_mul.comp (succ.comp (snd.comp (snd.comp fst))) snd) (const 1)))

open Primrec in
theorem sum_rec (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun a => sum (n a) (f a) :=
  nat_rec' (β := Fraction) (h := fun a p => p.2.plus (f a p.1)) hn (const (0,0,0))
    (plus_rec.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂

end Noncomputability.Fraction

end

section

/- Delayed.Proof.GridDigits -/
/-!
# Enumerating a finite grid by a single natural number

The first coordinate is the least significant digit. Extraction is
total on arbitrary codes, and every tuple in positive radix occurs.
-/

namespace Delayed.Proof

def digit (r k i : ℕ) : ℕ := k / r^i % r

open Primrec in
theorem digit_rec : Primrec fun z : ℕ × ℕ × ℕ => digit z.1 z.2.1 z.2.2 := by
  have power : Primrec₂ (fun r i : ℕ => r ^ i) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact nat_mod.comp (nat_div.comp (fst.comp snd) (power.comp fst (snd.comp snd))) fst

theorem grid_digits {r : ℕ} (hr : 0 < r) (m : ℕ) (v : ℕ → Fin r) :
    ∃ k : ℕ, k < r^m ∧ ∀ i : ℕ, i < m → digit r k i = (v i).val := by
  induction m generalizing v with
  | zero => exact ⟨0, by simp, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ m ih =>
    obtain ⟨k, hk, hv⟩ := ih (fun i => v (i+1))
    have tail : ((v 0).val + r*k) / r = k := by
      rw [Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt (v 0).isLt, Nat.zero_add]
    refine ⟨(v 0).val + r*k, ?_, ?_⟩
    · rw [Nat.pow_succ, ← Nat.div_lt_iff_lt_mul hr, tail]
      exact hk
    · intro i hi
      cases i with
      | zero =>
        rw [digit, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (v 0).isLt]
      | succ i =>
        rw [digit, Nat.pow_succ, Nat.mul_comm (r^i), ← Nat.div_div_eq_div_mul, tail]
        exact hv i (Nat.lt_of_succ_lt_succ hi)

end Delayed.Proof

end


