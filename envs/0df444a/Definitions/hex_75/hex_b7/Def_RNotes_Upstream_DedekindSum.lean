-- Prove2me | Definitions.hex_75.hex_b7.Def_RNotes_Upstream_DedekindSum
-- name    : RNotes_Upstream_DedekindSum
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:41:04.8645+00:00
-- url     : https://prove2.me/theorems/75b7bbb5-3456-5370-8d12-afcfdeb37a2f
-- title:
--   Lost Notebook formalization support module Upstream.DedekindSum
-- statement:
--   Support module `RNotes.Upstream.DedekindSum` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 39 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Upstream.DedekindSum of the rnote repository at 10f18208.

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Floor
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Dedekind sums

The sawtooth `((x)) = {x} - 1/2` (zero at integers) and the Dedekind sum
`s(h, k) = ∑_{r mod k} ((r/k)) ((h r/k))`, with: periodicity and oddness in `h`,
`s(1, k)`, invariance under `h ↦ h⁻¹ mod k`, integrality of `6 k s(h, k)`, the reciprocity law
`s(h, k) + s(k, h) = (h/k + k/h + 1/(hk))/12 - 1/4` (`dedekindSum_add_dedekindSum`), and the
congruence `12 h k s(h, k) ≡ h² + 1 (mod k)`.

Source: `Definitions/Def_NumberTheory_DedekindSum.lean` and the Dedekind-sum library inside the
Prove2Me solution of `rademacher_phi_level_congruence` (also used for
`dedekindSum_add_dedekindSum` and `exists_intCast_eq_six_mul_dedekindSum`), as published in
`anthropics/fermats-last-theorem` (Apache-2.0). Copied with the platform wrappers removed and the
declarations moved into this namespace.
-/

set_option autoImplicit false

namespace RNotes.Upstream.DedekindSum

def dedekindSaw (x : ℚ) : ℚ :=
  if Int.fract x = 0 then 0 else Int.fract x - 1 / 2

theorem dedekindSaw_of_fract_eq_zero {x : ℚ} (h : Int.fract x = 0) : dedekindSaw x = 0 :=
  if_pos h

theorem dedekindSaw_of_fract_ne_zero {x : ℚ} (h : Int.fract x ≠ 0) :
    dedekindSaw x = Int.fract x - 1 / 2 :=
  if_neg h

theorem dedekindSaw_intCast (n : ℤ) : dedekindSaw (n : ℚ) = 0 :=
  dedekindSaw_of_fract_eq_zero (Int.fract_intCast n)

theorem dedekindSaw_natCast (n : ℕ) : dedekindSaw (n : ℚ) = 0 := by
  rw [← Int.cast_natCast]; exact dedekindSaw_intCast (n : ℤ)

theorem dedekindSaw_zero : dedekindSaw 0 = 0 := by
  rw [← Int.cast_zero]; exact dedekindSaw_intCast 0

theorem dedekindSaw_one : dedekindSaw 1 = 0 := by
  rw [← Int.cast_one]; exact dedekindSaw_intCast 1

theorem dedekindSaw_add_intCast (x : ℚ) (n : ℤ) : dedekindSaw (x + n) = dedekindSaw x := by
  unfold dedekindSaw
  rw [Int.fract_add_intCast]

theorem dedekindSaw_intCast_add (n : ℤ) (x : ℚ) : dedekindSaw ((n : ℚ) + x) = dedekindSaw x := by
  rw [add_comm, dedekindSaw_add_intCast]

theorem dedekindSaw_add_natCast (x : ℚ) (n : ℕ) : dedekindSaw (x + n) = dedekindSaw x := by
  rw [← Int.cast_natCast]; exact dedekindSaw_add_intCast x (n : ℤ)

theorem dedekindSaw_neg (x : ℚ) : dedekindSaw (-x) = -dedekindSaw x := by
  unfold dedekindSaw
  by_cases h : Int.fract x = 0
  · rw [if_pos h, if_pos (Int.fract_neg_eq_zero.2 h), neg_zero]
  · rw [if_neg h, if_neg fun h' => h (Int.fract_neg_eq_zero.1 h'), Int.fract_neg h]
    ring

theorem abs_dedekindSaw_lt_half (x : ℚ) : |dedekindSaw x| < 1 / 2 := by
  unfold dedekindSaw
  by_cases h : Int.fract x = 0
  · rw [if_pos h, abs_zero]
    exact one_half_pos
  · have h0 : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm h)
    have h1 : Int.fract x < 1 := Int.fract_lt_one x
    rw [if_neg h, abs_lt]
    constructor <;> linarith

theorem dedekindSaw_half : dedekindSaw (1 / 2) = 0 := by
  have hfr : Int.fract (1 / 2 : ℚ) = 1 / 2 :=
    Int.fract_eq_self.2 ⟨one_half_pos.le, one_half_lt_one⟩
  rw [dedekindSaw_of_fract_ne_zero (by rw [hfr]; exact one_half_pos.ne'), hfr, sub_self]

theorem dedekindSaw_natCast_div {r k : ℕ} (h0 : 0 < r) (hrk : r < k) :
    dedekindSaw ((r : ℚ) / k) = (r : ℚ) / k - 1 / 2 := by
  have hk : (0 : ℚ) < k := by exact_mod_cast h0.trans hrk
  have hpos : (0 : ℚ) < (r : ℚ) / k := div_pos (by exact_mod_cast h0) hk
  have hlt : (r : ℚ) / k < 1 := (div_lt_one hk).2 (by exact_mod_cast hrk)
  have hfr : Int.fract ((r : ℚ) / k) = (r : ℚ) / k := Int.fract_eq_self.2 ⟨hpos.le, hlt⟩
  rw [dedekindSaw_of_fract_ne_zero (by rw [hfr]; exact hpos.ne'), hfr]

def dedekindSum (h : ℤ) (k : ℕ) : ℚ :=
  ∑ r ∈ Finset.range k, dedekindSaw ((r : ℚ) / k) * dedekindSaw ((h : ℚ) * r / k)

theorem dedekindSum_zero_right (h : ℤ) : dedekindSum h 0 = 0 := by
  simp [dedekindSum]

theorem dedekindSum_one_right (h : ℤ) : dedekindSum h 1 = 0 := by
  simp [dedekindSum, dedekindSaw_zero]

theorem dedekindSum_zero_left (k : ℕ) : dedekindSum 0 k = 0 := by
  simp [dedekindSum, dedekindSaw_zero]

theorem dedekindSum_neg (h : ℤ) (k : ℕ) : dedekindSum (-h) k = -dedekindSum h k := by
  unfold dedekindSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Int.cast_neg, neg_mul, neg_div, dedekindSaw_neg]
  ring

theorem dedekindSum_add_mul (h m : ℤ) (k : ℕ) : dedekindSum (h + m * k) k = dedekindSum h k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [dedekindSum_zero_right, dedekindSum_zero_right]
  unfold dedekindSum
  refine Finset.sum_congr rfl fun r _ => ?_
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have key : ((h + m * k : ℤ) : ℚ) * r / k = (h : ℚ) * r / k + ((m * r : ℤ) : ℚ) := by
    push_cast
    field_simp
  rw [key, dedekindSaw_add_intCast]

theorem dedekindSum_eq_sum_Ico (h : ℤ) (k : ℕ) :
    dedekindSum h k =
      ∑ r ∈ Finset.Ico 1 k, ((r : ℚ) / k - 1 / 2) * dedekindSaw ((h : ℚ) * r / k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [dedekindSum_zero_right]
    simp
  unfold dedekindSum
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk, zero_add]
  simp only [Nat.cast_zero, zero_div, dedekindSaw_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hr
  rw [dedekindSaw_natCast_div h1 h2]


theorem two_mul_sum_range_natCast (k : ℕ) :
    2 * ∑ r ∈ Finset.range k, (r : ℚ) = k * ((k : ℚ) - 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem six_mul_sum_range_natCast_sq (k : ℕ) :
    6 * ∑ r ∈ Finset.range k, (r : ℚ) ^ 2 = k * ((k : ℚ) - 1) * (2 * k - 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem dedekindSaw_natCast_div_mod (a k : ℕ) :
    dedekindSaw ((a : ℚ) / k) = dedekindSaw (((a % k : ℕ) : ℚ) / k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.mod_zero]
  · have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    have h1 : (a : ℚ) = ((a % k : ℕ) : ℚ) + ((a / k : ℕ) : ℚ) * k := by
      exact_mod_cast (Nat.mod_add_div' a k).symm
    rw [h1, add_div, mul_div_cancel_right₀ _ hk0, dedekindSaw_add_natCast]

theorem dedekindSaw_natCast_div_congr {a b k : ℕ} (hab : a ≡ b [MOD k]) :
    dedekindSaw ((a : ℚ) / k) = dedekindSaw ((b : ℚ) / k) := by
  rw [dedekindSaw_natCast_div_mod a k, dedekindSaw_natCast_div_mod b k]
  have h : a % k = b % k := hab
  rw [h]

theorem dedekindSaw_natCast_div_ite {ρ k : ℕ} (hρ : ρ < k) :
    dedekindSaw ((ρ : ℚ) / k) = if ρ = 0 then 0 else (ρ : ℚ) / k - 1 / 2 := by
  rcases eq_or_ne ρ 0 with rfl | h0
  · rw [if_pos rfl, Nat.cast_zero, zero_div, dedekindSaw_zero]
  · rw [if_neg h0, dedekindSaw_natCast_div (Nat.pos_of_ne_zero h0) hρ]

theorem sum_range_mul_mod_of_coprime {M : Type*} [AddCommMonoid M] {h k : ℕ}
    (hco : Nat.Coprime h k) (f : ℕ → M) :
    ∑ r ∈ Finset.range k, f (h * r % k) = ∑ r ∈ Finset.range k, f r := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  rcases eq_or_ne k 1 with rfl | hk1
  · simp [Nat.mod_one, one_smul]
  have hk2 : 1 < k := by omega
  obtain ⟨h', _, hh'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco hk2
  have hmod : h * h' ≡ 1 [MOD k] := by
    show h * h' % k = 1 % k
    rw [hh', Nat.mod_eq_of_lt hk2]
  have key : ∀ m a : ℕ, m * (a % k) % k = m * a % k := fun m a =>
    ((Nat.mod_modEq a k).mul_left m : _)
  refine Finset.sum_nbij' (fun r => h * r % k) (fun r => h' * r % k) ?_ ?_ ?_ ?_ ?_
  · exact fun r _ => Finset.mem_range.2 (Nat.mod_lt _ (by omega))
  · exact fun r _ => Finset.mem_range.2 (Nat.mod_lt _ (by omega))
  · intro r hr
    have hrk := Finset.mem_range.1 hr
    show h' * (h * r % k) % k = r
    have h2 : h * h' * r % k = r := by
      have h3 : h * h' * r % k = 1 * r % k := hmod.mul_right r
      rwa [one_mul, Nat.mod_eq_of_lt hrk] at h3
    calc h' * (h * r % k) % k = h' * (h * r) % k := key h' (h * r)
      _ = h * h' * r % k := by rw [show h' * (h * r) = h * h' * r from by ring]
      _ = r := h2
  · intro r hr
    have hrk := Finset.mem_range.1 hr
    show h * (h' * r % k) % k = r
    have h2 : h * h' * r % k = r := by
      have h3 : h * h' * r % k = 1 * r % k := hmod.mul_right r
      rwa [one_mul, Nat.mod_eq_of_lt hrk] at h3
    calc h * (h' * r % k) % k = h * (h' * r) % k := key h (h' * r)
      _ = h * h' * r % k := by rw [← mul_assoc]
      _ = r := h2
  · exact fun r _ => rfl

theorem six_mul_dedekindSum_sq (h k : ℕ) (hk : 0 < k) :
    6 * (k : ℚ) ^ 2 * dedekindSum h k
      = 6 * (∑ r ∈ Finset.range k, (r : ℚ) * ((h * r % k : ℕ) : ℚ))
        - 3 * (k : ℚ) * (∑ r ∈ Finset.range k, ((h * r % k : ℕ) : ℚ)) := by
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have key : dedekindSum h k = ∑ r ∈ Finset.range k,
      ((if r = 0 then (0 : ℚ) else (r : ℚ) / k - 1 / 2)
        * (if h * r % k = 0 then (0 : ℚ) else ((h * r % k : ℕ) : ℚ) / k - 1 / 2)) := by
    unfold dedekindSum
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk := Finset.mem_range.1 hr
    have c2arg : ((h : ℤ) : ℚ) * r / k = ((h * r : ℕ) : ℚ) / k := by push_cast; ring
    rw [dedekindSaw_natCast_div_ite hrk, c2arg, dedekindSaw_natCast_div_mod,
      dedekindSaw_natCast_div_ite (Nat.mod_lt _ hk)]
  have hterm : ∀ r ∈ Finset.range k,
      6 * (k : ℚ) ^ 2 * ((if r = 0 then (0 : ℚ) else (r : ℚ) / k - 1 / 2)
          * (if h * r % k = 0 then (0 : ℚ) else ((h * r % k : ℕ) : ℚ) / k - 1 / 2))
      = (6 * ((r : ℚ) * ((h * r % k : ℕ) : ℚ)) - 3 * (k : ℚ) * ((h * r % k : ℕ) : ℚ)
          - 3 * (k : ℚ) * (r : ℚ) + 3 / 2 * (k : ℚ) ^ 2)
        - (if h * r % k = 0 then 3 / 2 * (k : ℚ) ^ 2 - 3 * (k : ℚ) * (r : ℚ) else 0) := by
    intro r hr
    rcases eq_or_ne (h * r % k) 0 with hρ | hρ
    · rcases eq_or_ne r 0 with rfl | hr0
      · rw [if_pos rfl, if_pos hρ, if_pos hρ, hρ]
        push_cast
        ring
      · rw [if_neg hr0, if_pos hρ, if_pos hρ, hρ]
        push_cast
        ring
    · have hr0 : r ≠ 0 := by
        rintro rfl
        exact hρ (by simp)
      rw [if_neg hr0, if_neg hρ, if_neg hρ]
      field_simp
      ring
  have hcorr : ∑ r ∈ Finset.range k,
      (if h * r % k = 0 then 3 / 2 * (k : ℚ) ^ 2 - 3 * (k : ℚ) * (r : ℚ) else 0)
      = 3 / 2 * (k : ℚ) ^ 2 := by
    rw [← Finset.sum_filter]
    have h0mem : 0 ∈ Finset.filter (fun r => h * r % k = 0) (Finset.range k) := by
      simp [Finset.mem_filter, Finset.mem_range, hk]
    rw [← Finset.insert_erase h0mem, Finset.sum_insert (Finset.notMem_erase _ _)]
    have hrest : ∑ r ∈ (Finset.filter (fun r => h * r % k = 0) (Finset.range k)).erase 0,
        (3 / 2 * (k : ℚ) ^ 2 - 3 * (k : ℚ) * (r : ℚ)) = 0 := by
      refine Finset.sum_involution (fun r _ => k - r) ?_ ?_ ?_ ?_
      · intro r hr
        have hrk : r < k := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_erase.1 hr).2).1
        show 3 / 2 * (k : ℚ) ^ 2 - 3 * (k : ℚ) * (r : ℚ)
            + (3 / 2 * (k : ℚ) ^ 2 - 3 * (k : ℚ) * ((k - r : ℕ) : ℚ)) = 0
        rw [Nat.cast_sub hrk.le]
        ring
      · intro r hr hf hgr
        apply hf
        have hrk : r < k := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_erase.1 hr).2).1
        have hgr' : k - r = r := hgr
        have h2r : k = 2 * r := by omega
        rw [h2r]
        push_cast
        ring
      · intro r hr
        obtain ⟨hr0, hmem⟩ := Finset.mem_erase.1 hr
        obtain ⟨hrange, hρ⟩ := Finset.mem_filter.1 hmem
        have hrk : r < k := Finset.mem_range.1 hrange
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        show k - r ∈ (Finset.filter (fun r => h * r % k = 0) (Finset.range k)).erase 0
        refine Finset.mem_erase.2 ⟨by omega, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩⟩
        have hadd : h * (k - r) + h * r = h * k := by
          rw [← mul_add, Nat.sub_add_cancel hrk.le]
        have hstep : h * (k - r) % k = (h * (k - r) + h * r) % k := by
          rw [Nat.add_mod, hρ, add_zero, Nat.mod_mod_of_dvd _ dvd_rfl]
        rw [hstep, hadd, Nat.mul_mod_left]
      · intro r hr
        have hrk : r < k := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_erase.1 hr).2).1
        show k - (k - r) = r
        omega
    rw [hrest, add_zero, Nat.cast_zero]
    ring
  have hmain : ∑ r ∈ Finset.range k,
      (6 * ((r : ℚ) * ((h * r % k : ℕ) : ℚ)) - 3 * (k : ℚ) * ((h * r % k : ℕ) : ℚ)
        - 3 * (k : ℚ) * (r : ℚ) + 3 / 2 * (k : ℚ) ^ 2)
      = 6 * (∑ r ∈ Finset.range k, (r : ℚ) * ((h * r % k : ℕ) : ℚ))
        - 3 * (k : ℚ) * (∑ r ∈ Finset.range k, ((h * r % k : ℕ) : ℚ))
        - 3 * (k : ℚ) * (∑ r ∈ Finset.range k, (r : ℚ)) + 3 / 2 * (k : ℚ) ^ 2 * k := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  rw [key, Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hmain, hcorr]
  linear_combination (-(3 / 2) * (k : ℚ)) * two_mul_sum_range_natCast k

theorem dedekindSum_one_left (k : ℕ) :
    dedekindSum 1 k = ((k : ℚ) - 1) * ((k : ℚ) - 2) / (12 * k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [dedekindSum_zero_right]
    simp
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have h6 := six_mul_dedekindSum_sq 1 k hk
  rw [Nat.cast_one] at h6
  have hP : (∑ r ∈ Finset.range k, (r : ℚ) * ((1 * r % k : ℕ) : ℚ))
      = ∑ r ∈ Finset.range k, (r : ℚ) ^ 2 := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [one_mul, Nat.mod_eq_of_lt (Finset.mem_range.1 hr)]
    ring
  have hR : (∑ r ∈ Finset.range k, ((1 * r % k : ℕ) : ℚ)) = ∑ r ∈ Finset.range k, (r : ℚ) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [one_mul, Nat.mod_eq_of_lt (Finset.mem_range.1 hr)]
  rw [hP, hR] at h6
  have hmain : 12 * (k : ℚ) * dedekindSum 1 k = ((k : ℚ) - 1) * ((k : ℚ) - 2) := by
    refine mul_left_cancel₀ hk0 ?_
    linear_combination 2 * h6 - 3 * (k : ℚ) * two_mul_sum_range_natCast k
      + 2 * six_mul_sum_range_natCast_sq k
  rw [eq_div_iff (mul_ne_zero (by norm_num) hk0)]
  linear_combination hmain

theorem dedekindSum_of_mul_modEq_one {h h' k : ℕ} (hh : h * h' ≡ 1 [MOD k]) :
    dedekindSum h' k = dedekindSum h k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have h1 : h * h' = 1 := by simpa [Nat.ModEq] using hh
    have hh1 : h = 1 := Nat.dvd_one.1 ⟨h', h1.symm⟩
    have hh'1 : h' = 1 := Nat.dvd_one.1 ⟨h, by rw [mul_comm]; exact h1.symm⟩
    rw [hh1, hh'1]
  rcases eq_or_ne k 1 with rfl | hk1
  · rw [dedekindSum_one_right, dedekindSum_one_right]
  have hk2 : 1 < k := by omega
  have hk : 0 < k := by omega
  have hmodeq : h * h' % k = 1 := by
    have h0 : h * h' % k = 1 % k := hh
    rwa [Nat.mod_eq_of_lt hk2] at h0
  have hco : Nat.Coprime h k := by
    obtain ⟨q, hq⟩ : ∃ q, h * h' = k * q + 1 := by
      refine ⟨h * h' / k, ?_⟩
      conv_lhs => rw [← Nat.div_add_mod (h * h') k]
      rw [hmodeq]
    have hdvd1 : Nat.gcd h k ∣ k * q + 1 := hq ▸ Dvd.dvd.mul_right (Nat.gcd_dvd_left h k) h'
    have hdvd2 : Nat.gcd h k ∣ k * q := Dvd.dvd.mul_right (Nat.gcd_dvd_right h k) q
    exact Nat.dvd_one.1 ((Nat.dvd_add_right hdvd2).1 hdvd1)
  have key : ∀ r : ℕ, h' * (h * r % k) ≡ r [MOD k] := by
    intro r
    calc h' * (h * r % k) ≡ h' * (h * r) [MOD k] := (Nat.mod_modEq (h * r) k).mul_left h'
      _ = h * h' * r := by ring
      _ ≡ 1 * r [MOD k] := Nat.ModEq.mul_right r hh
      _ = r := one_mul r
  have hperm := (sum_range_mul_mod_of_coprime hco
    (fun n => dedekindSaw ((n : ℚ) / k) * dedekindSaw (((h' : ℤ) : ℚ) * n / k))).symm
  unfold dedekindSum
  refine hperm.trans (Finset.sum_congr rfl fun r hr => ?_)
  show dedekindSaw (((h * r % k : ℕ) : ℚ) / k)
      * dedekindSaw (((h' : ℤ) : ℚ) * ((h * r % k : ℕ) : ℚ) / k)
    = dedekindSaw ((r : ℚ) / k) * dedekindSaw (((h : ℤ) : ℚ) * r / k)
  have c1 : dedekindSaw (((h * r % k : ℕ) : ℚ) / k) = dedekindSaw (((h : ℤ) : ℚ) * r / k) := by
    rw [show ((h : ℤ) : ℚ) * r / k = ((h * r : ℕ) : ℚ) / k by push_cast; ring]
    exact (dedekindSaw_natCast_div_mod (h * r) k).symm
  have c2 : dedekindSaw (((h' : ℤ) : ℚ) * ((h * r % k : ℕ) : ℚ) / k)
      = dedekindSaw ((r : ℚ) / k) := by
    rw [show ((h' : ℤ) : ℚ) * ((h * r % k : ℕ) : ℚ) / k = ((h' * (h * r % k) : ℕ) : ℚ) / k by
      push_cast; ring]
    exact dedekindSaw_natCast_div_congr (key r)
  rw [c1, c2, mul_comm]

theorem dedekindSum_natCast_sub_one (k : ℕ) :
    dedekindSum ((k : ℤ) - 1) k = -dedekindSum 1 k := by
  have h : (k : ℤ) - 1 = -1 + 1 * k := by ring
  rw [h, dedekindSum_add_mul, dedekindSum_neg]

theorem exists_intCast_eq_six_mul_dedekindSum (h k : ℕ) (hk : 0 < k) :
    ∃ z : ℤ, (z : ℚ) = 6 * k * dedekindSum h k := by
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine ⟨(h : ℤ) * ((k : ℤ) - 1) * (2 * (k : ℤ) - 1)
    - 6 * (∑ r ∈ Finset.range k, (r : ℤ) * ((h * r / k : ℕ) : ℤ))
    - 3 * (∑ r ∈ Finset.range k, ((h * r % k : ℕ) : ℤ)), ?_⟩
  have h6 := six_mul_dedekindSum_sq h k hk
  have hq5 : (k : ℚ) * (∑ r ∈ Finset.range k, (r : ℚ) * ((h * r / k : ℕ) : ℚ))
      + (∑ r ∈ Finset.range k, (r : ℚ) * ((h * r % k : ℕ) : ℚ))
      = (h : ℚ) * ∑ r ∈ Finset.range k, (r : ℚ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hdm : (k : ℚ) * ((h * r / k : ℕ) : ℚ) + ((h * r % k : ℕ) : ℚ) = (h : ℚ) * r := by
      exact_mod_cast Nat.div_add_mod (h * r) k
    linear_combination (r : ℚ) * hdm
  have hS2 := six_mul_sum_range_natCast_sq k
  have hcast : (((h : ℤ) * ((k : ℤ) - 1) * (2 * (k : ℤ) - 1)
      - 6 * (∑ r ∈ Finset.range k, (r : ℤ) * ((h * r / k : ℕ) : ℤ))
      - 3 * (∑ r ∈ Finset.range k, ((h * r % k : ℕ) : ℤ)) : ℤ) : ℚ)
      = (h : ℚ) * ((k : ℚ) - 1) * (2 * (k : ℚ) - 1)
        - 6 * (∑ r ∈ Finset.range k, (r : ℚ) * ((h * r / k : ℕ) : ℚ))
        - 3 * (∑ r ∈ Finset.range k, ((h * r % k : ℕ) : ℚ)) := by
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast, Int.cast_ofNat,
      Int.cast_one]
  rw [hcast]
  refine mul_left_cancel₀ hk0 ?_
  linear_combination -h6 - 6 * hq5 - (h : ℚ) * hS2

theorem natDiv_eq_card_filter {a b c : ℕ} (hb : 0 < b) (hc : a / b < c) :
    a / b = (Finset.filter (fun s => s * b ≤ a) (Finset.Ico 1 c)).card := by
  have hext : Finset.Ico 1 (a / b + 1) = Finset.filter (fun s => s * b ≤ a) (Finset.Ico 1 c) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      have hx : x ≤ a / b := by omega
      exact ⟨⟨h1, by omega⟩, (Nat.le_div_iff_mul_le hb).1 hx⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hx : x ≤ a / b := (Nat.le_div_iff_mul_le hb).2 h3
      exact ⟨h1, by omega⟩
  rw [← hext, Nat.card_Ico]
  exact (Nat.add_sub_cancel (a / b) 1).symm

theorem mul_le_mul_iff_div_succ_le {h k : ℕ} (hco : Nat.Coprime h k) (hh : 0 < h)
    {s : ℕ} (hs1 : 0 < s) (hsh : s < h) (r : ℕ) :
    s * k ≤ h * r ↔ k * s / h + 1 ≤ r := by
  have hne : s * k ≠ h * r := by
    intro heq
    have hdvd : h ∣ s * k := ⟨r, heq⟩
    exact absurd (Nat.le_of_dvd hs1 (hco.dvd_of_dvd_mul_right hdvd)) (by omega)
  constructor
  · intro hle
    by_contra hcon
    have hrψ : r ≤ k * s / h := Nat.lt_succ_iff.1 (not_le.1 hcon)
    have h4 : h * r ≤ h * (k * s / h) := Nat.mul_le_mul_left h hrψ
    have h5 : h * (k * s / h) ≤ k * s := by
      rw [mul_comm]
      exact Nat.div_mul_le_self (k * s) h
    exact hne (le_antisymm hle (by rw [mul_comm s k]; exact h4.trans h5))
  · intro hr1
    have h1 : k * s < h * (k * s / h) + h := by
      conv_lhs => rw [← Nat.div_add_mod (k * s) h]
      exact Nat.add_lt_add_left (Nat.mod_lt _ hh) _
    have h3 : h * (k * s / h + 1) ≤ h * r := Nat.mul_le_mul_left h hr1
    calc s * k = k * s := mul_comm s k
      _ ≤ h * (k * s / h) + h := h1.le
      _ = h * (k * s / h + 1) := by ring
      _ ≤ h * r := h3

theorem swap_count (h k : ℕ) (hco : Nat.Coprime h k) (hh : 0 < h) (hk : 0 < k) :
    2 * (∑ r ∈ Finset.range k, r * (h * r / k)) + (∑ s ∈ Finset.range h, (k * s / h) ^ 2)
      + (∑ s ∈ Finset.range h, (k * s / h)) + 2 * (∑ r ∈ Finset.range k, r)
    = 2 * h * (∑ r ∈ Finset.range k, r) := by

  have hA : (∑ r ∈ Finset.range k, r * (h * r / k))
      = ∑ s ∈ Finset.Ico 1 h, ∑ r ∈ Finset.range k, if s * k ≤ h * r then r else 0 := by
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hdiv : h * r / k < h := by
      rw [Nat.div_lt_iff_lt_mul hk]
      exact (Nat.mul_lt_mul_left hh).2 (Finset.mem_range.1 hr)
    calc r * (h * r / k)
        = r * (Finset.filter (fun s => s * k ≤ h * r) (Finset.Ico 1 h)).card := by
          rw [← natDiv_eq_card_filter hk hdiv]
      _ = (Finset.filter (fun s => s * k ≤ h * r) (Finset.Ico 1 h)).card * r := mul_comm _ _
      _ = ∑ s ∈ Finset.filter (fun s => s * k ≤ h * r) (Finset.Ico 1 h), r := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ s ∈ Finset.Ico 1 h, if s * k ≤ h * r then r else 0 := Finset.sum_filter _ _

  have hB : ∀ s ∈ Finset.Ico 1 h,
      (∑ r ∈ Finset.range k, if s * k ≤ h * r then r else 0)
        + (∑ r ∈ Finset.range (k * s / h + 1), r) = ∑ r ∈ Finset.range k, r := by
    intro s hs
    obtain ⟨hs1, hsh⟩ := Finset.mem_Ico.1 hs
    have hψ : k * s / h + 1 ≤ k := by
      have : k * s / h < k := by
        rw [Nat.div_lt_iff_lt_mul hh]
        exact (Nat.mul_lt_mul_left hk).2 hsh
      omega
    have hcond : ∀ r, (if s * k ≤ h * r then r else 0) = if k * s / h + 1 ≤ r then r else 0 := by
      intro r
      rcases Nat.lt_or_ge (h * r) (s * k) with hlt | hle
      · rw [if_neg (not_le.2 hlt), if_neg fun hcon =>
          absurd ((mul_le_mul_iff_div_succ_le hco hh hs1 hsh r).2 hcon) (not_le.2 hlt)]
      · rw [if_pos hle, if_pos ((mul_le_mul_iff_div_succ_le hco hh hs1 hsh r).1 hle)]
    rw [Finset.sum_congr rfl fun r _ => hcond r, ← Finset.sum_filter,
      Finset.range_eq_Ico, Finset.Ico_filter_le_of_left_le (Nat.zero_le _)]
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive (fun r => r) (Nat.zero_le _) hψ]
    ring

  have hC : (∑ r ∈ Finset.range k, r * (h * r / k))
      + (∑ s ∈ Finset.Ico 1 h, ∑ r ∈ Finset.range (k * s / h + 1), r)
      = (h - 1) * ∑ r ∈ Finset.range k, r := by
    rw [hA, ← Finset.sum_add_distrib, Finset.sum_congr rfl hB, Finset.sum_const,
      Nat.card_Ico, smul_eq_mul]

  have hD : ∀ m : ℕ, 2 * ∑ r ∈ Finset.range (m + 1), r = m ^ 2 + m := by
    intro m
    calc 2 * ∑ r ∈ Finset.range (m + 1), r
        = (∑ r ∈ Finset.range (m + 1), r) * 2 := mul_comm _ _
      _ = (m + 1) * ((m + 1) - 1) := Finset.sum_range_id_mul_two (m + 1)
      _ = (m + 1) * m := by rw [Nat.add_sub_cancel]
      _ = m ^ 2 + m := by ring

  have hzero : (k * 0 / h) = 0 := by simp
  have hIco : ∀ f : ℕ → ℕ, f 0 = 0 →
      (∑ s ∈ Finset.Ico 1 h, f s) = ∑ s ∈ Finset.range h, f s := by
    intro f hf
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hh, hf, zero_add, zero_add]
  have hsq : (∑ s ∈ Finset.Ico 1 h, (k * s / h) ^ 2) = ∑ s ∈ Finset.range h, (k * s / h) ^ 2 :=
    hIco _ (by simp)
  have hlin : (∑ s ∈ Finset.Ico 1 h, (k * s / h)) = ∑ s ∈ Finset.range h, (k * s / h) :=
    hIco _ (by simp)
  have htri : 2 * (∑ s ∈ Finset.Ico 1 h, ∑ r ∈ Finset.range (k * s / h + 1), r)
      = (∑ s ∈ Finset.Ico 1 h, (k * s / h) ^ 2) + ∑ s ∈ Finset.Ico 1 h, (k * s / h) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hD (k * s / h)
  have hfinal := congrArg (2 * ·) hC
  rw [mul_add, htri, hsq, hlin] at hfinal
  have h1 : h - 1 + 1 = h := by omega
  calc 2 * (∑ r ∈ Finset.range k, r * (h * r / k)) + (∑ s ∈ Finset.range h, (k * s / h) ^ 2)
        + (∑ s ∈ Finset.range h, (k * s / h)) + 2 * (∑ r ∈ Finset.range k, r)
      = 2 * ((h - 1) * ∑ r ∈ Finset.range k, r) + 2 * (∑ r ∈ Finset.range k, r) := by
        rw [← hfinal]; ring
    _ = 2 * ((h - 1 + 1) * ∑ r ∈ Finset.range k, r) := by ring
    _ = 2 * h * (∑ r ∈ Finset.range k, r) := by rw [h1]; ring

theorem dedekindSum_add_dedekindSum (h k : ℕ) (hh : 0 < h) (hk : 0 < k)
    (hco : Nat.Coprime h k) :
    dedekindSum h k + dedekindSum k h
      = ((h : ℚ) / k + (k : ℚ) / h + 1 / ((h : ℚ) * k)) / 12 - 1 / 4 := by
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hh0 : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'

  have e1 := six_mul_dedekindSum_sq h k hk
  have e2 := six_mul_dedekindSum_sq k h hh
  have hperm : (∑ r ∈ Finset.range k, ((h * r % k : ℕ) : ℚ)) = ∑ r ∈ Finset.range k, (r : ℚ) :=
    sum_range_mul_mod_of_coprime hco (fun n => (n : ℚ))
  have hperm' : (∑ s ∈ Finset.range h, ((k * s % h : ℕ) : ℚ)) = ∑ s ∈ Finset.range h, (s : ℚ) :=
    sum_range_mul_mod_of_coprime hco.symm (fun n => (n : ℚ))
  have hperm2 : (∑ r ∈ Finset.range k, ((h * r % k : ℕ) : ℚ) ^ 2)
      = ∑ r ∈ Finset.range k, (r : ℚ) ^ 2 :=
    sum_range_mul_mod_of_coprime hco (fun n => (n : ℚ) ^ 2)
  rw [hperm] at e1
  rw [hperm'] at e2

  have hdm : ∀ r : ℕ, (k : ℚ) * ((h * r / k : ℕ) : ℚ) + ((h * r % k : ℕ) : ℚ) = (h : ℚ) * r :=
    fun r => by exact_mod_cast Nat.div_add_mod (h * r) k
  have hdm' : ∀ s : ℕ, (h : ℚ) * ((k * s / h : ℕ) : ℚ) + ((k * s % h : ℕ) : ℚ) = (k : ℚ) * s :=
    fun s => by exact_mod_cast Nat.div_add_mod (k * s) h

  have e3 : (k : ℚ) * (∑ r ∈ Finset.range k, (r : ℚ) * ((h * r / k : ℕ) : ℚ))
      + (∑ r ∈ Finset.range k, (r : ℚ) * ((h * r % k : ℕ) : ℚ))
      = (h : ℚ) * ∑ r ∈ Finset.range k, (r : ℚ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by linear_combination (r : ℚ) * hdm r
  have e4 : (h : ℚ) * (∑ s ∈ Finset.range h, (s : ℚ) * ((k * s / h : ℕ) : ℚ))
      + (∑ s ∈ Finset.range h, (s : ℚ) * ((k * s % h : ℕ) : ℚ))
      = (k : ℚ) * ∑ s ∈ Finset.range h, (s : ℚ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by linear_combination (s : ℚ) * hdm' s

  have e5 : (h : ℚ) ^ 2 * (∑ r ∈ Finset.range k, (r : ℚ) ^ 2)
      = (k : ℚ) ^ 2 * (∑ r ∈ Finset.range k, ((h * r / k : ℕ) : ℚ) ^ 2)
        + 2 * (k : ℚ) * (∑ r ∈ Finset.range k, ((h * r / k : ℕ) : ℚ) * ((h * r % k : ℕ) : ℚ))
        + ∑ r ∈ Finset.range k, ((h * r % k : ℕ) : ℚ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by
      linear_combination (-((h : ℚ) * r + (k : ℚ) * ((h * r / k : ℕ) : ℚ)
        + ((h * r % k : ℕ) : ℚ))) * hdm r
  rw [hperm2] at e5

  have e6 : (h : ℚ) * (∑ r ∈ Finset.range k, (r : ℚ) * ((h * r / k : ℕ) : ℚ))
      = (k : ℚ) * (∑ r ∈ Finset.range k, ((h * r / k : ℕ) : ℚ) ^ 2)
        + ∑ r ∈ Finset.range k, ((h * r / k : ℕ) : ℚ) * ((h * r % k : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by
      linear_combination (-((h * r / k : ℕ) : ℚ)) * hdm r

  have e7 : (h : ℚ) * (∑ r ∈ Finset.range k, (r : ℚ))
      = (k : ℚ) * (∑ r ∈ Finset.range k, ((h * r / k : ℕ) : ℚ))
        + ∑ r ∈ Finset.range k, ((h * r % k : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by linear_combination (-1 : ℚ) * hdm r
  rw [hperm] at e7

  have e8 : 2 * (∑ s ∈ Finset.range h, (s : ℚ) * ((k * s / h : ℕ) : ℚ))
      + (∑ r ∈ Finset.range k, ((h * r / k : ℕ) : ℚ) ^ 2)
      + (∑ r ∈ Finset.range k, ((h * r / k : ℕ) : ℚ))
      + 2 * (∑ s ∈ Finset.range h, (s : ℚ))
      = 2 * (k : ℚ) * ∑ s ∈ Finset.range h, (s : ℚ) := by
    have h8 := congrArg (Nat.cast : ℕ → ℚ) (swap_count k h hco.symm hk hh)
    push_cast at h8
    linear_combination h8

  have e9 := two_mul_sum_range_natCast k
  have e10 := two_mul_sum_range_natCast h
  have e11 := six_mul_sum_range_natCast_sq k
  have e12 := six_mul_sum_range_natCast_sq h

  have hmain : 12 * (h : ℚ) ^ 2 * (k : ℚ) ^ 2 * (dedekindSum h k + dedekindSum k h)
      = (h : ℚ) ^ 3 * k + (h : ℚ) * (k : ℚ) ^ 3 + (h : ℚ) * k
        - 3 * (h : ℚ) ^ 2 * (k : ℚ) ^ 2 := by
    linear_combination 2 * (h : ℚ) ^ 2 * e1 + 2 * (k : ℚ) ^ 2 * e2 + 12 * (h : ℚ) ^ 2 * e3
      + 12 * (k : ℚ) ^ 2 * e4 + 6 * (h : ℚ) * e5 - 12 * (h : ℚ) * (k : ℚ) * e6
      - 6 * (h : ℚ) * (k : ℚ) * e7 - 6 * (h : ℚ) * (k : ℚ) ^ 2 * e8 - 3 * (h : ℚ) * (k : ℚ) * e9
      + (3 * (h : ℚ) * (k : ℚ) ^ 2 - 6 * (h : ℚ) * (k : ℚ) ^ 3) * e10
      + ((h : ℚ) ^ 3 + (h : ℚ)) * e11 + 2 * (k : ℚ) ^ 3 * e12
  have hRHS : ((h : ℚ) / k + (k : ℚ) / h + 1 / ((h : ℚ) * k)) / 12 - 1 / 4
      = ((h : ℚ) ^ 3 * k + (h : ℚ) * (k : ℚ) ^ 3 + (h : ℚ) * k
          - 3 * (h : ℚ) ^ 2 * (k : ℚ) ^ 2) / (12 * (h : ℚ) ^ 2 * (k : ℚ) ^ 2) := by
    field_simp
    ring
  rw [hRHS, eq_div_iff (by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hh0)) (pow_ne_zero 2 hk0))]
  linear_combination hmain

theorem exists_intCast_eq_twelve_mul_dedekindSum (d : ℤ) (c : ℕ) (hc : 0 < c) :
    ∃ t : ℤ, (t : ℚ) = 12 * c * dedekindSum d c := by
  rcases Int.natAbs_eq d with h | h
  · obtain ⟨z, hz⟩ := exists_intCast_eq_six_mul_dedekindSum d.natAbs c hc
    refine ⟨2 * z, ?_⟩
    rw [h]
    push_cast at hz ⊢
    linear_combination 2 * hz
  · obtain ⟨z, hz⟩ := exists_intCast_eq_six_mul_dedekindSum d.natAbs c hc
    refine ⟨-(2 * z), ?_⟩
    rw [h, dedekindSum_neg]
    push_cast at hz ⊢
    linear_combination -2 * hz

theorem twelve_mul_mul_dedekindSum_core {h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (hco : Nat.Coprime h k) :
    ∃ w : ℤ, 12 * (h : ℚ) * k * dedekindSum h k = (h : ℚ) ^ 2 + 1 + k * w := by
  obtain ⟨z, hz⟩ := exists_intCast_eq_six_mul_dedekindSum k h hh
  have hrec := dedekindSum_add_dedekindSum h k hh hk hco
  have hh0 : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine ⟨k - 3 * h - 2 * z, ?_⟩
  have hmul : 12 * (h : ℚ) * k * (dedekindSum h k + dedekindSum k h)
      = (h : ℚ) ^ 2 + (k : ℚ) ^ 2 + 1 - 3 * h * k := by
    rw [hrec]
    field_simp
    ring
  push_cast
  linear_combination hmul + 2 * (k : ℚ) * hz

theorem twelve_mul_mul_dedekindSum_eq_sq_add_one_add_mul (d : ℤ) (c : ℕ) (hc : 0 < c)
    (hco : Int.gcd d c = 1) :
    ∃ w : ℤ, 12 * (d : ℚ) * c * dedekindSum d c = (d : ℚ) ^ 2 + 1 + c * w := by
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.2 hc.ne') with h1 | h2
  ·
    refine ⟨-(d ^ 2 + 1), ?_⟩
    rw [← h1, dedekindSum_one_right]
    push_cast
    ring
  ·
    have hc0 : (c : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hc.ne'
    have hcpos : (0 : ℤ) < c := Int.natCast_pos.2 hc
    set q : ℤ := d / c with hq
    set r : ℤ := d % c with hr
    have hdqr : d = c * q + r := (Int.mul_ediv_add_emod d c).symm
    have hr0 : 0 ≤ r := Int.emod_nonneg d hc0
    have hrc : r < c := Int.emod_lt_of_pos d hcpos
    have hrne : r ≠ 0 := by
      intro h0
      have hdvd : (c : ℤ) ∣ d := ⟨q, by rw [hdqr, h0, add_zero]⟩
      have hg : c ∣ Int.gcd d c := Int.dvd_gcd hdvd dvd_rfl
      rw [hco] at hg
      have := Nat.le_of_dvd one_pos hg
      omega
    set rn : ℕ := r.toNat with hrn
    have hrcast : (rn : ℤ) = r := Int.toNat_of_nonneg hr0
    have hrnpos : 0 < rn := by omega
    have hrnc : rn < c := by omega
    have hcor : Nat.Coprime rn c := by
      have hg1 : Int.gcd r c = 1 := by
        have hg2 : Int.gcd (r + q * c) c = 1 := by
          rw [show r + q * c = c * q + r from by ring, ← hdqr]; exact hco
        rwa [Int.gcd_comm, Int.gcd_add_mul_right_right, Int.gcd_comm] at hg2
      rwa [← hrcast, Int.gcd_natCast_natCast] at hg1
    obtain ⟨w0, hw0⟩ := twelve_mul_mul_dedekindSum_core hrnpos hc hcor
    obtain ⟨t, ht⟩ := exists_intCast_eq_twelve_mul_dedekindSum rn c hc
    have hper : dedekindSum d c = dedekindSum rn c := by
      have hd2 : d = (rn : ℤ) + q * c := by rw [hrcast, hdqr]; ring
      rw [hd2, dedekindSum_add_mul]
    refine ⟨q * t + w0 - c * q ^ 2 - 2 * q * rn, ?_⟩
    rw [hper]
    have hd' : (d : ℚ) = (c : ℚ) * (q : ℚ) + (rn : ℚ) := by
      have : ((c * q + (rn : ℤ) : ℤ) : ℚ) = (d : ℚ) := by
        rw [hrcast, ← hdqr]
      push_cast at this
      linarith [this]
    push_cast
    rw [hd']
    linear_combination hw0 - (q : ℚ) * (c : ℚ) * ht

end RNotes.Upstream.DedekindSum


