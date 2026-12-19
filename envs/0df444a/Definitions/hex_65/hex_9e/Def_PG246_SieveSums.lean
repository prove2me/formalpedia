-- Prove2me | Definitions.hex_65.hex_9e.Def_PG246_SieveSums
-- name    : PG246_SieveSums
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:42:17.052332+00:00
-- url     : https://prove2.me/theorems/659e29b8-5532-591f-a6e7-39aa07421d7b
-- title:
--   Maynard sieve sums, admissibility and compatible residue classes
-- statement:
--   For a finite tuple of shifts the Maynard weight squares a divisor sum. The two sieve sums measure its mass and its prime-weighted mass on a residue class. Admissibility provides a compatible residue class at each scale by the Chinese remainder theorem.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/Sieve/Sums.lean and NumberTheory/Compatibility.lean with their prerequisites, combined without blueprint tags.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.FinEnum
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.ChineseRemainder

/- PrimeGapsTheory.Sieve.PermissibleSupport.FunctionD0 -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # The `W`-trick threshold `D₀`

The triple logarithm `D₀ N = log (log (log N))`, which cuts off the primes entering the sieve
modulus `W`, together with its monotonicity and growth properties.

## Main definitions

* `PrimeGaps.D₀`: the threshold `D₀ N = log (log (log N))`.
-/


open Real

namespace PrimeGaps

/-- `D₀ N = log (log (log N))`, the triple-logarithm `W`-trick threshold. -/
noncomputable def D₀ (N : ℝ) : ℝ := log (log (log N))

lemma D₀_le_self {N : ℝ} (hN : rexp 1 ≤ N) : D₀ N ≤ N := by
  unfold D₀
  have h : 1 ≤ log N := by grw [← log_exp 1, hN]
  grind [log_le_self, log_nonneg, exp_nonneg]

lemma D₀_le_self_iff {N M : ℝ} (hN : rexp 1 < N) : D₀ N ≤ M ↔ N ≤ rexp (rexp (rexp M)) := by
  unfold D₀
  have h : 1 < log N := by
    rw [← log_exp 1]
    exact log_lt_log (exp_pos 1) hN
  grind [log_le_iff_le_exp, log_pos, exp_pos]

/-- Past the triple exponential threshold `rexp (rexp (rexp M)) + 1`, the triple logarithm `D₀`
exceeds `M`. -/
lemma lt_D₀_of_le {M x : ℝ} (hx : rexp (rexp (rexp M)) + 1 ≤ x) : M < D₀ x := by
  have hxe : rexp 1 < x := (exp_le_exp.mpr (one_le_exp (exp_pos M).le)).trans_lt (by linarith)
  by_contra hle
  linarith [(D₀_le_self_iff hxe).mp (not_lt.mp hle)]

attribute [local grind .] log_pos Set.MapsTo log_exp in
attribute [local grind =_] exp_zero in
lemma D₀_strictMonoOn : StrictMonoOn D₀ (Set.Ioi (rexp 1)) := by
  change StrictMonoOn (log ∘ log ∘ log) (Set.Ioi (rexp 1))
  refine strictMonoOn_log.comp (strictMonoOn_log.comp (strictMonoOn_log.mono ?_) ?_) ?_
  · simpa using exp_nonneg _
  · grind [exp_lt_exp.2 zero_lt_one]
  · grind [log_lt_log (exp_pos 1)]

lemma _root_.Real.log_even : Function.Even log := log_neg_eq_log

lemma D₀_even : Function.Even D₀ := by
  change Function.Even (log ∘ log ∘ log)
  exact (log_even.left_comp _).left_comp _

end PrimeGaps
end

/- PrimeGapsTheory.Sieve.PermissibleSupport.FunctionW -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-! # The sieve modulus `W`

The modulus used in the `W`-trick: the product of all primes up to `D₀ N`, together with its
basic divisibility properties and the size bound `W N ≤ (log (log N)) ^ 2`.

## Main definitions

* `PrimeGaps.sieveModulus` — the modulus `W N = ∏_{p ≤ D₀ N} p`, with scoped notation `W`.

## Main results

* `PrimeGaps.lem_W_size` — eventually in `N`, `W N ≤ (log (log N)) ^ 2`.
-/


namespace PrimeGaps

variable {N : ℕ}

open Real Chebyshev Finset

/-- `W` is shorthand for $$\prod_{p \le D_0,\ p \text{ prime}} p$$.

To enable `W` notation, do `open scoped PrimeGaps.sieveModulus`. -/
noncomputable abbrev sieveModulus (N : ℕ) : ℕ := primorial ⌊D₀ N⌋₊

@[inherit_doc] scoped[PrimeGaps.sieveModulus] notation "W" => sieveModulus

open sieveModulus

lemma W_def : W = primorial ∘ Nat.floor ∘ D₀ ∘ Nat.cast := rfl

lemma W_eq_primorial_D₀ : W N = primorial ⌊D₀ N⌋₊ := rfl

lemma W_eq_prod_primes_le : W N = ∏ p ∈ range (⌊D₀ N⌋₊ + 1) with p.Prime, p := rfl

lemma W_eq_prod_Icc_two_D₀ : W N = ∏ p ∈ Finset.Icc 2 ⌊D₀ N⌋₊ with p.Prime, p := by
  rw [W_eq_prod_primes_le]
  congr 1
  ext p
  simp only [mem_filter, mem_range, Order.lt_add_one_iff, mem_Icc, and_congr_left_iff, iff_and_self]
  exact fun hp _ ↦ hp.two_le

lemma W_zero : W 0 = 1 := by simp [W_eq_prod_primes_le, Nat.not_prime_zero, D₀]

lemma W_pos : 0 < W N := primorial_pos ⌊D₀ N⌋₊

lemma W_ne_zero : W N ≠ 0 := Nat.pos_iff_ne_zero.mp W_pos

lemma one_le_totient_W : (1 : ℝ) ≤ ((W N).totient : ℝ) := mod_cast Nat.totient_pos.mpr W_pos

lemma totient_W_pos : (0 : ℝ) < ((W N).totient : ℝ) := zero_lt_one.trans_le one_le_totient_W

lemma _root_.Nat.Prime.dvd_W_iff_le_D₀ {p : ℕ} (hp : p.Prime) : p ∣ W N ↔ p ≤ D₀ N := by
  rw [W_eq_primorial_D₀, hp.dvd_primorial_iff]
  exact Nat.le_floor_iff' hp.ne_zero

lemma real_log_W_eq_theta_D₀ : Real.log (W N) = θ (D₀ N) := by
  rw [theta_eq_log_primorial, W_eq_primorial_D₀]

lemma W_squarefree : Squarefree (W N) := squarefree_primorial ⌊D₀ N⌋₊

@[grind .]
private lemma _root_.Real.log_four_le_two : log 4 ≤ 2 := by
  have h4 : (4 : ℝ) = 2 * 2 := by norm_num
  rw [log_le_iff_le_exp (by positivity), h4]
  exact two_mul_le_exp (x := 2)

attribute [local grind =] log_exp log_rpow log_pow in
attribute [local grind .] exp_pos log_nonneg MulPosMono.mul_le_mul_of_nonneg_right in
theorem lem_W_size : ∀ᶠ N in Filter.atTop, (W N : ℝ) ≤ (log (log N)) ^ 2 := by
  -- The bound holds once `log (log N) ≥ 1`, i.e. `N ≥ exp (exp 1)`.
  filter_upwards [Filter.eventually_ge_atTop ⌈rexp (rexp 1)⌉₊] with N hN
  rw [Nat.ceil_le] at hN
  have ht1 : (1 : ℝ) ≤ log (log N) := by grind [log_le_log (by grind) (log_le_log (exp_pos _) hN)]
  have hD₀ : (0 : ℝ) ≤ D₀ N := by unfold D₀; exact Real.log_nonneg ht1
  grw [W_eq_primorial_D₀, ← rpow_natCast, primorial_le_four_pow, Nat.cast_pow, ← rpow_natCast,
      rpow_le_rpow_of_exponent_le (by grind) (Nat.floor_le hD₀), rpow_natCast,
      ← log_le_log_iff (by positivity) (pow_pos (by positivity) 2)]
  unfold D₀
  grind [mul_comm]

end PrimeGaps
end

/- PrimeGapsTheory.Sieve.Sums -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/






/-! # Sums `S₁` and `S₂` and related definitions

Setup for Maynard's proof of bounded gaps between primes: the sieve weight `w n` attached to an
admissible tuple `h : Fin k → ℕ` with coefficients `l`, together with the two principal sums `S₁`
and `S₂` over the integers `n ∈ (N, 2N]` lying in a fixed residue class `n ≡ v₀ [MOD W N]`.

## Main definitions

* `PrimeGaps.weight` — the sieve weight `w n`, with scoped notation `w`.
* `PrimeGaps.S₁` — the denominator sum `∑_n w_n`.
* `PrimeGaps.S₂` — the numerator sum `∑_n #{i : n + h i prime} * w_n`.
* `PrimeGaps.S₂m` — the `m`-th component of `S₂`.

## Main results

* `PrimeGaps.sum_S₂m_eq_S₂` — `S₂` decomposes as the sum `∑_m S₂m`.
-/


open Finset
open scoped PrimeGaps.sieveModulus

namespace PrimeGaps

/-- The weight `w := (∑_{∀ i, d_i ∣ n + h_i}, λ_d) ^ 2`. -/
def weight {k : ℕ} (h : Fin k → ℕ) (l : (Fin k → ℕ) → ℝ) (n : ℕ) : ℝ :=
  (∑ d ∈ Fintype.piFinset fun i ↦ (n + h i).divisors, l d) ^ 2

/-- The notation `w` denotes the sieve weight `weight`. -/
scoped notation "w" => weight

/-- The denominator sum `S₁ = ∑_n w_n`, taken over the integers
`n ∈ (N, 2N]` in the fixed residue class `n ≡ v₀ [MOD W N]`. -/
noncomputable def S₁ {k : ℕ} (h : Fin k → ℕ) (l : (Fin k → ℕ) → ℝ) (N : ℕ) (w₀ : ZMod (W N)) : ℝ :=
  ∑ n ∈ Ioc N (2 * N) with (n : ℕ) = w₀, weight h l n

/-- The numerator sum `S₂ = ∑_n #{i : n + h i prime} * w_n`, weighting each `n`
(over the same range and residue class as `S₁`) by the number of indices `i`
for which `n + h i` is prime. By `sum_S₂m_eq_S₂` it splits as `∑_m S₂m`. -/
noncomputable def S₂ {k : ℕ} (h : Fin k → ℕ) (l : (Fin k → ℕ) → ℝ) (N : ℕ) (w₀ : ZMod (W N)) : ℝ :=
  ∑ n ∈ Ioc N (2 * N) with (n : ℕ) = w₀, #{i | (n + h i).Prime} * weight h l n

/-- The `m`-th piece of `S₂`: `S₂m m = ∑_n w_n · 𝟙[n + h m prime]`, summing the
weight `w_n` (over the same range and residue class as `S₁`) only over those
`n` for which `n + h m` is prime. -/
noncomputable def S₂m {k : ℕ} (h : Fin k → ℕ) (l : (Fin k → ℕ) → ℝ)
    (N : ℕ) (w₀ : ZMod (W N)) (m : Fin k) : ℝ :=
  ∑ n ∈ Ioc N (2 * N) with (n : ℕ) = w₀, (if (n + h m).Prime then 1 else 0) * weight h l n

variable {k : ℕ} {h : Fin k → ℕ} {l : (Fin k → ℕ) → ℝ} {n N : ℕ} {w₀ : ZMod (W N)}

lemma w_nonneg : 0 ≤ w h l n := sq_nonneg _

theorem sum_S₂m_eq_S₂ : ∑ m, S₂m h l N w₀ m = S₂ h l N w₀ := by
  simp_rw +singlePass [S₂, S₂m, sum_comm]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [card_eq_sum_ones, sum_filter, Nat.cast_sum, sum_mul]
  norm_cast

end PrimeGaps
end

/- PrimeGapsTheory.NumberTheory.Admissible -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/








/-!
# Admissibility of a set of natural numbers

## Main definitions

* `Finset.Admissible`: `S : Finset ℕ` is said to be admissible if, across `n : ℕ`, the products
  `∏ i ∈ S, (n + i)` have no fixed prime divisor. This is a central idea in the study of bounded
  gaps between primes. We make a `Decidable` instance for it in this file.
* `Finset.diameter`: the difference between the largest and the smallest element of a finite set.

## Main results

* `Finset.admissible_iff_le_card`: admissibility reduces to a finite check over the primes
  `p ≤ #H`.
* `PrimeGaps.admissible_H105`: `PrimeGaps.H105` is an admissible 105-tuple of diameter 600.
-/


namespace Finset

/-- A finite set `H` of natural numbers is *admissible* if, for every prime `p`,
there exists a residue class `a : ZMod p` which is missed by the image of `H` in
`ZMod p`. -/
def Admissible (H : Finset ℕ) : Prop := ∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ h ∈ H, ¬ (h ≡ a [MOD p])

lemma admissible_def (H : Finset ℕ) :
    H.Admissible ↔ ∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ h ∈ H, ¬ (h ≡ a [MOD p]) := .rfl

lemma admissible_iff_forall_prime_exists_lt_forall_not_modEq (H : Finset ℕ) : H.Admissible ↔
    ∀ p : ℕ, p.Prime → ∃ a < p, ∀ h ∈ H, ¬ (h ≡ a [MOD p]) := by
  rw [admissible_def]
  refine ⟨fun hyp p hp ↦ ?_, fun hyp p hp ↦ (hyp p hp).imp fun _ ha ↦ ha.2⟩
  obtain ⟨a, ha⟩ := hyp p hp
  exact ⟨a % p, Nat.mod_lt _ hp.pos, fun h hh hmod ↦ ha h hh (hmod.trans (Nat.mod_modEq a p))⟩

theorem Admissible.exists_lt_forall_not_modEq {H : Finset ℕ} (h : H.Admissible)
    {p : ℕ} (hp : p.Prime) : ∃ a < p, ∀ h ∈ H, ¬ (h ≡ a [MOD p]) :=
  (admissible_iff_forall_prime_exists_lt_forall_not_modEq H).mp h p hp

lemma admissible_iff_forall_prime_exists_lt_mod_ne (H : Finset ℕ) : H.Admissible ↔
    ∀ p : ℕ, p.Prime → ∃ a < p, ∀ h ∈ H, h % p ≠ a := by
  rw [admissible_iff_forall_prime_exists_lt_forall_not_modEq]
  exact forall₂_congr fun p hp ↦ exists_congr fun a ↦ by grind [Nat.ModEq, Nat.mod_eq_of_lt]

lemma admissible_iff_forall_prime_exists_ZMod_nequiv (H : Finset ℕ) : H.Admissible ↔
    ∀ p : ℕ, p.Prime → ∃ a : ZMod p, ∀ h ∈ H, (h : ZMod p) ≠ a := by
  simp_rw [admissible_def, ← ZMod.natCast_eq_natCast_iff]
  refine forall₂_congr fun p hp ↦ ?_
  have := NeZero.mk hp.ne_zero
  rw [(ZMod.natCast_zmod_surjective (n := p)).exists]

/-- Any subset of an admissible finset is admissible. -/
theorem Admissible.subset {H₂ : Finset ℕ} (hH₂ : H₂.Admissible) {H₁ : Finset ℕ}
    (hsub : H₁ ⊆ H₂) : H₁.Admissible := fun p hp ↦
  (hH₂ p hp).imp fun _ ha h hh ↦ ha h (hsub hh)

/-- The diameter of a finite set `H` of natural numbers is the difference between its largest and
smallest elements. -/
def diameter (H : Finset ℕ) : ℕ := H.sup id - H.min.getD 0

/-- For `𝓗 = {h₁ < ⋯ < h_k}`, `diam(𝓗) = h_k − h₁`. -/
theorem diameter_eq_max_sub_min {H : Finset ℕ} (h : H.Nonempty) :
    H.diameter = H.max' h - H.min' h := by
  rw [diameter, ← sup'_eq_sup h, ← max'_eq_sup' H h, ← coe_min' h]
  norm_cast

section ReductionAndDecidability

/-- **Reduction lemma.** If a set of natural numbers has cardinality less than a prime `p`, then it
misses some residue class modulo `p`. -/
theorem exists_lt_forall_mod_ne_of_card_lt {H : Finset ℕ} {p : ℕ}
    (hpk : #H < p) : ∃ a < p, ∀ h ∈ H, h % p ≠ a := by
  have := NeZero.mk (n := p) (by grind)
  have himg : #(H.image ((↑) : ℕ → ZMod p)) < #(univ : Finset (ZMod p)) := by
    rw [card_univ, ZMod.card]
    exact card_image_le.trans_lt hpk
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card himg
  refine ⟨a.val, a.val_lt, fun h hh heq ↦ ha (mem_image.mpr ⟨h, hh, ?_⟩)⟩
  rwa [← (ZMod.val_injective p).eq_iff, ZMod.val_natCast]

/-- **Reduction to a finite check.** Admissibility of `H : Finset ℕ` is equivalent to the bounded
condition that for each prime `p ≤ #H` some residue class mod `p` is missed by `H`. The reduction
uses `Finset.exists_lt_forall_mod_ne_of_card_lt` to handle primes `p > H.card` automatically. -/
theorem admissible_iff_le_card (H : Finset ℕ) :
    H.Admissible ↔ ∀ p ≤ #H, p.Prime → ∃ a < p, ∀ x ∈ H, x % p ≠ a := by
  rw [admissible_iff_forall_prime_exists_lt_mod_ne]
  refine ⟨fun hadm _ _ hp ↦ hadm _ hp, fun h p hp ↦ ?_⟩
  by_cases hpcard : #H < p
  · exact exists_lt_forall_mod_ne_of_card_lt hpcard
  · exact h p (not_lt.mp hpcard) hp

instance instDecidablePredAdmissible : DecidablePred Admissible :=
  fun H ↦ decidable_of_iff' _ (admissible_iff_le_card H)

end ReductionAndDecidability

end Finset

open Finset

namespace PrimeGaps

/-- The set `{0, 2, 6, 8, 12}`. -/
def H5 : Finset ℕ := {0, 2, 6, 8, 12}

@[simp] theorem admissible_H5 : H5.Admissible := by decide

@[simp] theorem diameter_H5 : H5.diameter = 12 := rfl

@[simp] theorem card_H5 : #H5 = 5 := rfl

end PrimeGaps
end

/- PrimeGapsTheory.NumberTheory.Compatibility -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/






/-! # Compatible residues for the `W`-trick

A residue `v₀` is compatible with a finite set `H` modulo `W` when `v₀ + h` is coprime to `W`
for every `h ∈ H`. For an admissible `H` such a residue always exists below `W N`, which is what
makes the `W`-trick available.

## Main definitions

* `Finset.CompatibleWith`: `H.CompatibleWith W v₀` says `v₀ + h` is coprime to `W` for `h ∈ H`.

## Main results

* `Finset.Admissible.exists_compatibleWith`: an admissible `H` admits a compatible `v₀ < W N`.

## Implementation notes

The arguments of `Finset.CompatibleWith` are ordered so that, for fixed `H` and `W`, the partial
application `H.CompatibleWith W` is a predicate on `ℕ`.
-/


open PrimeGaps

namespace Finset

/-- A natural number `v₀` is *compatible* with some finite set `H` of natural numbers with respect
to some natural number `W` if `v₀ + h` is coprime to `W` for all `h ∈ H`.

`H.CompatibleWith W v₀` should be read as "`v₀` is compatible with `H` with respect to `W`." -/
def CompatibleWith (H : Finset ℕ) (W : ℕ) (v₀ : ℕ) : Prop := ∀ h ∈ H, (v₀ + h).Coprime W

lemma compatibleWith_iff_forall_coprime (H : Finset ℕ) (W : ℕ) (v₀ : ℕ) :
    H.CompatibleWith W v₀ ↔ ∀ h ∈ H, (v₀ + h).Coprime W := .rfl

lemma compatibleWith_iff_forall_gcd_eq_one (H : Finset ℕ) (W : ℕ) (v₀ : ℕ) :
    CompatibleWith H W v₀ ↔ ∀ h ∈ H, (v₀ + h).gcd W = 1 := .rfl

end Finset

open Nat Finset

namespace Finset.Admissible

open scoped sieveModulus

lemma exists_compatibleWith {H : Finset ℕ} (h_admissible : Admissible H) (N : ℕ) :
    ∃ v₀ < W N, H.CompatibleWith (W N) v₀ := by
  let S := {p ∈ range (⌊D₀ N⌋₊ + 1) | p.Prime}
  choose! v hvmem hvnot using
    fun p (hp : p ∈ S) ↦ h_admissible.exists_lt_forall_not_modEq (mem_filter.mp hp).2
  let cr := Nat.chineseRemainderOfFinset (fun p ↦ p - v p) id S
    (fun _ hp ↦ (mem_filter.mp hp).2.ne_zero)
    (fun _ hp _ hq h ↦ (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr h)
  refine ⟨(cr : ℕ) % W N, Nat.mod_lt _ W_pos, fun h hh ↦ ?_⟩
  rw [W_eq_prod_primes_le, Nat.coprime_prod_right_iff]
  intro p hp
  rw [Nat.coprime_comm, (mem_filter.mp hp).2.coprime_iff_not_dvd, ← Nat.modEq_zero_iff_dvd]
  intro hv₀
  refine hvnot p hp h (mem_coe.mp hh) (Nat.ModEq.add_left_cancel' (p - v p) ?_)
  calc p - v p + h
      ≡ (cr : ℕ) + h [MOD p] := (cr.property p hp).symm.add_right h
    _ ≡ (cr : ℕ) % W N + h [MOD p] := by
        refine ((Nat.mod_modEq (cr : ℕ) (W N)).of_dvd ?_).symm.add_right h
        rw [W_eq_prod_primes_le]
        exact Finset.dvd_prod_of_mem _ hp
    _ ≡ 0 [MOD p] := hv₀
    _ ≡ p - v p + v p [MOD p] := by
        simp [Nat.sub_add_cancel (hvmem p hp).le, Nat.ModEq]

/-- An admissible tuple has, in each modulus `W N`, a residue whose shift by every coordinate is
coprime to `W N`. -/
lemma exists_zmod_gcd_eq_one {k : ℕ} {h : Fin k → ℕ}
    (h_admissible : Admissible (Finset.image h Finset.univ)) (N : ℕ) :
    ∃ v : ZMod (W N), ∀ i, ((v.val : ℤ) + h i).gcd (W N) = 1 := by
  obtain ⟨v₀, hlt, hcompat⟩ := h_admissible.exists_compatibleWith N
  refine ⟨(v₀ : ZMod (W N)), fun i ↦ ?_⟩
  have hco : (v₀ + h i).Coprime (W N) :=
    hcompat (h i) (Finset.mem_image_of_mem h (Finset.mem_univ i))
  have hcast : ((v₀ : ℤ) + (h i : ℤ)) = ((v₀ + h i : ℕ) : ℤ) := by push_cast; ring
  rwa [ZMod.val_natCast_of_lt hlt, hcast, Int.gcd_natCast_natCast]

end Finset.Admissible
end


