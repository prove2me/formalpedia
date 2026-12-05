-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_2_2_p03
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T02:28:22.739082+00:00
-- url     : https://prove2.me/submissions/e69cd118-065c-44f3-857d-e8107dd6c6fd

import Definitions.hex_7b.hex_b4.Def_RamanujanLostNotebook_PartI_ch01_ch1P
import Definitions.hex_c7.hex_eb.Def_RamanujanLostNotebook_PartI_ch01_ch1Q
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Mathlib

set_option linter.all false
set_option linter.deprecated false

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Analytic q-Pochhammer interface

The raw value is Lean-total, as are Mathlib's `tprod` and division. Source
theorems must carry the `HasProd`, nonzero, and summability facts that give
these values their intended analytic meaning.
-/

namespace RNotes

/-- The factors in `(a;q)_∞`. -/
def qPochhammerFactor (a q : ℂ) (n : ℕ) : ℂ :=
  1 - a * q ^ n

/-- Raw infinite q-Pochhammer value. This definition alone asserts no convergence. -/
noncomputable def qPochhammerInfinity (a q : ℂ) : ℂ :=
  ∏' n : ℕ, qPochhammerFactor a q n



/-- The raw `tprod` has the intended meaning at these parameters. -/
def QPochhammerConverges (a q : ℂ) : Prop :=
  HasProd (qPochhammerFactor a q) (qPochhammerInfinity a q)

/-- The product `(a;q)_∞` converges for every `a` when `‖q‖ < 1`. -/
theorem qPochhammer_converges (a q : ℂ) (hq : ‖q‖ < 1) :
    QPochhammerConverges a q := by
  have hgeom : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hnorm : Summable (fun n : ℕ => ‖-(a * q ^ n)‖) := by
    convert hgeom.mul_left ‖a‖ using 1 <;> (try rfl)
    ext n
    simp [norm_pow]
  have hprod : Multipliable (fun n : ℕ => (1 : ℂ) + -(a * q ^ n)) :=
    multipliable_one_add_of_summable hnorm
  have hfac : qPochhammerFactor a q = fun n : ℕ => (1 : ℂ) + -(a * q ^ n) := by
    funext n
    simp [qPochhammerFactor, sub_eq_add_neg]
  unfold QPochhammerConverges qPochhammerInfinity
  rw [hfac]
  exact hprod.hasProd



/-! ## Elementary product algebra -/









end RNotes

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Ramanujan's direct two-parameter theta function

The direct exponent convention avoids square-root choices when translating
`f(a,b)` into a `q,z` theta parametrization.
-/

namespace RNotes

open Filter Topology

/-- Exponent of `a` in the `n`th bilateral term of Ramanujan's `f(a,b)`. -/
def thetaForwardExponent (n : ℤ) : ℕ :=
  Int.toNat (n * (n + 1) / 2)

/-- Exponent of `b` in the `n`th bilateral term of Ramanujan's `f(a,b)`. -/
def thetaBackwardExponent (n : ℤ) : ℕ :=
  Int.toNat (n * (n - 1) / 2)

def ramanujanThetaTerm (a b : ℂ) (n : ℤ) : ℂ :=
  a ^ thetaForwardExponent n * b ^ thetaBackwardExponent n

/-- Raw bilateral sum. Public analytic theorems also require `ThetaSummable`. -/
noncomputable def ramanujanTheta (a b : ℂ) : ℂ :=
  ∑' n : ℤ, ramanujanThetaTerm a b n

def ThetaSummable (a b : ℂ) : Prop :=
  Summable (ramanujanThetaTerm a b)

/-! ## Unilateral decomposition and convergence -/

/-- Integer-valued form of the forward triangular exponent. -/
def thetaForwardInteger (n : ℤ) : ℤ :=
  n * (n + 1) / 2

/-- Integer-valued form of the backward triangular exponent. -/
def thetaBackwardInteger (n : ℤ) : ℤ :=
  n * (n - 1) / 2

theorem thetaForwardInteger_nonneg (n : ℤ) : 0 ≤ thetaForwardInteger n := by
  apply Int.ediv_nonneg _ (by norm_num)
  by_cases hn : 0 ≤ n
  · exact mul_nonneg hn (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem thetaBackwardInteger_nonneg (n : ℤ) : 0 ≤ thetaBackwardInteger n := by
  apply Int.ediv_nonneg _ (by norm_num)
  by_cases hn : 0 ≤ n
  · by_cases hz : n = 0
    · simp [hz]
    · exact mul_nonneg hn (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem thetaForwardExponent_cast (n : ℤ) :
    ((thetaForwardExponent n : ℕ) : ℤ) = thetaForwardInteger n :=
  Int.toNat_of_nonneg (thetaForwardInteger_nonneg n)

theorem thetaBackwardExponent_cast (n : ℤ) :
    ((thetaBackwardExponent n : ℕ) : ℤ) = thetaBackwardInteger n :=
  Int.toNat_of_nonneg (thetaBackwardInteger_nonneg n)

@[simp] theorem thetaForwardExponent_natCast (n : ℕ) :
    thetaForwardExponent (n : ℤ) = n * (n + 1) / 2 := by
  have hnonneg :
      (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) + 1) / 2 :=
    Int.ediv_nonneg (mul_nonneg (by omega) (by omega)) (by norm_num)
  apply Int.ofNat_inj.mp
  rw [show ((thetaForwardExponent (n : ℤ) : ℕ) : ℤ) =
      (n * ((n : ℤ) + 1) / 2).toNat by rfl]
  rw [Int.toNat_of_nonneg hnonneg]
  simp

@[simp] theorem thetaBackwardExponent_natCast (n : ℕ) :
    thetaBackwardExponent (n : ℤ) = n * (n - 1) / 2 := by
  have hprod : (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) := by
    by_cases hn : n = 0
    · simp [hn]
    · exact mul_nonneg (by omega) (by omega)
  have hnonneg :
      (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) / 2 :=
    Int.ediv_nonneg hprod (by norm_num)
  apply Int.ofNat_inj.mp
  rw [show ((thetaBackwardExponent (n : ℤ) : ℕ) : ℤ) =
      (n * ((n : ℤ) - 1) / 2).toNat by rfl]
  rw [Int.toNat_of_nonneg hnonneg]
  cases n <;> simp

@[simp] theorem thetaForwardExponent_neg_natCast (n : ℕ) :
    thetaForwardExponent (-(n : ℤ)) = n * (n - 1) / 2 := by
  have hprod : (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) := by
    by_cases hn : n = 0
    · simp [hn]
    · exact mul_nonneg (by omega) (by omega)
  have hnonneg :
      (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) / 2 :=
    Int.ediv_nonneg hprod (by norm_num)
  apply Int.ofNat_inj.mp
  rw [show ((thetaForwardExponent (-(n : ℤ)) : ℕ) : ℤ) =
      ((-(n : ℤ)) * (-(n : ℤ) + 1) / 2).toNat by rfl]
  have heq :
      (-(n : ℤ)) * (-(n : ℤ) + 1) / 2 =
        (n : ℤ) * ((n : ℤ) - 1) / 2 := by
    congr 1
    ring
  rw [heq, Int.toNat_of_nonneg hnonneg]
  cases n <;> simp

@[simp] theorem thetaBackwardExponent_neg_natCast (n : ℕ) :
    thetaBackwardExponent (-(n : ℤ)) = n * (n + 1) / 2 := by
  have hnonneg :
      (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) + 1) / 2 :=
    Int.ediv_nonneg (mul_nonneg (by omega) (by omega)) (by norm_num)
  apply Int.ofNat_inj.mp
  rw [show ((thetaBackwardExponent (-(n : ℤ)) : ℕ) : ℤ) =
      ((-(n : ℤ)) * (-(n : ℤ) - 1) / 2).toNat by rfl]
  have heq :
      (-(n : ℤ)) * (-(n : ℤ) - 1) / 2 =
        (n : ℤ) * ((n : ℤ) + 1) / 2 := by
    congr 1
    ring
  rw [heq, Int.toNat_of_nonneg hnonneg]
  simp

/-- One unilateral tail of a direct Ramanujan theta series. -/
def thetaNatTerm (c q : ℂ) (n : ℕ) : ℂ :=
  c ^ n * q ^ Nat.choose n 2

theorem choose_two_succ (n : ℕ) :
    Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
  rw [show 2 = Nat.succ 1 by rfl, Nat.choose_succ_succ]
  simp [Nat.choose_one_right, Nat.add_comm]

theorem forward_triangular_eq_choose_add (n : ℕ) :
    n * (n + 1) / 2 = Nat.choose n 2 + n := by
  calc
    n * (n + 1) / 2 = Nat.choose (n + 1) 2 := by
      rw [Nat.choose_two_right]
      simp [Nat.mul_comm]
    _ = Nat.choose n 2 + n := choose_two_succ n

theorem thetaNatTerm_succ (c q : ℂ) (n : ℕ) :
    thetaNatTerm c q (n + 1) = (c * q ^ n) * thetaNatTerm c q n := by
  rw [thetaNatTerm, thetaNatTerm, choose_two_succ, pow_succ, pow_add]
  ring

/--
The quadratic unilateral tail is summable for `‖q‖ < 1`.

This is the elementary ratio estimate used for both tails of `f(a,b)`.
-/
theorem summable_thetaNatTerm (c q : ℂ) (hq : ‖q‖ < 1) :
    Summable (thetaNatTerm c q) := by
  refine summable_of_ratio_norm_eventually_le (by norm_num : (1 / 2 : ℝ) < 1) ?_
  have hqpow : Tendsto (fun n : ℕ => ‖q‖ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  have hscale : Tendsto (fun n : ℕ => ‖c‖ * ‖q‖ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hqpow :
      Tendsto (fun n : ℕ => ‖c‖ * ‖q‖ ^ n) atTop (𝓝 (‖c‖ * 0)))
  have hev : ∀ᶠ n : ℕ in atTop, ‖c‖ * ‖q‖ ^ n ≤ (1 / 2 : ℝ) :=
    hscale.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hev] with n hn
  calc
    ‖thetaNatTerm c q (n + 1)‖ =
        (‖c‖ * ‖q‖ ^ n) * ‖thetaNatTerm c q n‖ := by
          simp [thetaNatTerm_succ, norm_pow]
    _ ≤ (1 / 2 : ℝ) * ‖thetaNatTerm c q n‖ :=
      mul_le_mul_of_nonneg_right hn (norm_nonneg _)

theorem ramanujanThetaTerm_natCast (a b : ℂ) (n : ℕ) :
    ramanujanThetaTerm a b (n : ℤ) = thetaNatTerm a (a * b) n := by
  rw [ramanujanThetaTerm, thetaForwardExponent_natCast,
    thetaBackwardExponent_natCast, forward_triangular_eq_choose_add,
    ← Nat.choose_two_right]
  simp only [thetaNatTerm, pow_add, mul_pow]
  ring

theorem ramanujanThetaTerm_neg_natCast (a b : ℂ) (n : ℕ) :
    ramanujanThetaTerm a b (-(n : ℤ)) = thetaNatTerm b (a * b) n := by
  rw [ramanujanThetaTerm, thetaForwardExponent_neg_natCast,
    thetaBackwardExponent_neg_natCast, forward_triangular_eq_choose_add,
    ← Nat.choose_two_right]
  simp only [thetaNatTerm, pow_add, mul_pow]
  ring

/-- The source condition `‖ab‖ < 1` implies absolute summability of `f(a,b)`. -/
theorem thetaSummable_of_norm_mul_lt_one (a b : ℂ) (hab : ‖a * b‖ < 1) :
    ThetaSummable a b := by
  rw [ThetaSummable, summable_int_iff_summable_nat_and_neg]
  constructor
  · exact (summable_thetaNatTerm a (a * b) hab).congr fun n =>
      (ramanujanThetaTerm_natCast a b n).symm
  · exact (summable_thetaNatTerm b (a * b) hab).congr fun n =>
      (ramanujanThetaTerm_neg_natCast a b n).symm

/-! ## Degenerate parameters -/

/--
Away from the indices `0` and `1`, the backward triangular exponent is
strictly positive.  This identifies the two terms that survive when the
second theta parameter is zero.
-/
private theorem thetaBackwardExponent_pos_of_ne_zero_one
    (n : ℤ) (hzero : n ≠ 0) (hone : n ≠ 1) :
    0 < thetaBackwardExponent n := by
  have hprod : 0 < n * (n - 1) := by
    by_cases hn : n < 0
    · nlinarith
    · have hnnonneg : 0 ≤ n := by omega
      have htwo : 2 ≤ n := by omega
      nlinarith
  have hdiv : (2 : ℤ) ∣ n * (n - 1) := by
    convert Int.two_dvd_mul_add_one (n - 1) using 1
    ring
  have hint : 0 < thetaBackwardInteger n := by
    exact Int.ediv_pos_of_pos_of_dvd hprod (by norm_num) hdiv
  have hcast : (0 : ℤ) < (thetaBackwardExponent n : ℤ) := by
    rw [thetaBackwardExponent_cast]
    exact hint
  exact_mod_cast hcast

/--
At a zero second parameter, only the bilateral indices `0` and `1` survive,
so Ramanujan's theta function specializes to `1 + a`.
-/
theorem ramanujanTheta_right_zero (a : ℂ) :
    ramanujanTheta a 0 = 1 + a := by
  rw [ramanujanTheta, tsum_eq_sum (s := {0, 1})]
  · norm_num [ramanujanThetaTerm, thetaForwardExponent,
      thetaBackwardExponent]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    have hbackward : 0 < thetaBackwardExponent n :=
      thetaBackwardExponent_pos_of_ne_zero_one n
        (fun h => hn (Or.inl h))
        (fun h => hn (Or.inr h))
    rw [ramanujanThetaTerm,
      zero_pow (Nat.ne_of_gt hbackward)]
    simp

/-! ## The exceptional specialization `f(-1,b)` -/







theorem thetaForwardInteger_neg (n : ℤ) :
    thetaForwardInteger (-n) = thetaBackwardInteger n := by
  unfold thetaForwardInteger thetaBackwardInteger
  congr 1
  ring

theorem thetaBackwardInteger_neg (n : ℤ) :
    thetaBackwardInteger (-n) = thetaForwardInteger n := by
  unfold thetaForwardInteger thetaBackwardInteger
  congr 1
  ring

theorem thetaForwardExponent_neg (n : ℤ) :
    thetaForwardExponent (-n) = thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  rw [thetaForwardExponent_cast, thetaBackwardExponent_cast,
    thetaForwardInteger_neg]

theorem thetaBackwardExponent_neg (n : ℤ) :
    thetaBackwardExponent (-n) = thetaForwardExponent n := by
  apply Int.ofNat_inj.mp
  rw [thetaBackwardExponent_cast, thetaForwardExponent_cast,
    thetaBackwardInteger_neg]

/-- Negating the bilateral index exchanges the two theta parameters. -/
theorem ramanujanThetaTerm_swap_neg (a b : ℂ) (n : ℤ) :
    ramanujanThetaTerm a b (-n) = ramanujanThetaTerm b a n := by
  rw [ramanujanThetaTerm, ramanujanThetaTerm,
    thetaForwardExponent_neg, thetaBackwardExponent_neg]
  ring











end RNotes

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The Galois (translation) shift for Ramanujan's `f(a,b)` — Lemma 1.2.1

Berndt's Lemma 1.2.1 (the "translation" law used throughout the proof of
Entry 1.2.2):

```text
f(a,b) = a^{n(n+1)/2} b^{n(n-1)/2} f(a(ab)^n, b(ab)^{-n})
```

for every integer `n`.  Substituting the bilateral index `m ↦ m + n` shifts
the quadratic exponents and leaves the whole bilateral sum unchanged, up to
the monomial prefactor.  The identity is purely algebraic (it holds as an
identity of formal Laurent series); the shifted arguments use `zpow`, so the
statement carries the regular-locus condition `(a · b) ≠ 0`.

This file develops the triangular-exponent arithmetic that underlies the
shift: the union of the six regular-locus `ring_nf` lemmas and the two
`Int.ediv`-cleared identities that pin down the divided exponents.
-/

namespace RNotes

open Filter Topology

noncomputable section



/-- Clearing the denominator in the forward triangular exponent. -/
theorem two_mul_thetaForwardInteger (n : ℤ) :
    2 * thetaForwardInteger n = n * (n + 1) := by
  unfold thetaForwardInteger
  rw [mul_comm]
  exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)

/-- Clearing the denominator in the backward triangular exponent. -/
theorem two_mul_thetaBackwardInteger (n : ℤ) :
    2 * thetaBackwardInteger n = n * (n - 1) := by
  unfold thetaBackwardInteger
  rw [mul_comm]
  have hdiv : (2 : ℤ) ∣ n * (n - 1) := by
    convert Int.two_dvd_mul_add_one (n - 1) using 1
    ring
  exact Int.ediv_mul_cancel hdiv











/-! ## The translation shift (Lemma 1.2.1) — termwise and summed forms -/









end

end RNotes

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Mod-5 dissection of the direct Ramaṇujan theta function

For Entry 1.2.2 we split `ramanujanTheta a b = ∑' m, a^{Tf(m)} b^{Tb(m)}`
by the residue of `m` modulo 5.  Writing `m = 5·n + t` for `t ∈ {0,1,2,3,4}`
turns the quadratic exponents into

```text
Tf(5n + t) - Tf(t) = 25·Tf(n) + 5·(t-2)·n
Tb(5n + t) - Tb(t) = 25·Tb(n) + 5·(t+2)·n
```

so the `n`-th term of a residue class factors into a monomial (a *power of
`a` and `b` determined by `t`) times the `n`-th term of a re-scaled theta
series.  For the arguments used in Entry 1.2.2, the re-scaled arguments are
again of the form `-λ^U r^X, -λ^V r^Y` with *nonnegative* exponents, which is
exactly what makes the mod-5 dissection usable as a polynomial identity.

This file establishes the integer exponent arithmetic and the termwise
factorization lemma.  It is source-faithful to Son's Lemma 1.2.3 (the 5-term
decomposition) specialized to the direct `ramanujanTheta` convention.
-/

namespace RNotes

open Filter Topology

/-! ## Dissection of the triangular exponents -/

/-- Mod-5 dissection of the forward triangular exponent:
`Tf(5n + t) = 25·Tf(n) + 5·(t-2)·n + Tf(t)`. -/
theorem thetaForwardInteger_dissect (n t : ℤ) :
    thetaForwardInteger (5 * n + t) =
      25 * thetaForwardInteger n + 5 * (t - 2) * n + thetaForwardInteger t := by
  nlinarith [two_mul_thetaForwardInteger (5 * n + t),
    two_mul_thetaForwardInteger n, two_mul_thetaForwardInteger t]

/-- Mod-5 dissection of the backward triangular exponent:
`Tb(5n + t) = 25·Tb(n) + 5·(t+2)·n + Tb(t)`. -/
theorem thetaBackwardInteger_dissect (n t : ℤ) :
    thetaBackwardInteger (5 * n + t) =
      25 * thetaBackwardInteger n + 5 * (t + 2) * n + thetaBackwardInteger t := by
  nlinarith [two_mul_thetaBackwardInteger (5 * n + t),
    two_mul_thetaBackwardInteger n, two_mul_thetaBackwardInteger t]

end RNotes

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 1.2.2, mod-5 dissection of `T(λ,r)` — verified exponent core

The cleared identity (1.2.1) is, after `q = r^5`,

```text
NP(λ,r^5) - r^2 · NQ(λ,r^5) = r · A(λ,r^5) + T(λ,r)
```

where `T(λ,r) = f(-r, -λ r^2)`.  Expanding `NP`, `NQ`, `A` at `q = r^5` makes
this equivalent (as an identity of bilateral power series) to the *mod-5
dissection of `T`* from Lemma 1.2.3 at `p = 5` (printed page 16,
one-based PDF page 27).
Splitting the bilateral index `m` into the residue classes `{0,1,2,-2,-1}`
(representatives of `ℤ/5`), the `t`-th class sum is a single re-scaled theta.

This file holds the *verified* class-1 exponent-arithmetic core.  The termwise
factorization and the summation-level assembly are in progress (see
`working_notes/entry_1_2_2_route.md`).
-/

namespace RNotes.PartI.Chapter01.Entry_1_2_2

open RNotes
open Filter Topology

/-! ## Class-1 exponent arithmetic (verified)

For the class `m = 5n + 1` of `T(λ,r)` the two triangular exponents of the
shifted index decompose as (using `thetaForwardInteger_dissect` /
`thetaBackwardInteger_dissect` at `t = 1`):

```text
Tb(5n+1) = 15·Tf(n) + 10·Tb(n)                     (λ-exponent balance)
Tf(5n+1) + 2·Tb(5n+1) = 1 + 50·Tf(n) + 25·Tb(n)     (r-exponent balance)
```

and the sign exponent satisfies an *even-difference* relation (i.e. the two
`(-1)`-powers agree, though the raw exponents are not equal):

```text
Tf(5n+1) + Tb(5n+1) = (1 + Tf(n) + Tb(n)) + 2·(12n² + 5n).
```

These three are the exact equalities a termwise factorization
`term(-r,-λr², 5n+1) = (-r)·term(-λ^15 r^50, -λ^10 r^25, n)` reduces to after
expanding each side into a monomial in `λ`, `r`, and a `(-1)`-sign factor.
-/

/-- λ-exponent balance for the class-1 term. -/
theorem class1_exp_lambda (n : ℤ) :
    thetaBackwardInteger (5 * n + 1) = 15 * thetaForwardInteger n + 10 * thetaBackwardInteger n := by
  rw [thetaBackwardInteger_dissect]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger 1, two_mul_thetaBackwardInteger 1]

/-- r-exponent balance for the class-1 term. -/
theorem class1_exp_r (n : ℤ) :
    thetaForwardInteger (5 * n + 1) + 2 * thetaBackwardInteger (5 * n + 1) =
      1 + 50 * thetaForwardInteger n + 25 * thetaBackwardInteger n := by
  rw [thetaForwardInteger_dissect, thetaBackwardInteger_dissect]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger 1, two_mul_thetaBackwardInteger 1]

/-- The two sign exponents differ by an even integer, so the associated
`(-1)`-powers are equal. -/
theorem class1_sign_parity (n : ℤ) :
    ((thetaForwardInteger (5 * n + 1) + thetaBackwardInteger (5 * n + 1)).negOnePow : ℂ) =
      ((1 + thetaForwardInteger n + thetaBackwardInteger n).negOnePow : ℂ) := by
  have hf1 : thetaForwardInteger 1 = 1 := by
    rw [show thetaForwardInteger 1 = 1 * (1 + 1) / 2 by rfl]; norm_num
  have hb1 : thetaBackwardInteger 1 = 0 := by
    rw [show thetaBackwardInteger 1 = 1 * (1 - 1) / 2 by rfl]; norm_num
  let u : ℤ := thetaForwardInteger (5 * n + 1) + thetaBackwardInteger (5 * n + 1)
  let v : ℤ := 1 + thetaForwardInteger n + thetaBackwardInteger n
  have hv_eq : u = v + 2 * (12 * n * n + 5 * n) := by
    dsimp [u, v]
    rw [thetaForwardInteger_dissect, thetaBackwardInteger_dissect, hf1, hb1]
    nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  have hint : u.negOnePow = v.negOnePow := by
    rw [hv_eq, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
  have hcast : (u.negOnePow : ℂ) = (v.negOnePow : ℂ) := congrArg (fun (x : ℤˣ) => (x : ℂ)) hint
  simpa [u, v] using hcast

/-! ## Class-1 termwise factorization

With the Integer exponent identities above, the termwise identity
`term(-r,-λr², 5n+1) = (-r)·term(-λ^15 r^50, -λ^10 r^25, n)` reduces to the
λ- and r-exponent balances at the *Nat* level plus the sign parity, so that a
`ring`-level assembly in `Probe_class1.lean` closes.  These are the Nat-valued
forms of `class1_exp_lambda` / `class1_exp_r` (via `thetaForwardExponent_cast` /
`thetaBackwardExponent_cast`).
-/

/-- Nat form of the λ-exponent balance: the power of `λ` on the class-1 term. -/
theorem class1_exp_lambda_nat (n : ℤ) :
    thetaBackwardExponent (5 * n + 1) =
      15 * thetaForwardExponent n + 10 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change ((thetaBackwardExponent (5 * n + 1) : ℕ) : ℤ) =
      ((15 * thetaForwardExponent n + 10 * thetaBackwardExponent n : ℕ) : ℤ)
  norm_num
  rw [thetaBackwardExponent_cast, thetaForwardExponent_cast,
    thetaBackwardExponent_cast]
  exact class1_exp_lambda n

/-- Nat form of the r-exponent balance: the combined power of `r` on the
class-1 term. -/
theorem class1_exp_r_nat (n : ℤ) :
    thetaForwardExponent (5 * n + 1) + 2 * thetaBackwardExponent (5 * n + 1) =
      1 + 50 * thetaForwardExponent n + 25 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change (((thetaForwardExponent (5 * n + 1) : ℕ) + 2 * thetaBackwardExponent (5 * n + 1) : ℕ) : ℤ) =
      ((1 + 50 * thetaForwardExponent n + 25 * thetaBackwardExponent n : ℕ) : ℤ)
  push_cast
  rw [thetaForwardExponent_cast, thetaBackwardExponent_cast,
    thetaForwardExponent_cast, thetaBackwardExponent_cast]
  exact class1_exp_r n



/-- The two sign `(-1)`-powers (as full Nat-power-with-sum atoms) are equal.
This is the natural-power form of `class1_sign_parity`; it is used to close the
sign factor in the class-1 termwise factorization. -/
theorem class1_sign_nat (n : ℤ) :
    (-1 : ℂ) ^ (thetaForwardExponent (5 * n + 1) + thetaBackwardExponent (5 * n + 1)) =
      (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n) := by
  let u : ℤ := thetaForwardInteger (5 * n + 1) + thetaBackwardInteger (5 * n + 1)
  let v : ℤ := 1 + thetaForwardInteger n + thetaBackwardInteger n
  have hu : ((thetaForwardExponent (5 * n + 1) + thetaBackwardExponent (5 * n + 1) : ℕ) : ℤ) = u := by
    dsimp [u]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hv : ((1 + thetaForwardExponent n + thetaBackwardExponent n : ℕ) : ℤ) = v := by
    dsimp [v]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hsign : (u.negOnePow : ℂ) = (v.negOnePow : ℂ) := by
    dsimp [u, v]
    exact class1_sign_parity n
  -- reduce both sides to their negOnePow form, then apply hsign
  rw [← zpow_natCast, ← zpow_natCast]
  rw [hu]
  rw [hv]
  rw [← (Int.cast_negOnePow ℂ u)]
  rw [← (Int.cast_negOnePow ℂ v)]
  exact hsign

end RNotes.PartI.Chapter01.Entry_1_2_2

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
Probe: termwise class-1 dissection of `T(λ,r) = f(-r,-λr²)`.

Claim: `term(-r,-λr², 5n+1) = (-r)·term(-λ^15 r^50, -λ^10 r^25, n)`.

Both sides expand into the canonical monomial
`class1_CN = (-1)^(1+Tf+Tb) · λ^(15·Tf+10·Tb) · r^(1+50·Tf+25·Tb)`,
where `Tf = thetaForwardExponent n` and `Tb = thetaBackwardExponent n`.

Proof architecture (following the audit in chatgpt-answers/Q6988):

1. Unfold `ramanujanThetaTerm`, rewrite each negation as `(-1)·base`, and expand
   every product-power with `mul_pow` / collapse nested powers with `pow_mul`
   (exponents stay in `15·Tf`, `10·Tb`, `50·Tf`, `25·Tb` order).

2. Regroup the complex factors by base with `ring`.  The calc starts with `_` so
   that no associativity-pattern mismatch can arise.

3. Collapse each base (sign, λ, r) into a single power in a separate small
   `have`, using `rw [← pow_add]` inside a context where only one base occurs.
   On the `5n+1` (left) side the run-down order is sign, r, λ, so each of the
   verified Nat lemmas `class1_sign_nat`, `class1_exp_r_nat`,
   `class1_exp_lambda_nat` finds its intended, now-unique occurrence.

All exponents are ℕ powers, so no nonzero hypotheses are needed.
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace RNotes

namespace Entry_1_2_2_Probe

open RNotes.PartI.Chapter01.Entry_1_2_2

/-- The canonical monomial both sides of the class-1 termwise identity reduce
to: `(-1)^(1+Tf+Tb) · λ^(15·Tf+10·Tb) · r^(1+50·Tf+25·Tb)`. -/
def class1_CN (lambda r : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n)
    * lambda ^ (15 * thetaForwardExponent n + 10 * thetaBackwardExponent n)
    * r ^ (1 + 50 * thetaForwardExponent n + 25 * thetaBackwardExponent n)

/-- Sign powers on the left (class-1) side: two `(-1)` factors collapse to one,
and the exponent identity `class1_sign_nat` converts them to `n`-indices. -/
private lemma class1_lhs_sign (n : ℤ) :
    (-1 : ℂ) ^ thetaForwardExponent (5 * n + 1) *
      (-1 : ℂ) ^ thetaBackwardExponent (5 * n + 1) =
    (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n) := by
  rw [← pow_add, class1_sign_nat]

/-- λ powers on the left (class-1) side: the single backward power re-indexes
to `n` via `class1_exp_lambda_nat`. -/
private lemma class1_lhs_lambda (lambda : ℂ) (n : ℤ) :
    lambda ^ thetaBackwardExponent (5 * n + 1) =
    lambda ^ (15 * thetaForwardExponent n + 10 * thetaBackwardExponent n) := by
  rw [class1_exp_lambda_nat]

/-- r powers on the left (class-1) side: the two r-powers collapse, and
`class1_exp_r_nat` converts the combined exponent to `n`-indices. -/
private lemma class1_lhs_r (r : ℂ) (n : ℤ) :
    r ^ thetaForwardExponent (5 * n + 1) * r ^ (2 * thetaBackwardExponent (5 * n + 1)) =
    r ^ (1 + 50 * thetaForwardExponent n + 25 * thetaBackwardExponent n) := by
  rw [← pow_add, class1_exp_r_nat]

/-- LHS placement: the left side of `class1_T` reduces to `class1_CN`. -/
private theorem class1_T_lhs_eq (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n + 1) =
      class1_CN lambda r n := by
  unfold class1_CN
  rw [ramanujanThetaTerm]
  -- -r = (-1)·r and -(λr²) = (-1)·(λr²); expand the product-powers.
  rw [show (-r : ℂ) = (-1 : ℂ) * r by ring]
  rw [show (-(lambda * r ^ 2) : ℂ) = (-1 : ℂ) * (lambda * r ^ 2) by ring]
  simp only [mul_pow, pow_mul]
  -- Regroup the complex factors by base, then collapse each base separately.
  calc
    _ = ((-1 : ℂ) ^ thetaForwardExponent (5 * n + 1) *
          (-1 : ℂ) ^ thetaBackwardExponent (5 * n + 1)) *
        lambda ^ thetaBackwardExponent (5 * n + 1) *
        (r ^ thetaForwardExponent (5 * n + 1) * r ^ (2 * thetaBackwardExponent (5 * n + 1))) := by
        ring
    _ = (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (15 * thetaForwardExponent n + 10 * thetaBackwardExponent n) *
        r ^ (1 + 50 * thetaForwardExponent n + 25 * thetaBackwardExponent n) := by
        rw [← class1_lhs_sign, ← class1_lhs_lambda, ← class1_lhs_r]

/-- Sign powers on the right side: the free leading `(-1) = (-1)^1` joins the
two `(-1)`-bases from the θ-terms, and no further re-indexing is needed. -/
private lemma class1_rhs_sign (n : ℤ) :
    (-1 : ℂ) ^ 1 * (-1 : ℂ) ^ thetaForwardExponent n *
      (-1 : ℂ) ^ thetaBackwardExponent n =
    (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n) := by
  rw [← pow_add, ← pow_add]

/-- λ powers on the right side: `λ^(15·Tf)` and `λ^(10·Tb)` collapse. -/
private lemma class1_rhs_lambda (lambda : ℂ) (n : ℤ) :
    lambda ^ (15 * thetaForwardExponent n) * lambda ^ (10 * thetaBackwardExponent n) =
    lambda ^ (15 * thetaForwardExponent n + 10 * thetaBackwardExponent n) := by
  rw [← pow_add]

/-- r powers on the right side: the free leading `r = r^1` joins `r^(50·Tf)`
and `r^(25·Tb)`. -/
private lemma class1_rhs_r (r : ℂ) (n : ℤ) :
    r ^ 1 * r ^ (50 * thetaForwardExponent n) * r ^ (25 * thetaBackwardExponent n) =
    r ^ (1 + 50 * thetaForwardExponent n + 25 * thetaBackwardExponent n) := by
  rw [← pow_add, ← pow_add]

/-- RHS placement: the right side of `class1_T` reduces to `class1_CN`. -/
private theorem class1_T_rhs_eq (lambda r : ℂ) (n : ℤ) :
    (-r : ℂ) * ramanujanThetaTerm (-(lambda ^ 15 * r ^ 50)) (-(lambda ^ 10 * r ^ 25)) n =
      class1_CN lambda r n := by
  unfold class1_CN
  rw [ramanujanThetaTerm]
  -- Write the leading `-r` as `(-1)·r`.
  rw [show (-r : ℂ) = (-1 : ℂ) * r by ring]
  -- Rewrite the θ-term bases as `(-1)·(λ^e·r^f)` and expand every product-power,
  -- then collapse each nested power `(a^m)^n = a^(m·n)`.
  rw [show (-(lambda ^ 15 * r ^ 50) : ℂ) = (-1 : ℂ) * (lambda ^ 15 * r ^ 50) by ring]
  rw [show (-(lambda ^ 10 * r ^ 25) : ℂ) = (-1 : ℂ) * (lambda ^ 10 * r ^ 25) by ring]
  simp only [mul_pow]
  -- `pow_mul : a ^ (m * n) = (a ^ m) ^ n` expands; reverse it to collapse the
  -- nested powers `(λ^15)^Tf = λ^(15·Tf)` etc. produced by `mul_pow`.
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  calc
    _ = (-1 : ℂ) ^ 1 * r ^ 1 *
          ((-1 : ℂ) ^ thetaForwardExponent n * (lambda ^ (15 * thetaForwardExponent n) *
            r ^ (50 * thetaForwardExponent n))) *
          ((-1 : ℂ) ^ thetaBackwardExponent n * (lambda ^ (10 * thetaBackwardExponent n) *
            r ^ (25 * thetaBackwardExponent n))) := by
          simp only [pow_one]
          ring
    _ = ((-1 : ℂ) ^ 1 * (-1 : ℂ) ^ thetaForwardExponent n *
          (-1 : ℂ) ^ thetaBackwardExponent n) *
        (lambda ^ (15 * thetaForwardExponent n) * lambda ^ (10 * thetaBackwardExponent n)) *
        (r ^ 1 * r ^ (50 * thetaForwardExponent n) * r ^ (25 * thetaBackwardExponent n)) := by
        ring
    _ = (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (15 * thetaForwardExponent n + 10 * thetaBackwardExponent n) *
        r ^ (1 + 50 * thetaForwardExponent n + 25 * thetaBackwardExponent n) := by
        rw [← class1_rhs_sign, ← class1_rhs_lambda, ← class1_rhs_r]

/-- Termwise class-1 dissection identity. -/
theorem class1_T (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n + 1) =
      (-r : ℂ) * ramanujanThetaTerm (-(lambda ^ 15 * r ^ 50))
        (-(lambda ^ 10 * r ^ 25)) n := by
  exact (class1_T_lhs_eq lambda r n).trans (class1_T_rhs_eq lambda r n).symm

end Entry_1_2_2_Probe

end RNotes

end

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
Probe: exponent arithmetic for residue classes 0, 2, -2, -1 of
`T(λ,r) = f(-r,-λr²)`.

For a residue class `m = 5n + t` the term factors as a prefactor times the
`n`-th term of a re-scaled theta.  Using `thetaForwardInteger_dissect` /
`thetaBackwardInteger_dissect` at the given `t` and clearing denominators, the
λ- and (combined) r-exponents balance with the following *Integer* identities
(which the Nat forms below cast explicitly):

```text
class 0 (m = 5n)      :  Tb(5n)         = 10·Tf(n) + 15·Tb(n)
                          Tf(5n)+2·Tb(5n) = 35·Tf(n) + 40·Tb(n)
class 2 (m = 5n+2)    :  Tb(5n+2)        = 1 + 20·Tf(n) + 5·Tb(n)
                          Tf(5n+2)+2·Tb(5n+2) = 5 + 65·Tf(n) + 10·Tb(n)
class 3 (m = 5n-2)    :  Tb(5n-2)        = 3 + 25·Tb(n)
                          Tf(5n-2)+2·Tb(5n-2) = 7 + 5·Tf(n) + 70·Tb(n)
class 4 (m = 5n-1)    :  Tb(5n-1)        = 1 + 5·Tf(n) + 20·Tb(n)
                          Tf(5n-1)+2·Tb(5n-1) = 2 + 20·Tf(n) + 55·Tb(n)
```

The sign parities are analogous to class 1:  classes 0,2,3 have even
difference (so `(-1)`-powers agree), while class 4 has an odd difference
(so the extra prefactor `-` is absorbed).
-/

namespace RNotes.PartI.Chapter01.Entry_1_2_2

open RNotes
open Filter Topology

/-! ## Class-0 exponent arithmetic (`m = 5n`) -/

/-- λ-exponent balance for the class-0 term. -/
theorem class0_exp_lambda (n : ℤ) :
    thetaBackwardInteger (5 * n) = 10 * thetaForwardInteger n + 15 * thetaBackwardInteger n := by
  rw [show (5 * n : ℤ) = 5 * n + 0 by omega]
  rw [thetaBackwardInteger_dissect (n := n) (t := 0)]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger 0, two_mul_thetaBackwardInteger 0]

/-- r-exponent balance for the class-0 term. -/
theorem class0_exp_r (n : ℤ) :
    thetaForwardInteger (5 * n) + 2 * thetaBackwardInteger (5 * n) =
      35 * thetaForwardInteger n + 40 * thetaBackwardInteger n := by
  rw [show (5 * n : ℤ) = 5 * n + 0 by omega]
  rw [thetaForwardInteger_dissect (n := n) (t := 0),
    thetaBackwardInteger_dissect (n := n) (t := 0)]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger 0, two_mul_thetaBackwardInteger 0]

/-- Sign parity for the class-0 term: `Tf(5n)+Tb(5n)` and `Tf(n)+Tb(n)` differ
by an even integer, so the associated `(-1)`-powers are equal. -/
theorem class0_sign_parity (n : ℤ) :
    ((thetaForwardInteger (5 * n) + thetaBackwardInteger (5 * n)).negOnePow : ℂ) =
      ((thetaForwardInteger n + thetaBackwardInteger n).negOnePow : ℂ) := by
  have hf0 : thetaForwardInteger 0 = 0 := by rfl
  have hb0 : thetaBackwardInteger 0 = 0 := by rfl
  let u : ℤ := thetaForwardInteger (5 * n) + thetaBackwardInteger (5 * n)
  let v : ℤ := thetaForwardInteger n + thetaBackwardInteger n
  have hv_eq : u = v + 2 * (12 * thetaForwardInteger n + 12 * thetaBackwardInteger n) := by
    dsimp [u, v]
    rw [show (5 * n : ℤ) = 5 * n + 0 by omega]
    rw [thetaForwardInteger_dissect (n := n) (t := 0),
      thetaBackwardInteger_dissect (n := n) (t := 0), hf0, hb0]
    nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  have hint : u.negOnePow = v.negOnePow := by
    rw [hv_eq, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
  have hcast : (u.negOnePow : ℂ) = (v.negOnePow : ℂ) := congrArg (fun (x : ℤˣ) => (x : ℂ)) hint
  simpa [u, v] using hcast

/-! ## Class-2 exponent arithmetic (`m = 5n + 2`) -/

/-- λ-exponent balance for the class-2 term. -/
theorem class2_exp_lambda (n : ℤ) :
    thetaBackwardInteger (5 * n + 2) = 1 + 20 * thetaForwardInteger n + 5 * thetaBackwardInteger n := by
  rw [thetaBackwardInteger_dissect (n := n) (t := 2)]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger 2, two_mul_thetaBackwardInteger 2]

/-- r-exponent balance for the class-2 term. -/
theorem class2_exp_r (n : ℤ) :
    thetaForwardInteger (5 * n + 2) + 2 * thetaBackwardInteger (5 * n + 2) =
      5 + 65 * thetaForwardInteger n + 10 * thetaBackwardInteger n := by
  rw [thetaForwardInteger_dissect (n := n) (t := 2),
    thetaBackwardInteger_dissect (n := n) (t := 2)]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger 2, two_mul_thetaBackwardInteger 2]

/-- Sign parity for the class-2 term. -/
theorem class2_sign_parity (n : ℤ) :
    ((thetaForwardInteger (5 * n + 2) + thetaBackwardInteger (5 * n + 2)).negOnePow : ℂ) =
      ((thetaForwardInteger n + thetaBackwardInteger n).negOnePow : ℂ) := by
  have hf2 : thetaForwardInteger 2 = 3 := by norm_num [thetaForwardInteger]
  have hb2 : thetaBackwardInteger 2 = 1 := by norm_num [thetaBackwardInteger]
  let u : ℤ := thetaForwardInteger (5 * n + 2) + thetaBackwardInteger (5 * n + 2)
  let v : ℤ := thetaForwardInteger n + thetaBackwardInteger n
  have hv_eq : u = v + 2 * (12 * thetaForwardInteger n + 12 * thetaBackwardInteger n + 10 * n + 2) := by
    dsimp [u, v]
    rw [thetaForwardInteger_dissect (n := n) (t := 2),
      thetaBackwardInteger_dissect (n := n) (t := 2), hf2, hb2]
    nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  have hint : u.negOnePow = v.negOnePow := by
    rw [hv_eq, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
  have hcast : (u.negOnePow : ℂ) = (v.negOnePow : ℂ) := congrArg (fun (x : ℤˣ) => (x : ℂ)) hint
  simpa [u, v] using hcast

/-! ## Class-3 exponent arithmetic (`m = 5n - 2`) -/

/-- λ-exponent balance for the class-3 term. -/
theorem class3_exp_lambda (n : ℤ) :
    thetaBackwardInteger (5 * n - 2) = 3 + 25 * thetaBackwardInteger n := by
  change thetaBackwardInteger (5 * n + -2) = 3 + 25 * thetaBackwardInteger n
  rw [thetaBackwardInteger_dissect (n := n) (t := -2)]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger (-2), two_mul_thetaBackwardInteger (-2)]

/-- r-exponent balance for the class-3 term. -/
theorem class3_exp_r (n : ℤ) :
    thetaForwardInteger (5 * n - 2) + 2 * thetaBackwardInteger (5 * n - 2) =
      7 + 5 * thetaForwardInteger n + 70 * thetaBackwardInteger n := by
  change thetaForwardInteger (5 * n + -2) + 2 * thetaBackwardInteger (5 * n + -2) =
      7 + 5 * thetaForwardInteger n + 70 * thetaBackwardInteger n
  rw [thetaForwardInteger_dissect (n := n) (t := -2),
    thetaBackwardInteger_dissect (n := n) (t := -2)]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger (-2), two_mul_thetaBackwardInteger (-2)]

/-- Sign parity for the class-3 term. -/
theorem class3_sign_parity (n : ℤ) :
    ((thetaForwardInteger (5 * n - 2) + thetaBackwardInteger (5 * n - 2)).negOnePow : ℂ) =
      ((thetaForwardInteger n + thetaBackwardInteger n).negOnePow : ℂ) := by
  have hfm2 : thetaForwardInteger (-2) = 1 := by norm_num [thetaForwardInteger]
  have hbm2 : thetaBackwardInteger (-2) = 3 := by norm_num [thetaBackwardInteger]
  let u : ℤ := thetaForwardInteger (5 * n - 2) + thetaBackwardInteger (5 * n - 2)
  let v : ℤ := thetaForwardInteger n + thetaBackwardInteger n
  have hv_eq : u = v + 2 * (12 * thetaForwardInteger n + 12 * thetaBackwardInteger n - 10 * n + 2) := by
    dsimp [u, v]
    change thetaForwardInteger (5 * n + -2) + thetaBackwardInteger (5 * n + -2) =
      thetaForwardInteger n + thetaBackwardInteger n +
        2 * (12 * thetaForwardInteger n + 12 * thetaBackwardInteger n - 10 * n + 2)
    rw [thetaForwardInteger_dissect (n := n) (t := -2),
      thetaBackwardInteger_dissect (n := n) (t := -2), hfm2, hbm2]
    nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  have hint : u.negOnePow = v.negOnePow := by
    rw [hv_eq, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
  have hcast : (u.negOnePow : ℂ) = (v.negOnePow : ℂ) := congrArg (fun (x : ℤˣ) => (x : ℂ)) hint
  simpa [u, v] using hcast

/-! ## Class-4 exponent arithmetic (`m = 5n - 1`) -/

/-- λ-exponent balance for the class-4 term. -/
theorem class4_exp_lambda (n : ℤ) :
    thetaBackwardInteger (5 * n - 1) = 1 + 5 * thetaForwardInteger n + 20 * thetaBackwardInteger n := by
  change thetaBackwardInteger (5 * n + -1) = 1 + 5 * thetaForwardInteger n + 20 * thetaBackwardInteger n
  rw [thetaBackwardInteger_dissect (n := n) (t := -1)]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger (-1), two_mul_thetaBackwardInteger (-1)]

/-- r-exponent balance for the class-4 term. -/
theorem class4_exp_r (n : ℤ) :
    thetaForwardInteger (5 * n - 1) + 2 * thetaBackwardInteger (5 * n - 1) =
      2 + 20 * thetaForwardInteger n + 55 * thetaBackwardInteger n := by
  change thetaForwardInteger (5 * n + -1) + 2 * thetaBackwardInteger (5 * n + -1) =
      2 + 20 * thetaForwardInteger n + 55 * thetaBackwardInteger n
  rw [thetaForwardInteger_dissect (n := n) (t := -1),
    thetaBackwardInteger_dissect (n := n) (t := -1)]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger (-1), two_mul_thetaBackwardInteger (-1)]

/-- Sign parity for the class-4 term: the raw exponents differ by an *odd*
integer, so the LHS carries an extra `(-1)` relative to the residual theta
(which is exactly the prefactor `-` in `-λ r² · f(-λ^5 r^20, -λ^20 r^55)`). -/
theorem class4_sign_parity (n : ℤ) :
    ((thetaForwardInteger (5 * n - 1) + thetaBackwardInteger (5 * n - 1)).negOnePow : ℂ) =
      -((thetaForwardInteger n + thetaBackwardInteger n).negOnePow : ℂ) := by
  have hfm1 : thetaForwardInteger (-1) = 0 := by norm_num [thetaForwardInteger]
  have hbm1 : thetaBackwardInteger (-1) = 1 := by norm_num [thetaBackwardInteger]
  let u : ℤ := thetaForwardInteger (5 * n - 1) + thetaBackwardInteger (5 * n - 1)
  let v : ℤ := thetaForwardInteger n + thetaBackwardInteger n
  have hv_eq : u = v + (2 * (12 * thetaForwardInteger n + 12 * thetaBackwardInteger n - 5 * n) + 1) := by
    dsimp [u, v]
    change thetaForwardInteger (5 * n + -1) + thetaBackwardInteger (5 * n + -1) =
      thetaForwardInteger n + thetaBackwardInteger n +
        (2 * (12 * thetaForwardInteger n + 12 * thetaBackwardInteger n - 5 * n) + 1)
    rw [thetaForwardInteger_dissect (n := n) (t := -1),
      thetaBackwardInteger_dissect (n := n) (t := -1), hfm1, hbm1]
    nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  have hint : u.negOnePow = -v.negOnePow := by
    rw [hv_eq]
    rw [Int.negOnePow_add]
    rw [Int.negOnePow_add]
    rw [Int.negOnePow_add]
    rw [Int.negOnePow_two_mul]
    rw [Int.negOnePow_one]
    rw [one_mul, mul_neg, mul_one]
  have hcast : (u.negOnePow : ℂ) = (-(v.negOnePow : ℂ)) := by
    simpa using (congrArg (fun (x : ℤˣ) => (x : ℂ)) hint)
  simpa [u, v] using hcast

end RNotes.PartI.Chapter01.Entry_1_2_2

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
Probe: Nat-form exponent lemmas and termwise dissections for residue classes
0, 2, -2, -1 of `T(λ,r) = f(-r,-λr²)`.

The residue class `m = 5n + t` term factors as a prefactor times the `n`-th
term of a re-scaled theta.  Mirroring the verified class-1 architectecture, each
termwise identity reduces to a λ- and (combined) r-exponent balance at the Nat
level plus a sign-parity comparison:

```text
class 0 (m = 5n)    :  term(-r,-λr²,5n)        =        term(-λ^10 r^35,-λ^15 r^40,n)
class 2 (m = 5n+2)  :  term(-r,-λr²,5n+2)      =  λr^5·term(-λ^20 r^65,-λ^5 r^10,n)
class 3 (m = 5n-2)  :  term(-r,-λr²,5n-2)      =  λ³r^7·term(-r^5,-λ^25 r^70,n)
class 4 (m = 5n-1)  :  term(-r,-λr²,5n-1)      =  -λr²·term(-λ^5 r^20,-λ^20 r^55,n)
```

The Integer exponent identities are proved in `Probe_class234.lean`; here we
cast them to Nat powers and assemble the termwise factorizations.
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace RNotes

namespace Entry_1_2_2_Probe

open RNotes.PartI.Chapter01.Entry_1_2_2

/-! ## Class-0 Nat exponents (`m = 5n`) -/

/-- Nat form: the power of `λ` on the class-0 term. -/
private theorem class0_exp_lambda_nat (n : ℤ) :
    thetaBackwardExponent (5 * n) =
      10 * thetaForwardExponent n + 15 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change ((thetaBackwardExponent (5 * n) : ℕ) : ℤ) =
      ((10 * thetaForwardExponent n + 15 * thetaBackwardExponent n : ℕ) : ℤ)
  norm_num
  rw [thetaBackwardExponent_cast, thetaForwardExponent_cast,
    thetaBackwardExponent_cast]
  exact class0_exp_lambda n

/-- Nat form: the combined power of `r` on the class-0 term. -/
private theorem class0_exp_r_nat (n : ℤ) :
    thetaForwardExponent (5 * n) + 2 * thetaBackwardExponent (5 * n) =
      35 * thetaForwardExponent n + 40 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change (((thetaForwardExponent (5 * n) : ℕ) + 2 * thetaBackwardExponent (5 * n) : ℕ) : ℤ) =
      ((35 * thetaForwardExponent n + 40 * thetaBackwardExponent n : ℕ) : ℤ)
  push_cast
  rw [thetaForwardExponent_cast, thetaBackwardExponent_cast,
    thetaForwardExponent_cast, thetaBackwardExponent_cast]
  exact class0_exp_r n

/-- Sign for the class-0 term: the two `(-1)`-powers agree. -/
private theorem class0_sign_nat (n : ℤ) :
    (-1 : ℂ) ^ (thetaForwardExponent (5 * n) + thetaBackwardExponent (5 * n)) =
      (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) := by
  let u : ℤ := thetaForwardInteger (5 * n) + thetaBackwardInteger (5 * n)
  let v : ℤ := thetaForwardInteger n + thetaBackwardInteger n
  have hu : ((thetaForwardExponent (5 * n) + thetaBackwardExponent (5 * n) : ℕ) : ℤ) = u := by
    dsimp [u]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hv : ((thetaForwardExponent n + thetaBackwardExponent n : ℕ) : ℤ) = v := by
    dsimp [v]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hsign : (u.negOnePow : ℂ) = (v.negOnePow : ℂ) := by
    dsimp [u, v]
    exact class0_sign_parity n
  rw [← zpow_natCast, ← zpow_natCast]
  rw [hu]
  rw [hv]
  rw [← (Int.cast_negOnePow ℂ u)]
  rw [← (Int.cast_negOnePow ℂ v)]
  exact hsign

/-! ## Class-2 Nat exponents (`m = 5n + 2`) -/

/-- Nat form: the power of `λ` on the class-2 term. -/
private theorem class2_exp_lambda_nat (n : ℤ) :
    thetaBackwardExponent (5 * n + 2) =
      1 + 20 * thetaForwardExponent n + 5 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change ((thetaBackwardExponent (5 * n + 2) : ℕ) : ℤ) =
      ((1 + 20 * thetaForwardExponent n + 5 * thetaBackwardExponent n : ℕ) : ℤ)
  norm_num
  rw [thetaBackwardExponent_cast, thetaForwardExponent_cast,
    thetaBackwardExponent_cast]
  exact class2_exp_lambda n

/-- Nat form: the combined power of `r` on the class-2 term. -/
private theorem class2_exp_r_nat (n : ℤ) :
    thetaForwardExponent (5 * n + 2) + 2 * thetaBackwardExponent (5 * n + 2) =
      5 + 65 * thetaForwardExponent n + 10 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change (((thetaForwardExponent (5 * n + 2) : ℕ) + 2 * thetaBackwardExponent (5 * n + 2) : ℕ) : ℤ) =
      ((5 + 65 * thetaForwardExponent n + 10 * thetaBackwardExponent n : ℕ) : ℤ)
  push_cast
  rw [thetaForwardExponent_cast, thetaBackwardExponent_cast,
    thetaForwardExponent_cast, thetaBackwardExponent_cast]
  exact class2_exp_r n

/-- Sign for the class-2 term: the two `(-1)`-powers agree. -/
private theorem class2_sign_nat (n : ℤ) :
    (-1 : ℂ) ^ (thetaForwardExponent (5 * n + 2) + thetaBackwardExponent (5 * n + 2)) =
      (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) := by
  let u : ℤ := thetaForwardInteger (5 * n + 2) + thetaBackwardInteger (5 * n + 2)
  let v : ℤ := thetaForwardInteger n + thetaBackwardInteger n
  have hu : ((thetaForwardExponent (5 * n + 2) + thetaBackwardExponent (5 * n + 2) : ℕ) : ℤ) = u := by
    dsimp [u]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hv : ((thetaForwardExponent n + thetaBackwardExponent n : ℕ) : ℤ) = v := by
    dsimp [v]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hsign : (u.negOnePow : ℂ) = (v.negOnePow : ℂ) := by
    dsimp [u, v]
    exact class2_sign_parity n
  rw [← zpow_natCast, ← zpow_natCast]
  rw [hu]
  rw [hv]
  rw [← (Int.cast_negOnePow ℂ u)]
  rw [← (Int.cast_negOnePow ℂ v)]
  exact hsign

/-! ## Class-3 Nat exponents (`m = 5n - 2`) -/

/-- Nat form: the power of `λ` on the class-3 term. -/
private theorem class3_exp_lambda_nat (n : ℤ) :
    thetaBackwardExponent (5 * n - 2) =
      3 + 25 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change ((thetaBackwardExponent (5 * n - 2) : ℕ) : ℤ) =
      ((3 + 25 * thetaBackwardExponent n : ℕ) : ℤ)
  norm_num
  rw [thetaBackwardExponent_cast, thetaBackwardExponent_cast]
  exact class3_exp_lambda n

/-- Nat form: the combined power of `r` on the class-3 term. -/
private theorem class3_exp_r_nat (n : ℤ) :
    thetaForwardExponent (5 * n - 2) + 2 * thetaBackwardExponent (5 * n - 2) =
      7 + 5 * thetaForwardExponent n + 70 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change (((thetaForwardExponent (5 * n - 2) : ℕ) + 2 * thetaBackwardExponent (5 * n - 2) : ℕ) : ℤ) =
      ((7 + 5 * thetaForwardExponent n + 70 * thetaBackwardExponent n : ℕ) : ℤ)
  push_cast
  rw [thetaForwardExponent_cast, thetaBackwardExponent_cast,
    thetaForwardExponent_cast, thetaBackwardExponent_cast]
  exact class3_exp_r n

/-- Sign for the class-3 term: the two `(-1)`-powers agree. -/
private theorem class3_sign_nat (n : ℤ) :
    (-1 : ℂ) ^ (thetaForwardExponent (5 * n - 2) + thetaBackwardExponent (5 * n - 2)) =
      (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) := by
  let u : ℤ := thetaForwardInteger (5 * n - 2) + thetaBackwardInteger (5 * n - 2)
  let v : ℤ := thetaForwardInteger n + thetaBackwardInteger n
  have hu : ((thetaForwardExponent (5 * n - 2) + thetaBackwardExponent (5 * n - 2) : ℕ) : ℤ) = u := by
    dsimp [u]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hv : ((thetaForwardExponent n + thetaBackwardExponent n : ℕ) : ℤ) = v := by
    dsimp [v]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hsign : (u.negOnePow : ℂ) = (v.negOnePow : ℂ) := by
    dsimp [u, v]
    exact class3_sign_parity n
  rw [← zpow_natCast, ← zpow_natCast]
  rw [hu]
  rw [hv]
  rw [← (Int.cast_negOnePow ℂ u)]
  rw [← (Int.cast_negOnePow ℂ v)]
  exact hsign

/-! ## Class-4 Nat exponents (`m = 5n - 1`) -/

/-- Nat form: the power of `λ` on the class-4 term. -/
private theorem class4_exp_lambda_nat (n : ℤ) :
    thetaBackwardExponent (5 * n - 1) =
      1 + 5 * thetaForwardExponent n + 20 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change ((thetaBackwardExponent (5 * n - 1) : ℕ) : ℤ) =
      ((1 + 5 * thetaForwardExponent n + 20 * thetaBackwardExponent n : ℕ) : ℤ)
  norm_num
  rw [thetaBackwardExponent_cast, thetaForwardExponent_cast,
    thetaBackwardExponent_cast]
  exact class4_exp_lambda n

/-- Nat form: the combined power of `r` on the class-4 term. -/
private theorem class4_exp_r_nat (n : ℤ) :
    thetaForwardExponent (5 * n - 1) + 2 * thetaBackwardExponent (5 * n - 1) =
      2 + 20 * thetaForwardExponent n + 55 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change (((thetaForwardExponent (5 * n - 1) : ℕ) + 2 * thetaBackwardExponent (5 * n - 1) : ℕ) : ℤ) =
      ((2 + 20 * thetaForwardExponent n + 55 * thetaBackwardExponent n : ℕ) : ℤ)
  push_cast
  rw [thetaForwardExponent_cast, thetaBackwardExponent_cast,
    thetaForwardExponent_cast, thetaBackwardExponent_cast]
  exact class4_exp_r n

/-- Sign for the class-4 term: the LHS carries an extra `(-1)` relative to the
residual theta (the odd-difference sign from `class4_sign_parity`). -/
private theorem class4_sign_nat (n : ℤ) :
    (-1 : ℂ) ^ (thetaForwardExponent (5 * n - 1) + thetaBackwardExponent (5 * n - 1)) =
      -((-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n)) := by
  let u : ℤ := thetaForwardInteger (5 * n - 1) + thetaBackwardInteger (5 * n - 1)
  let v : ℤ := thetaForwardInteger n + thetaBackwardInteger n
  have hu : ((thetaForwardExponent (5 * n - 1) + thetaBackwardExponent (5 * n - 1) : ℕ) : ℤ) = u := by
    dsimp [u]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hv : ((thetaForwardExponent n + thetaBackwardExponent n : ℕ) : ℤ) = v := by
    dsimp [v]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hsign : (u.negOnePow : ℂ) = -((v.negOnePow) : ℂ) := by
    dsimp [u, v]
    exact class4_sign_parity n
  rw [← zpow_natCast, ← zpow_natCast]
  rw [hu]
  rw [hv]
  rw [← (Int.cast_negOnePow ℂ u)]
  rw [← (Int.cast_negOnePow ℂ v)]
  exact hsign

/-! ## Termwise class-0 dissection (`m = 5n`) -/

/-- The canonical monomial both sides of the class-0 termwise identity reduce
to. -/
def class0_CN (lambda r : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n)
    * lambda ^ (10 * thetaForwardExponent n + 15 * thetaBackwardExponent n)
    * r ^ (35 * thetaForwardExponent n + 40 * thetaBackwardExponent n)

/-- Sign powers on the left (class-0) side. -/
private lemma class0_lhs_sign (n : ℤ) :
    (-1 : ℂ) ^ thetaForwardExponent (5 * n) *
      (-1 : ℂ) ^ thetaBackwardExponent (5 * n) =
    (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) := by
  rw [← pow_add, class0_sign_nat]

/-- λ powers on the left (class-0) side. -/
private lemma class0_lhs_lambda (lambda : ℂ) (n : ℤ) :
    lambda ^ thetaBackwardExponent (5 * n) =
    lambda ^ (10 * thetaForwardExponent n + 15 * thetaBackwardExponent n) := by
  rw [class0_exp_lambda_nat]

/-- r powers on the left (class-0) side. -/
private lemma class0_lhs_r (r : ℂ) (n : ℤ) :
    r ^ thetaForwardExponent (5 * n) * r ^ (2 * thetaBackwardExponent (5 * n)) =
    r ^ (35 * thetaForwardExponent n + 40 * thetaBackwardExponent n) := by
  rw [← pow_add, class0_exp_r_nat]

/-- LHS placement: the left side of `class0_T` reduces to `class0_CN`. -/
private theorem class0_T_lhs_eq (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n) =
      class0_CN lambda r n := by
  unfold class0_CN
  rw [ramanujanThetaTerm]
  rw [show (-r : ℂ) = (-1 : ℂ) * r by ring]
  rw [show (-(lambda * r ^ 2) : ℂ) = (-1 : ℂ) * (lambda * r ^ 2) by ring]
  simp only [mul_pow, pow_mul]
  calc
    _ = ((-1 : ℂ) ^ thetaForwardExponent (5 * n) *
          (-1 : ℂ) ^ thetaBackwardExponent (5 * n)) *
        lambda ^ thetaBackwardExponent (5 * n) *
        (r ^ thetaForwardExponent (5 * n) * r ^ (2 * thetaBackwardExponent (5 * n))) := by
        ring
    _ = (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (10 * thetaForwardExponent n + 15 * thetaBackwardExponent n) *
        r ^ (35 * thetaForwardExponent n + 40 * thetaBackwardExponent n) := by
        rw [← class0_lhs_sign, ← class0_lhs_lambda, ← class0_lhs_r]

/-- Sign powers on the right (class-0) side. -/
private lemma class0_rhs_sign (n : ℤ) :
    (-1 : ℂ) ^ thetaForwardExponent n *
      (-1 : ℂ) ^ thetaBackwardExponent n =
    (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) := by
  rw [← pow_add]

/-- λ powers on the right (class-0) side. -/
private lemma class0_rhs_lambda (lambda : ℂ) (n : ℤ) :
    lambda ^ (10 * thetaForwardExponent n) *
      lambda ^ (15 * thetaBackwardExponent n) =
    lambda ^ (10 * thetaForwardExponent n + 15 * thetaBackwardExponent n) := by
  rw [← pow_add]

/-- r powers on the right (class-0) side. -/
private lemma class0_rhs_r (r : ℂ) (n : ℤ) :
    r ^ (35 * thetaForwardExponent n) * r ^ (40 * thetaBackwardExponent n) =
    r ^ (35 * thetaForwardExponent n + 40 * thetaBackwardExponent n) := by
  rw [← pow_add]

/-- RHS placement: the right side of `class0_T` reduces to `class0_CN`. -/
private theorem class0_T_rhs_eq (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-(lambda ^ 10 * r ^ 35)) (-(lambda ^ 15 * r ^ 40)) n =
      class0_CN lambda r n := by
  unfold class0_CN
  rw [ramanujanThetaTerm]
  rw [show (-(lambda ^ 10 * r ^ 35) : ℂ) = (-1 : ℂ) * (lambda ^ 10 * r ^ 35) by ring]
  rw [show (-(lambda ^ 15 * r ^ 40) : ℂ) = (-1 : ℂ) * (lambda ^ 15 * r ^ 40) by ring]
  simp only [mul_pow]
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  calc
    _ = ((-1 : ℂ) ^ thetaForwardExponent n *
          (lambda ^ (10 * thetaForwardExponent n) *
            r ^ (35 * thetaForwardExponent n))) *
        ((-1 : ℂ) ^ thetaBackwardExponent n *
          (lambda ^ (15 * thetaBackwardExponent n) *
            r ^ (40 * thetaBackwardExponent n))) := by
        ring
    _ = ((-1 : ℂ) ^ thetaForwardExponent n *
          (-1 : ℂ) ^ thetaBackwardExponent n) *
        (lambda ^ (10 * thetaForwardExponent n) *
          lambda ^ (15 * thetaBackwardExponent n)) *
        (r ^ (35 * thetaForwardExponent n) * r ^ (40 * thetaBackwardExponent n)) := by
        ring
    _ = (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (10 * thetaForwardExponent n + 15 * thetaBackwardExponent n) *
        r ^ (35 * thetaForwardExponent n + 40 * thetaBackwardExponent n) := by
        rw [← class0_rhs_sign, ← class0_rhs_lambda, ← class0_rhs_r]

/-- Termwise class-0 dissection identity. -/
theorem class0_T (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n) =
      ramanujanThetaTerm (-(lambda ^ 10 * r ^ 35)) (-(lambda ^ 15 * r ^ 40)) n := by
  exact (class0_T_lhs_eq lambda r n).trans (class0_T_rhs_eq lambda r n).symm

/-! ## Termwise class-2 dissection (`m = 5n + 2`) -/

/-- The canonical monomial both sides of the class-2 termwise identity reduce
to. -/
def class2_CN (lambda r : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n)
    * lambda ^ (1 + 20 * thetaForwardExponent n + 5 * thetaBackwardExponent n)
    * r ^ (5 + 65 * thetaForwardExponent n + 10 * thetaBackwardExponent n)

/-- Sign powers on the left (class-2) side. -/
private lemma class2_lhs_sign (n : ℤ) :
    (-1 : ℂ) ^ thetaForwardExponent (5 * n + 2) *
      (-1 : ℂ) ^ thetaBackwardExponent (5 * n + 2) =
    (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) := by
  rw [← pow_add, class2_sign_nat]

/-- λ powers on the left (class-2) side. -/
private lemma class2_lhs_lambda (lambda : ℂ) (n : ℤ) :
    lambda ^ thetaBackwardExponent (5 * n + 2) =
    lambda ^ (1 + 20 * thetaForwardExponent n + 5 * thetaBackwardExponent n) := by
  rw [class2_exp_lambda_nat]

/-- r powers on the left (class-2) side. -/
private lemma class2_lhs_r (r : ℂ) (n : ℤ) :
    r ^ thetaForwardExponent (5 * n + 2) * r ^ (2 * thetaBackwardExponent (5 * n + 2)) =
    r ^ (5 + 65 * thetaForwardExponent n + 10 * thetaBackwardExponent n) := by
  rw [← pow_add, class2_exp_r_nat]

/-- LHS placement: the left side of `class2_T` reduces to `class2_CN`. -/
private theorem class2_T_lhs_eq (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n + 2) =
      class2_CN lambda r n := by
  unfold class2_CN
  rw [ramanujanThetaTerm]
  rw [show (-r : ℂ) = (-1 : ℂ) * r by ring]
  rw [show (-(lambda * r ^ 2) : ℂ) = (-1 : ℂ) * (lambda * r ^ 2) by ring]
  simp only [mul_pow, pow_mul]
  calc
    _ = ((-1 : ℂ) ^ thetaForwardExponent (5 * n + 2) *
          (-1 : ℂ) ^ thetaBackwardExponent (5 * n + 2)) *
        lambda ^ thetaBackwardExponent (5 * n + 2) *
        (r ^ thetaForwardExponent (5 * n + 2) * r ^ (2 * thetaBackwardExponent (5 * n + 2))) := by
        ring
    _ = (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (1 + 20 * thetaForwardExponent n + 5 * thetaBackwardExponent n) *
        r ^ (5 + 65 * thetaForwardExponent n + 10 * thetaBackwardExponent n) := by
        rw [← class2_lhs_sign, ← class2_lhs_lambda, ← class2_lhs_r]

/-- RHS placement: the right side of `class2_T` reduces to `class2_CN`. -/
private theorem class2_T_rhs_eq (lambda r : ℂ) (n : ℤ) :
    (lambda * r ^ 5) * ramanujanThetaTerm (-(lambda ^ 20 * r ^ 65))
        (-(lambda ^ 5 * r ^ 10)) n =
      class2_CN lambda r n := by
  unfold class2_CN
  rw [ramanujanThetaTerm]
  rw [show (-(lambda ^ 20 * r ^ 65) : ℂ) = (-1 : ℂ) * (lambda ^ 20 * r ^ 65) by ring]
  rw [show (-(lambda ^ 5 * r ^ 10) : ℂ) = (-1 : ℂ) * (lambda ^ 5 * r ^ 10) by ring]
  simp only [mul_pow]
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  calc
    _ = (lambda ^ 1 * r ^ 5) *
          ((-1 : ℂ) ^ thetaForwardExponent n *
            (lambda ^ (20 * thetaForwardExponent n) *
              r ^ (65 * thetaForwardExponent n))) *
          ((-1 : ℂ) ^ thetaBackwardExponent n *
            (lambda ^ (5 * thetaBackwardExponent n) *
              r ^ (10 * thetaBackwardExponent n))) := by
          ring
    _ = ((-1 : ℂ) ^ thetaForwardExponent n *
          (-1 : ℂ) ^ thetaBackwardExponent n) *
        (lambda ^ 1 * lambda ^ (20 * thetaForwardExponent n) *
          lambda ^ (5 * thetaBackwardExponent n)) *
        (r ^ 5 * r ^ (65 * thetaForwardExponent n) *
          r ^ (10 * thetaBackwardExponent n)) := by
        ring
    _ = (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (1 + 20 * thetaForwardExponent n + 5 * thetaBackwardExponent n) *
        r ^ (5 + 65 * thetaForwardExponent n + 10 * thetaBackwardExponent n) := by
        simp only [pow_add]

/-- Termwise class-2 dissection identity. -/
theorem class2_T (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n + 2) =
      (lambda * r ^ 5) * ramanujanThetaTerm (-(lambda ^ 20 * r ^ 65))
        (-(lambda ^ 5 * r ^ 10)) n := by
  exact (class2_T_lhs_eq lambda r n).trans (class2_T_rhs_eq lambda r n).symm

/-! ## Termwise class-3 dissection (`m = 5n - 2`) -/

/-- The canonical monomial both sides of the class-3 termwise identity reduce
to. -/
def class3_CN (lambda r : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n)
    * lambda ^ (3 + 25 * thetaBackwardExponent n)
    * r ^ (7 + 5 * thetaForwardExponent n + 70 * thetaBackwardExponent n)

/-- Sign powers on the left (class-3) side. -/
private lemma class3_lhs_sign (n : ℤ) :
    (-1 : ℂ) ^ thetaForwardExponent (5 * n - 2) *
      (-1 : ℂ) ^ thetaBackwardExponent (5 * n - 2) =
    (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) := by
  rw [← pow_add, class3_sign_nat]

/-- λ powers on the left (class-3) side. -/
private lemma class3_lhs_lambda (lambda : ℂ) (n : ℤ) :
    lambda ^ thetaBackwardExponent (5 * n - 2) =
    lambda ^ (3 + 25 * thetaBackwardExponent n) := by
  rw [class3_exp_lambda_nat]

/-- r powers on the left (class-3) side. -/
private lemma class3_lhs_r (r : ℂ) (n : ℤ) :
    r ^ thetaForwardExponent (5 * n - 2) * r ^ (2 * thetaBackwardExponent (5 * n - 2)) =
    r ^ (7 + 5 * thetaForwardExponent n + 70 * thetaBackwardExponent n) := by
  rw [← pow_add, class3_exp_r_nat]

/-- LHS placement: the left side of `class3_T` reduces to `class3_CN`. -/
private theorem class3_T_lhs_eq (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n - 2) =
      class3_CN lambda r n := by
  unfold class3_CN
  rw [ramanujanThetaTerm]
  rw [show (-r : ℂ) = (-1 : ℂ) * r by ring]
  rw [show (-(lambda * r ^ 2) : ℂ) = (-1 : ℂ) * (lambda * r ^ 2) by ring]
  simp only [mul_pow, pow_mul]
  calc
    _ = ((-1 : ℂ) ^ thetaForwardExponent (5 * n - 2) *
          (-1 : ℂ) ^ thetaBackwardExponent (5 * n - 2)) *
        lambda ^ thetaBackwardExponent (5 * n - 2) *
        (r ^ thetaForwardExponent (5 * n - 2) * r ^ (2 * thetaBackwardExponent (5 * n - 2))) := by
        ring
    _ = (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (3 + 25 * thetaBackwardExponent n) *
        r ^ (7 + 5 * thetaForwardExponent n + 70 * thetaBackwardExponent n) := by
        rw [← class3_lhs_sign, ← class3_lhs_lambda, ← class3_lhs_r]

/-- RHS placement: the right side of `class3_T` reduces to `class3_CN`. -/
private theorem class3_T_rhs_eq (lambda r : ℂ) (n : ℤ) :
    (lambda ^ 3 * r ^ 7) * ramanujanThetaTerm (-(r ^ 5))
        (-(lambda ^ 25 * r ^ 70)) n =
      class3_CN lambda r n := by
  unfold class3_CN
  rw [ramanujanThetaTerm]
  rw [show (-(r ^ 5) : ℂ) = (-1 : ℂ) * (r ^ 5) by ring]
  rw [show (-(lambda ^ 25 * r ^ 70) : ℂ) = (-1 : ℂ) * (lambda ^ 25 * r ^ 70) by ring]
  simp only [mul_pow]
  rw [← pow_mul, ← pow_mul]
  calc
    _ = (lambda ^ 3 * r ^ 7) *
          ((-1 : ℂ) ^ thetaForwardExponent n * r ^ (5 * thetaForwardExponent n)) *
          ((-1 : ℂ) ^ thetaBackwardExponent n *
            (lambda ^ (25 * thetaBackwardExponent n) *
              r ^ (70 * thetaBackwardExponent n))) := by
          ring
    _ = ((-1 : ℂ) ^ thetaForwardExponent n *
          (-1 : ℂ) ^ thetaBackwardExponent n) *
        (lambda ^ 3 * lambda ^ (25 * thetaBackwardExponent n)) *
        (r ^ 7 * r ^ (5 * thetaForwardExponent n) *
          r ^ (70 * thetaBackwardExponent n)) := by
        ring
    _ = (-1 : ℂ) ^ (thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (3 + 25 * thetaBackwardExponent n) *
        r ^ (7 + 5 * thetaForwardExponent n + 70 * thetaBackwardExponent n) := by
        simp only [pow_add]

/-- Termwise class-3 dissection identity. -/
theorem class3_T (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n - 2) =
      (lambda ^ 3 * r ^ 7) * ramanujanThetaTerm (-(r ^ 5))
        (-(lambda ^ 25 * r ^ 70)) n := by
  exact (class3_T_lhs_eq lambda r n).trans (class3_T_rhs_eq lambda r n).symm

/-! ## Termwise class-4 dissection (`m = 5n - 1`) -/

/-- Sign match for the class-4 term: the two `(-1)`-powers from the shifted
index (`Tf(5n-1)+Tb(5n-1)`, odd difference) equal `1+Tf(n)+Tb(n)`, absorbing
the prefactor `-` of `-λr²`. -/
private lemma class4_sign_match (n : ℤ) :
    (-1 : ℂ) ^ (thetaForwardExponent (5 * n - 1) + thetaBackwardExponent (5 * n - 1)) =
      (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n) := by
  rw [class4_sign_nat]
  rw [show 1 + thetaForwardExponent n + thetaBackwardExponent n =
      (thetaForwardExponent n + thetaBackwardExponent n) + 1 by omega]
  conv_rhs => rw [pow_add]
  rw [pow_one]
  rw [mul_comm, neg_mul, one_mul]

/-- The canonical monomial both sides of the class-4 termwise identity reduce
to. -/
def class4_CN (lambda r : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n)
    * lambda ^ (1 + 5 * thetaForwardExponent n + 20 * thetaBackwardExponent n)
    * r ^ (2 + 20 * thetaForwardExponent n + 55 * thetaBackwardExponent n)

/-- Sign powers on the left (class-4) side. -/
private lemma class4_lhs_sign (n : ℤ) :
    (-1 : ℂ) ^ thetaForwardExponent (5 * n - 1) *
      (-1 : ℂ) ^ thetaBackwardExponent (5 * n - 1) =
    (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n) := by
  rw [← pow_add]
  exact class4_sign_match n

/-- λ powers on the left (class-4) side. -/
private lemma class4_lhs_lambda (lambda : ℂ) (n : ℤ) :
    lambda ^ thetaBackwardExponent (5 * n - 1) =
    lambda ^ (1 + 5 * thetaForwardExponent n + 20 * thetaBackwardExponent n) := by
  rw [class4_exp_lambda_nat]

/-- r powers on the left (class-4) side. -/
private lemma class4_lhs_r (r : ℂ) (n : ℤ) :
    r ^ thetaForwardExponent (5 * n - 1) * r ^ (2 * thetaBackwardExponent (5 * n - 1)) =
    r ^ (2 + 20 * thetaForwardExponent n + 55 * thetaBackwardExponent n) := by
  rw [← pow_add, class4_exp_r_nat]

/-- LHS placement: the left side of `class4_T` reduces to `class4_CN`. -/
private theorem class4_T_lhs_eq (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n - 1) =
      class4_CN lambda r n := by
  unfold class4_CN
  rw [ramanujanThetaTerm]
  rw [show (-r : ℂ) = (-1 : ℂ) * r by ring]
  rw [show (-(lambda * r ^ 2) : ℂ) = (-1 : ℂ) * (lambda * r ^ 2) by ring]
  simp only [mul_pow, pow_mul]
  calc
    _ = ((-1 : ℂ) ^ thetaForwardExponent (5 * n - 1) *
          (-1 : ℂ) ^ thetaBackwardExponent (5 * n - 1)) *
        lambda ^ thetaBackwardExponent (5 * n - 1) *
        (r ^ thetaForwardExponent (5 * n - 1) * r ^ (2 * thetaBackwardExponent (5 * n - 1))) := by
        ring
    _ = (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (1 + 5 * thetaForwardExponent n + 20 * thetaBackwardExponent n) *
        r ^ (2 + 20 * thetaForwardExponent n + 55 * thetaBackwardExponent n) := by
        rw [← class4_lhs_sign, ← class4_lhs_lambda, ← class4_lhs_r]

/-- RHS placement: the right side of `class4_T` reduces to `class4_CN`. -/
private theorem class4_T_rhs_eq (lambda r : ℂ) (n : ℤ) :
    (-(lambda * r ^ 2)) * ramanujanThetaTerm (-(lambda ^ 5 * r ^ 20))
        (-(lambda ^ 20 * r ^ 55)) n =
      class4_CN lambda r n := by
  unfold class4_CN
  rw [ramanujanThetaTerm]
  rw [show (-(lambda * r ^ 2) : ℂ) = (-1 : ℂ) * (lambda * r ^ 2) by ring]
  rw [show (-(lambda ^ 5 * r ^ 20) : ℂ) = (-1 : ℂ) * (lambda ^ 5 * r ^ 20) by ring]
  rw [show (-(lambda ^ 20 * r ^ 55) : ℂ) = (-1 : ℂ) * (lambda ^ 20 * r ^ 55) by ring]
  simp only [mul_pow]
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  calc
    _ = (-1 : ℂ) * (lambda ^ 1 * r ^ 2) *
          ((-1 : ℂ) ^ thetaForwardExponent n *
            (lambda ^ (5 * thetaForwardExponent n) *
              r ^ (20 * thetaForwardExponent n))) *
          ((-1 : ℂ) ^ thetaBackwardExponent n *
            (lambda ^ (20 * thetaBackwardExponent n) *
              r ^ (55 * thetaBackwardExponent n))) := by
          ring
    _ = ((-1 : ℂ) ^ 1 * (-1 : ℂ) ^ thetaForwardExponent n *
          (-1 : ℂ) ^ thetaBackwardExponent n) *
        (lambda ^ 1 * lambda ^ (5 * thetaForwardExponent n) *
          lambda ^ (20 * thetaBackwardExponent n)) *
        (r ^ 2 * r ^ (20 * thetaForwardExponent n) *
          r ^ (55 * thetaBackwardExponent n)) := by
        ring
    _ = (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (1 + 5 * thetaForwardExponent n + 20 * thetaBackwardExponent n) *
        r ^ (2 + 20 * thetaForwardExponent n + 55 * thetaBackwardExponent n) := by
        simp only [pow_add]

/-- Termwise class-4 dissection identity. -/
theorem class4_T (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n - 1) =
      (-(lambda * r ^ 2)) * ramanujanThetaTerm (-(lambda ^ 5 * r ^ 20))
        (-(lambda ^ 20 * r ^ 55)) n := by
  exact (class4_T_lhs_eq lambda r n).trans (class4_T_rhs_eq lambda r n).symm

end Entry_1_2_2_Probe

end RNotes

end

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
Probe: tsum over ℤ split into five residue classes mod 5.

`ℤ ≃ Fin 5 × ℤ` via `m ↦ (toNat(m%5), (m - m%5)/5)` and the inverse
`(t, n) ↦ 5*n + t.val`.  Then `∑'` reindexes by `Equiv.tsum_eq`, the product
collapses by `Summable.tsum_prod'`, and the finite outer `Fin 5` collapses to a
finite sum.
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace RNotes

/-- `(m % 5)` as a `Fin 5` element. -/
def modFiveResidue (m : ℤ) : Fin 5 :=
  ⟨Int.toNat (m % 5), by
    have hl : m % 5 < (5 : ℤ) := Int.emod_lt_of_pos m (by norm_num)
    have hnn : 0 ≤ m % 5 := Int.emod_nonneg m (by norm_num)
    have hz : ((Int.toNat (m % 5) : ℤ) < 5) := by
      rw [Int.toNat_of_nonneg hnn]
      exact hl
    exact_mod_cast hz⟩

/-- The residue-quotient bijection `ℤ ≃ Fin 5 × ℤ`. -/
def modFiveEquiv : ℤ ≃ (Fin 5 × ℤ) where
  toFun m := (modFiveResidue m, (m - m % 5) / 5)
  invFun p := 5 * p.2 + (p.1.val : ℤ)
  right_inv p := by
    rcases p with ⟨t, n⟩
    have hn : (t.val : ℤ) < (5 : ℤ) := by exact_mod_cast t.isLt
    have hnn : 0 ≤ (t.val : ℤ) := by exact_mod_cast Nat.zero_le _
    have hmod : (5 * n + (t.val : ℤ)) % 5 = (t.val : ℤ) := by
      rw [Int.add_emod]
      rw [show (5 * n) % 5 = (0 : ℤ) by rw [Int.mul_emod]; norm_num]
      simp
      exact Int.emod_eq_of_lt hnn hn
    have hq : ((5 * n + (t.val : ℤ)) - (5 * n + (t.val : ℤ)) % 5) / 5 = n := by
      rw [hmod]
      rw [show (5 * n + (t.val : ℤ) - (t.val : ℤ)) = 5 * n by ring]
      exact Int.mul_ediv_cancel_left n (by norm_num)
    apply Prod.ext
    · apply Fin.ext
      show Int.toNat ((5 * n + (t.val : ℤ)) % 5) = t.val
      rw [hmod]
      exact_mod_cast (Int.toNat_of_nonneg hnn)
    · exact hq
  left_inv m := by
    change 5 * ((m - m % 5) / 5) + Int.toNat (m % 5) = m
    have hmain : (m - m % 5) / 5 = m / 5 := by
      rw [show m - m % 5 = 5 * (m / 5) by rw [mul_comm]; omega]
      exact Int.mul_ediv_cancel_left (m / 5) (by norm_num)
    rw [hmain]
    have hnn : 0 ≤ m % 5 := Int.emod_nonneg m (by norm_num)
    rw [← Int.toNat_of_nonneg hnn]
    omega

/-- Split a summable tsum over ℤ into its five mod-5 residue-class sums. -/
lemma tsum_split_mod5 (f : ℤ → ℂ) (hf : Summable f) :
    (∑' m : ℤ, f m) =
      (∑' n : ℤ, f (5 * n + 0)) + (∑' n : ℤ, f (5 * n + 1)) +
      (∑' n : ℤ, f (5 * n + 2)) + (∑' n : ℤ, f (5 * n + 3)) +
      (∑' n : ℤ, f (5 * n + 4)) := by
  -- f∘modFiveEquiv.symm is summable (pullback of hf under the bijection)
  have hs : Summable (fun c : Fin 5 × ℤ => f (5 * c.2 + (c.1.val : ℤ))) := by
    first | exact (hf.comp_injective modFiveEquiv.symm.injective) | (have hsimpa_aux := (hf.comp_injective modFiveEquiv.symm.injective); simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hf.comp_injective modFiveEquiv.symm.injective); simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using (hf.comp_injective modFiveEquiv.symm.injective)
  -- per-class summability
  have h1 : ∀ b : Fin 5, Summable (fun n : ℤ => f (5 * n + (b.val : ℤ))) := by
    intro b
    exact hf.comp_injective (show Function.Injective (fun n : ℤ => 5 * n + (b.val : ℤ)) by
      intro x y h
      apply mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0)
      linarith)
  rw [← modFiveEquiv.symm.tsum_eq f]
  change (∑' c : Fin 5 × ℤ, f (5 * c.2 + (c.1.val : ℤ))) = _
  rw [Summable.tsum_prod' hs h1]
  -- ∑' b : Fin 5, ∑' n, f (5*n + b.val) ; collapse finite outer
  simp [Fin.sum_univ_five, add_comm, add_assoc]

end RNotes

end
end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
Probe: summed mod-5 dissection of `T(λ,r) = f(-r,-λr²)`.

Applying `tsum_split_mod5` to the term series of `T` and reindexing each
residue class by the verified termwise factorizations (`class0_T` … `class4_T`)
yields the five-class dissection of `T`.  This file proves each class sum and
then assembles the summed identity needed for `firstCleared`:

```text
T = R0 + R1 + R2 + R3 + R4
R0 = f(-λ^10 r^35,-λ^15 r^40)
R1 = -r·A(λ,r^5)          (after f(a,b)=f(b,a) symmetry)
R2 = λr^5·f(-λ^5 r^10,-λ^20 r^65)
R3 = λ^3 r^7·f(-r^5,-λ^25 r^70)
R4 = -λr^2·f(-λ^5 r^20,-λ^20 r^55)
```

so that `NP(λ,r^5) - r^2 NQ(λ,r^5) = r A(λ,r^5) + T(λ,r)`.
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace RNotes

namespace Entry_1_2_2_Probe

/-- The `m`-th term of `T(λ,r)`. -/
def Tterm (lambda r : ℂ) (m : ℤ) : ℂ :=
  ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) m

/-- Class-0 residue sum: `Σ' m≡0 (mod 5) Tterm m` reindexed as `Σ' n Tterm(5n)`. -/
theorem class0_sum (lambda r : ℂ) (hs : Summable (Tterm lambda r)) :
    (∑' n : ℤ, Tterm lambda r (5 * n + 0)) =
      ramanujanTheta (-(lambda ^ 10 * r ^ 35)) (-(lambda ^ 15 * r ^ 40)) := by
  unfold Tterm
  rw [ramanujanTheta]
  refine tsum_congr ?_
  intro n
  simpa using class0_T lambda r n

/-- Class-2 residue sum. -/
theorem class2_sum (lambda r : ℂ) (hs : Summable (Tterm lambda r)) :
    (∑' n : ℤ, Tterm lambda r (5 * n + 2)) =
      (lambda * r ^ 5) * ramanujanTheta (-(lambda ^ 20 * r ^ 65))
        (-(lambda ^ 5 * r ^ 10)) := by
  unfold Tterm
  rw [ramanujanTheta]
  rw [← tsum_mul_left]
  refine tsum_congr ?_
  intro n
  exact class2_T lambda r n

/-- Class-1 residue sum: `Σ' n Tterm(5n+1) = -r·f(-λ^15 r^50,-λ^10 r^25)`. -/
theorem class1_sum (lambda r : ℂ) (hs : Summable (Tterm lambda r)) :
    (∑' n : ℤ, Tterm lambda r (5 * n + 1)) =
      (-r : ℂ) * ramanujanTheta (-(lambda ^ 15 * r ^ 50))
        (-(lambda ^ 10 * r ^ 25)) := by
  unfold Tterm
  rw [ramanujanTheta]
  rw [← tsum_mul_left]
  refine tsum_congr ?_
  intro n
  exact class1_T lambda r n

/-- Class-3 residue sum: reindex `5n+3 = 5(n+1)-2` then apply `class3_T`. -/
theorem class3_sum (lambda r : ℂ) (hs : Summable (Tterm lambda r)) :
    (∑' n : ℤ, Tterm lambda r (5 * n + 3)) =
      (lambda ^ 3 * r ^ 7) * ramanujanTheta (-(r ^ 5)) (-(lambda ^ 25 * r ^ 70)) := by
  have hreindex :
      (∑' n : ℤ, Tterm lambda r (5 * n + 3)) =
        (∑' n : ℤ, Tterm lambda r (5 * n - 2)) := by
    calc
      (∑' n : ℤ, Tterm lambda r (5 * n + 3))
          = ∑' n : ℤ, Tterm lambda r (5 * (n + 1) - 2) := by
              refine tsum_congr ?_
              intro n
              congr 1
              ring
      _ = ∑' n : ℤ, Tterm lambda r (5 * n - 2) := by
              apply (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ =>
                Tterm lambda r (5 * k - 2))
  rw [hreindex]
  unfold Tterm
  rw [ramanujanTheta]
  rw [← tsum_mul_left]
  refine tsum_congr ?_
  intro n
  exact class3_T lambda r n

/-- Class-4 residue sum: reindex `5n+4 = 5(n+1)-1` then apply `class4_T`. -/
theorem class4_sum (lambda r : ℂ) (hs : Summable (Tterm lambda r)) :
    (∑' n : ℤ, Tterm lambda r (5 * n + 4)) =
      (-(lambda * r ^ 2)) * ramanujanTheta (-(lambda ^ 5 * r ^ 20))
        (-(lambda ^ 20 * r ^ 55)) := by
  have hreindex :
      (∑' n : ℤ, Tterm lambda r (5 * n + 4)) =
        (∑' n : ℤ, Tterm lambda r (5 * n - 1)) := by
    calc
      (∑' n : ℤ, Tterm lambda r (5 * n + 4))
          = ∑' n : ℤ, Tterm lambda r (5 * (n + 1) - 1) := by
              refine tsum_congr ?_
              intro n
              congr 1
              ring
      _ = ∑' n : ℤ, Tterm lambda r (5 * n - 1) := by
              apply (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ =>
                Tterm lambda r (5 * k - 1))
  rw [hreindex]
  unfold Tterm
  rw [ramanujanTheta]
  rw [← tsum_mul_left]
  refine tsum_congr ?_
  intro n
  exact class4_T lambda r n

/-- `f(a,b) = f(b,a)` symmetry of the bilateral theta function: the reindexing
`n ↦ -n` exchanges the two parameters. -/
theorem ramanujanTheta_swap (a b : ℂ) :
    ramanujanTheta a b = ramanujanTheta b a := by
  rw [ramanujanTheta, ramanujanTheta]
  calc
    (∑' n : ℤ, ramanujanThetaTerm a b n) =
        ∑' n : ℤ, ramanujanThetaTerm a b (-n) := by
      exact ((Equiv.neg ℤ).tsum_eq (ramanujanThetaTerm a b)).symm
    _ = ∑' n : ℤ, ramanujanThetaTerm b a n := by
      exact tsum_congr fun n => ramanujanThetaTerm_swap_neg a b n

/-- The mod-5 dissection of `T(λ,r) = f(-r,-λr²)` into five theta pieces used
by the cleared (1.2.1):

```text
T = P0 + P2 + Q2 + Q1 + (-r)·A(λ,r^5)
```
where the class-1 residue sum `-r·f(-λ^15r^50,-λ^10r^25)` becomes
`-r·A(λ,r^5)` after the `f(a,b)=f(b,a)` symmetry, and the class-2 residue sum
`λr⁵·f(-λ^20r^65,-λ^5r^10)` becomes the symmetrized `P2`. -/
theorem Tterm_dissection (lambda r : ℂ) (hsum : Summable (Tterm lambda r)) :
    ramanujanTheta (-r) (-(lambda * r ^ 2)) =
      ramanujanTheta (-(lambda ^ 10 * r ^ 35)) (-(lambda ^ 15 * r ^ 40)) +
        (lambda * r ^ 5) * ramanujanTheta (-(lambda ^ 5 * r ^ 10)) (-(lambda ^ 20 * r ^ 65)) +
        (lambda ^ 3 * r ^ 7) * ramanujanTheta (-(r ^ 5)) (-(lambda ^ 25 * r ^ 70)) +
        (-(lambda * r ^ 2)) * ramanujanTheta (-(lambda ^ 5 * r ^ 20)) (-(lambda ^ 20 * r ^ 55)) +
        (-r) * ramanujanTheta (-(lambda ^ 10 * r ^ 25)) (-(lambda ^ 15 * r ^ 50)) := by
  have hswap1 :
      (-r : ℂ) * ramanujanTheta (-(lambda ^ 15 * r ^ 50)) (-(lambda ^ 10 * r ^ 25)) =
        (-r : ℂ) * ramanujanTheta (-(lambda ^ 10 * r ^ 25)) (-(lambda ^ 15 * r ^ 50)) := by
    rw [ramanujanTheta_swap]
  have hswap2 :
      (lambda * r ^ 5) * ramanujanTheta (-(lambda ^ 20 * r ^ 65)) (-(lambda ^ 5 * r ^ 10)) =
        (lambda * r ^ 5) * ramanujanTheta (-(lambda ^ 5 * r ^ 10)) (-(lambda ^ 20 * r ^ 65)) := by
    rw [ramanujanTheta_swap]
  rw [ramanujanTheta]
  calc
    (∑' m : ℤ, ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) m)
        = (∑' n : ℤ, ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n + 0)) +
          (∑' n : ℤ, ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n + 1)) +
          (∑' n : ℤ, ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n + 2)) +
          (∑' n : ℤ, ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n + 3)) +
          (∑' n : ℤ, ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n + 4)) := by
      exact tsum_split_mod5 (ramanujanThetaTerm (-r) (-(lambda * r ^ 2))) hsum
    _ = ramanujanTheta (-(lambda ^ 10 * r ^ 35)) (-(lambda ^ 15 * r ^ 40)) +
        (lambda * r ^ 5) * ramanujanTheta (-(lambda ^ 5 * r ^ 10)) (-(lambda ^ 20 * r ^ 65)) +
        (lambda ^ 3 * r ^ 7) * ramanujanTheta (-(r ^ 5)) (-(lambda ^ 25 * r ^ 70)) +
        (-(lambda * r ^ 2)) * ramanujanTheta (-(lambda ^ 5 * r ^ 20)) (-(lambda ^ 20 * r ^ 55)) +
        (-r) * ramanujanTheta (-(lambda ^ 10 * r ^ 25)) (-(lambda ^ 15 * r ^ 50)) := by
      change (∑' n : ℤ, Tterm lambda r (5 * n + 0)) +
        (∑' n : ℤ, Tterm lambda r (5 * n + 1)) +
        (∑' n : ℤ, Tterm lambda r (5 * n + 2)) +
        (∑' n : ℤ, Tterm lambda r (5 * n + 3)) +
        (∑' n : ℤ, Tterm lambda r (5 * n + 4)) =
          ramanujanTheta (-(lambda ^ 10 * r ^ 35)) (-(lambda ^ 15 * r ^ 40)) +
        (lambda * r ^ 5) * ramanujanTheta (-(lambda ^ 5 * r ^ 10)) (-(lambda ^ 20 * r ^ 65)) +
        (lambda ^ 3 * r ^ 7) * ramanujanTheta (-(r ^ 5)) (-(lambda ^ 25 * r ^ 70)) +
        (-(lambda * r ^ 2)) * ramanujanTheta (-(lambda ^ 5 * r ^ 20)) (-(lambda ^ 20 * r ^ 55)) +
        (-r) * ramanujanTheta (-(lambda ^ 10 * r ^ 25)) (-(lambda ^ 15 * r ^ 50))
      rw [class0_sum lambda r hsum, class1_sum lambda r hsum, class2_sum lambda r hsum,
        class3_sum lambda r hsum, class4_sum lambda r hsum]
      rw [hswap1, hswap2]
      ring

end Entry_1_2_2_Probe

end RNotes

end
end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 1.2.2: definitions and the first identity

Andrews--Berndt, Part I, Entry 1.2.2 (lost notebook p. 207; printed
pp. 16--18, PDF pp. 27--29).  Ramanujan lists three identities relating two
functions `P` and `Q` in two variables.  In the book's notation with
Ramanujan's theta function `f(a,b)`,

```text
P = [ f(-λ^10 q^7, -λ^15 q^8) + λ q f(-λ^5 q^2, -λ^20 q^13) ]
    / [ q^(1/5) f(-λ^10 q^5, -λ^15 q^10) ]
Q = [ λ f(-λ^5 q^4, -λ^20 q^11) - λ^3 q f(-q, -λ^25 q^14) ]
    / [ q^(-1/5) f(-λ^10 q^5, -λ^15 q^10) ]
```

(equations (1.2.9),(1.2.10)), and

```text
P - Q = 1 + f(-q^(1/5), -λ q^(2/5)) / (q^(1/5) f(-λ^10 q^5, -λ^15 q^10))   (1.2.1)
P Q   = 1 - f(-λ, -λ^4 q^3) f(-λ^2 q, -λ^3 q^2)
            / f(-λ^10 q^5, -λ^15 q^10)^2                                     (1.2.2)
P^5 - Q^5 = 1 + 5 P Q + 5 P^2 Q^2
            + f(-q, -λ^5 q^2) f(-λ^2 q, -λ^3 q^2)^5
              / (q f(-λ^10 q^5, -λ^15 q^10)^6)                              (1.2.3)
```

# Modelling the fifth root

The book's `q^(1/5)` is a *chosen* fifth root, not a principal branch: the
proof repeatedly replaces `q^(1/5)` by `ζ^n q^(1/5)`.  We therefore introduce
an explicit fifth-root parameter `r` with `q = r^5`.  Writing `q := r^5` in
every theta argument leaves `q` as a notational shorthand for `r^5`, so no
`Complex.cpow` branch appears in the mathematical statements.

The natural convergence hypothesis is `‖λ * r^3‖ < 1`.  Every theta series in
this entry has the product of its two arguments equal to either `λ * r^3` or a
positive fifth power of it (and such fifth powers are `‖·‖ < 1` automatically).
The `r ≠ 0` and `A ≠ 0` conditions are regular-locus (denominator) conditions,
not extra hypotheses on the denominator-cleared identities below.
-/

namespace RNotes.PartI.Chapter01.Entry_1_2_2

open RNotes

/-- The common `A(λ,q) := f(-λ^10 q^5, -λ^15 q^10)` appearing in both
denominators. -/
noncomputable def A (lambda q : ℂ) : ℂ :=
  ramanujanTheta (-(lambda ^ 10 * q ^ 5)) (-(lambda ^ 15 * q ^ 10))

/-- Numerator of `P`: `f(-λ^10 q^7, -λ^15 q^8) + λ q f(-λ^5 q^2, -λ^20 q^13)`. -/
noncomputable def NP (lambda q : ℂ) : ℂ :=
  ramanujanTheta (-(lambda ^ 10 * q ^ 7)) (-(lambda ^ 15 * q ^ 8)) +
    lambda * q * ramanujanTheta (-(lambda ^ 5 * q ^ 2)) (-(lambda ^ 20 * q ^ 13))

/-- Numerator of `Q`: `λ f(-λ^5 q^4, -λ^20 q^11) - λ^3 q f(-q, -λ^25 q^14)`. -/
noncomputable def NQ (lambda q : ℂ) : ℂ :=
  lambda * ramanujanTheta (-(lambda ^ 5 * q ^ 4)) (-(lambda ^ 20 * q ^ 11)) -
    lambda ^ 3 * q * ramanujanTheta (-q) (-(lambda ^ 25 * q ^ 14))

/-- The `T(λ,r) := f(-r, -λ r^2)` appearing as the right-hand numerator in the
cleared form of (1.2.1) (the `f(-q^(1/5), -λ q^(2/5))` term). -/
noncomputable def T (lambda r : ℂ) : ℂ :=
  ramanujanTheta (-r) (-(lambda * r ^ 2))



/-- `C(λ,q) := f(-q, -λ^5 q^2) f(-λ^2 q, -λ^3 q^2)^5` (the product in (1.2.3)). -/
noncomputable def C (lambda q : ℂ) : ℂ :=
  ramanujanTheta (-q) (-(lambda ^ 5 * q ^ 2)) *
    (ramanujanTheta (-(lambda ^ 2 * q)) (-(lambda ^ 3 * q ^ 2))) ^ 5

/-- Source domain: every theta series in the entry converges absolutely.  The
product of the two arguments of every theta factor equals `λ * r^3` or a
positive fifth power of it, so `‖λ * r^3‖ < 1` suffices. -/
def sourceDomain (lambda r : ℂ) : Prop :=
  ‖lambda * r ^ 3‖ < 1

/-- `P` on the regular locus, from (1.2.9).  The book's denominator
`q^(1/5) A(λ,q)` with `q = r^5` is `r * A`. -/
noncomputable def P (lambda r : ℂ) : ℂ :=
  NP lambda (r ^ 5) / (r * A lambda (r ^ 5))

/-- `Q` on the regular locus, from (1.2.10).  The book's denominator
`q^(-1/5) A(λ,q)` with `q = r^5` is `r^(-1) * A = A / r`. -/
noncomputable def Q (lambda r : ℂ) : ℂ :=
  NQ lambda (r ^ 5) / (A lambda (r ^ 5) / r)

/-- Regular locus: both displayed denominators are nonzero.  `r ≠ 0` is
required by the literal `q^(-1/5)`, and `A ≠ 0` by the common denominator. -/
def regularLocus (lambda r : ℂ) : Prop :=
  r ≠ 0 ∧ A lambda (r ^ 5) ≠ 0

/-! ## Denominator-cleared core statements -/
/-! The polynomial identities hold throughout the convergence disk, including
`r=0` and zeros of `A`. Only recovery of the printed quotients uses the
nonvanishing conditions in `regularLocus`. -/

/-- Cleared (1.2.1), the book's first identity.  After substituting `q = r^5`,
multiplying by `r * A`, and using `Q = r * NQ / A` (valid when `r ≠ 0`), the
printed `P - Q = 1 + f(-r,-λr²)/(r A)` becomes
`NP - r^2 NQ = r A + T`. -/
theorem firstCleared
    (lambda r : ℂ) (hdom : sourceDomain lambda r) :
    NP lambda (r ^ 5) - r ^ 2 * NQ lambda (r ^ 5) =
      r * A lambda (r ^ 5) + T lambda r := by
  have hprod : (-r : ℂ) * (-(lambda * r ^ 2)) = lambda * r ^ 3 := by
    ring
  have hdomθ : ‖(-r : ℂ) * (-(lambda * r ^ 2))‖ < 1 := by
    rw [hprod]
    exact hdom
  have hθ : ThetaSummable (-r) (-(lambda * r ^ 2)) :=
    thetaSummable_of_norm_mul_lt_one (-r) (-(lambda * r ^ 2)) hdomθ
  have hsum : Summable (Entry_1_2_2_Probe.Tterm lambda r) := by
    exact hθ
  have hT := Entry_1_2_2_Probe.Tterm_dissection lambda r hsum
  rw [T, A, NQ, NP]
  rw [hT]
  simp only [← pow_mul]
  norm_num
  ring

end RNotes.PartI.Chapter01.Entry_1_2_2

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The determinant-five lattice behind Entry 1.2.2

Source: Andrews--Berndt, *Ramanujan's Lost Notebook*, Part I, printed
pp. 16--18, full-volume PDF pp. 27--29, equations (1.2.11)--(1.2.17).
Our first coordinate is the book's `v` and our second is its `u`; hence the
book's `2u+v` is `u+2v` in the coordinate order used here.

The orthogonal integer map `(m,n) ↦ (m+2n,2m-n)` has determinant -5.
Its five cosets separate the product of the two low-level theta series into
five products of fifth-level theta series. All termwise identities use
natural powers, so zero parameters are included without continuity arguments.
-/

namespace RNotes.SecondIdentity
open scoped BigOperators

















/-! The five representatives are chosen to minimize their nonnegative
monomial prefactors; the last representative has residue -1 rather than 4. -/









end RNotes.SecondIdentity

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 1.2.2: the second identity by an index-five lattice dissection

Source: Andrews--Berndt, *Ramanujan's Lost Notebook*, Part I, printed
pp. 16--18, full-volume PDF pp. 27--29, equations (1.2.11)--(1.2.17).
Our first coordinate is the book's `v` and our second is its `u`; hence the
book's `2u+v` is `u+2v` in the coordinate order used here.

The finite coset partition from `SecondIdentityLattice` is lifted to absolutely
convergent bilateral sums. The only analytic hypothesis is the natural
original-q domain `‖λ^5 q^3‖ < 1`; all monomial matching includes zero parameters.
-/

namespace RNotes.SecondIdentity
open scoped BigOperators
open RNotes.PartI.Chapter01.Entry_1_2_2





end RNotes.SecondIdentity

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Basic objects for q-series formalization

Definitions used throughout *An Invitation to q-Series* (Hei-Chi Chan, 2011):
partitions, triangular and pentagonal numbers, the q-Pochhammer symbol,
finite sums, and Gaussian (q-binomial) coefficients.

These live in the root `RNotesQseries` namespace so individual
chapters (in `RNotesQseries.PartI.Ch02` etc.) can reuse them
without prefix juggling.
-/

namespace RNotesQseries

/-! ### Partitions (Ch 1) -/











/-! ### Triangular and pentagonal numbers (Ch 1, Ch 4) -/

/-- Triangular number `n (n + 1) / 2`. -/
def triangular (n : Nat) : Nat :=
  n * (n + 1) / 2

@[simp] theorem triangular_zero : triangular 0 = 0 := rfl

@[simp] theorem triangular_one : triangular 1 = 1 := by
  simp [triangular]





















/-! ### q-Pochhammer (Ch 1) -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Finite q-Pochhammer symbol `(q; q)_n = ∏_{j=1}^n (1 - q^j)`. -/
def qPochhammer (q : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qPochhammer q n * (1 - q ^ (Nat.succ n))

/-- General q-Pochhammer symbol `(a; q)_n = ∏_{k=0}^{n-1} (1 - a q^k)`. -/
def qPoch (a q : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qPoch a q n * (1 - a * q ^ n)

@[simp] theorem qPochhammer_zero (q : R) : qPochhammer q 0 = 1 := rfl

@[simp] theorem qPochhammer_succ (q : R) (n : Nat) :
    qPochhammer q (Nat.succ n) = qPochhammer q n * (1 - q ^ (Nat.succ n)) := rfl

@[simp] theorem qPoch_zero (a q : R) : qPoch a q 0 = 1 := rfl

@[simp] theorem qPoch_succ (a q : R) (n : Nat) :
    qPoch a q (Nat.succ n) = qPoch a q n * (1 - a * q ^ n) := rfl

@[simp] theorem qPoch_q_eq_qPochhammer (q : R) (n : Nat) : qPoch q q n = qPochhammer q n := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      rw [qPoch_succ, qPochhammer_succ, ih, pow_succ]
      ring

@[simp] theorem qPochhammer_one_succ (n : Nat) :
    qPochhammer (R := R) 1 (Nat.succ n) = 0 := by
  simp [qPochhammer]













end CommRing

/-! ### Finite sums (Ch 3) -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- A simple finite summation helper: `natSum f n = f 0 + … + f n`. -/
def natSum (f : Nat → R) : Nat → R
  | 0 => f 0
  | Nat.succ n => natSum f n + f (Nat.succ n)

@[simp] theorem natSum_zero (f : Nat → R) : natSum f 0 = f 0 := rfl

@[simp] theorem natSum_succ (f : Nat → R) (n : Nat) :
    natSum f (Nat.succ n) = natSum f n + f (Nat.succ n) := rfl











/-! ### Gaussian (q-binomial) coefficients (Ch 3) -/

/-- Gaussian (q-binomial) coefficients, defined recursively as in Chapter 3. -/
def gaussianBinom (q : R) : Nat → Nat → R
  | 0, 0 => 1
  | 0, Nat.succ _ => 0
  | Nat.succ _, 0 => 1
  | Nat.succ n, Nat.succ k =>
      gaussianBinom q n (Nat.succ k) + q ^ (n - k) * gaussianBinom q n k

@[simp] theorem gaussianBinom_zero_right (q : R) (n : Nat) : gaussianBinom q n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem gaussianBinom_zero_left_succ (q : R) (k : Nat) :
    gaussianBinom q 0 (Nat.succ k) = 0 := rfl

end CommSemiring

end RNotesQseries

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Thin facade over the pinned public q-series dependency

Only declarations whose statements and axiom closures have been audited should
be re-exported here. Adding an alias is therefore a review action, not a
convenience import.
-/

namespace RNotes.Upstream











end RNotes.Upstream

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The finite algebra in Part I, Entry 1.2.2

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 18
(one-based PDF page 29), equation (1.2.19), evaluates a product over five
rotations. We prove its homogeneous, denominator-free form over a commutative
ring. Pairing inverse roots leaves two conjugate quantities whose sum and
product are both `-1`; this reduces the five-factor product to a quadratic
norm computation. No theta identity or analytic assumption enters this file.
-/

namespace RNotes.PartI.Chapter01.ThirdIdentityAlgebra

open scoped BigOperators

/-- The quadratic norm behind the fifth-root product. The two conjugate
root-pair sums have sum and product `-1`; expanding their norm produces the
coefficients `5` in the source's equation (1.2.19). -/
theorem conjugate_pair_norm {R : Type*} [CommRing R]
    (x y a s t : R) (hadd : s + t = -1) (hmul : s * t = -1) :
    (x-y-a) * ((x*x+y*y+x*y+a*a)+(x*y-a*x+a*y)*s) *
      ((x*x+y*y+x*y+a*a)+(x*y-a*x+a*y)*t) =
      x^5-y^5-a^5-5*x*y*a^3-5*x^2*y^2*a := by
  linear_combination
    (x-y-a)*(x*x+y*y+x*y+a*a)*(x*y-a*x+a*y)*hadd +
      (x-y-a)*(x*y-a*x+a*y)^2*hmul

/-- The homogeneous five-factor identity only needs the fifth cyclotomic
relation. Pair the rotations `1,4` and `2,3`, then take their quadratic norm.
The proof is valid in arbitrary characteristic and does not divide by `5`. -/
theorem five_factor_identity {R : Type*} [CommRing R]
    (z x y a : R) (hz : 1 + z + z^2 + z^3 + z^4 = 0) :
    (x-y-a) * (z^4*x-z*y-a) * (z^3*x-z^2*y-a) *
      (z^2*x-z^3*y-a) * (z*x-z^4*y-a) =
      x^5-y^5-a^5-5*x*y*a^3-5*x^2*y^2*a := by
  have hsum : (z + z^4) + (z^2 + z^3) = -1 := by
    linear_combination hz
  have hprod : (z + z^4) * (z^2 + z^3) = -1 := by
    linear_combination (z^3-z+1)*hz
  have hpair14 : (z^4*x-z*y-a)*(z*x-z^4*y-a) =
      (x*x+y*y+x*y+a*a)+(x*y-a*x+a*y)*(z+z^4) := by
    linear_combination (x^2*z-x^2-x*y*z^4+x*y*z^3-x*y+y^2*z-y^2)*hz
  have hpair23 : (z^3*x-z^2*y-a)*(z^2*x-z^3*y-a) =
      (x*x+y*y+x*y+a*a)+(x*y-a*x+a*y)*(z^2+z^3) := by
    linear_combination (x^2*z-x^2-x*y*z^2+x*y*z-x*y+y^2*z-y^2)*hz
  calc
    _ = (x-y-a) * ((z^4*x-z*y-a)*(z*x-z^4*y-a)) *
        ((z^3*x-z^2*y-a)*(z^2*x-z^3*y-a)) := by ring
    _ = _ := by
      rw [hpair14, hpair23]
      exact conjugate_pair_norm x y a _ _ hsum hprod

/-- The finite-product version of the homogeneous source formula. The term
with index zero uses `z^5 = 1`, so `z^(5-j)` represents the inverse rotation
without introducing division or negative exponents. -/
theorem primitive_fifth_product {R : Type*} [CommRing R] [IsDomain R]
    (z x y a : R) (hz : IsPrimitiveRoot z 5) :
    (∏ j ∈ Finset.range 5, (z^(5-j)*x-z^j*y-a)) =
      x^5-y^5-a^5-5*x*y*a^3-5*x^2*y^2*a := by
  have hcycl : 1 + z + z^2 + z^3 + z^4 = 0 := by
    have h := hz.geom_sum_eq_zero (by norm_num : 1 < (5 : ℕ))
    simpa [Finset.sum_range_succ] using h
  simpa [Finset.prod_range_succ, hz.pow_eq_one] using
    five_factor_identity z x y a hcycl

/-- A complete orbit of linear factors collapses to one fifth-power factor.
This is the local polynomial mechanism in the root-of-unity product proof
of Lemma 1.2.4, specialized to order five. -/
theorem primitive_fifth_linear_product {R : Type*} [CommRing R] [IsDomain R]
    (z x : R) (hz : IsPrimitiveRoot z 5) :
    (∏ j ∈ Finset.range 5, (1-z^j*x)) = 1-x^5 := by
  have h := primitive_fifth_product z 0 x (-1) hz
  norm_num at h
  simpa only [sub_eq_add_neg, add_comm] using h



end RNotes.PartI.Chapter01.ThirdIdentityAlgebra

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 2 — Part I: First proof of Jacobi's triple product (functional equation)

(Hei-Chi Chan, *An Invitation to q-Series*, Ch 2, pp. 5–10.)

Chapter 2 proves Jacobi's triple product identity by exhibiting a function
that satisfies a functional equation `F(qz) = (1 + z) F(z)` and pinning it
down via growth/uniqueness arguments.

Truncated forms of the product and bilateral series are defined here as
recursive `def`s; the infinite forms `jacobiInfiniteProduct` and
`jacobiInfiniteSeries` use Mathlib's `tprod` and `tsum`. The final identity
`jacobiTripleProduct` is proved in `Chapter03.lean`, where the finite-JTP
machinery needed for the Gaussian-tail argument is available.
-/

namespace RNotesQseries
namespace PartI
namespace Ch02

section Field

variable {R : Type*} [Field R]



















end Field

section InfiniteForms

open Filter
open scoped Topology

/--
The infinite Jacobi triple product side
`∏_{n=1}^∞ (1 - q^{2n})(1 + z q^{2n-1})(1 + z⁻¹ q^{2n-1})`.
Returns 1 if the family is not multipliable, following Mathlib's `tprod`
convention.
-/
noncomputable def jacobiInfiniteProduct (q z : ℂ) : ℂ :=
  ∏' n : ℕ+, (1 - q ^ (2 * n.val)) *
    (1 + z * q ^ (2 * n.val - 1)) *
    (1 + z⁻¹ * q ^ (2 * n.val - 1))

/-- The even product factor, Nat-indexed from exponent `2`. -/
def jacobiProductEvenFactor (q : ℂ) (n : ℕ) : ℂ :=
  1 - q ^ (2 * (n + 1))

/-- One odd product factor family, Nat-indexed from exponent `1`. -/
def jacobiProductOddFactor (q c : ℂ) (n : ℕ) : ℂ :=
  1 + c * q ^ (2 * (n + 1) - 1)

/-- The full Nat-indexed product factor for Chapter 2's JTP product side. -/
noncomputable def jacobiProductNatFactor (q z : ℂ) (n : ℕ) : ℂ :=
  jacobiProductEvenFactor q n * jacobiProductOddFactor q z n *
    jacobiProductOddFactor q z⁻¹ n

/-- The zero-based finite product corresponding to the infinite JTP product side. -/
noncomputable def jacobiProductPartial (q z : ℂ) (N : ℕ) : ℂ :=
  ∏ n ∈ Finset.range N, jacobiProductNatFactor q z n

/-- N=0 sanity for `jacobiProductPartial`. -/
@[simp] theorem jacobiProductPartial_zero (q z : ℂ) :
    jacobiProductPartial q z 0 = 1 := by
  simp [jacobiProductPartial]



/-- The zero-based finite product is the expected product of three q-Pochhammer factors. -/
theorem jacobiProductPartial_eq_qPoch (q z : ℂ) (N : ℕ) :
    jacobiProductPartial q z N =
      qPoch (q ^ 2) (q ^ 2) N * qPoch (-(z * q)) (q ^ 2) N *
        qPoch (-(z⁻¹ * q)) (q ^ 2) N := by
  induction N with
  | zero =>
      simp [jacobiProductPartial]
  | succ N ih =>
      rw [jacobiProductPartial, Finset.prod_range_succ]
      change jacobiProductPartial q z N * jacobiProductNatFactor q z N =
        qPoch (q ^ 2) (q ^ 2) (N + 1) * qPoch (-(z * q)) (q ^ 2) (N + 1) *
          qPoch (-(z⁻¹ * q)) (q ^ 2) (N + 1)
      rw [ih]
      have heven : q ^ 2 * (q ^ 2) ^ N = q ^ (2 * (N + 1)) := by
        rw [show q ^ 2 * (q ^ 2) ^ N = (q ^ 2) ^ (N + 1) by
          rw [pow_succ]
          ring]
        rw [pow_mul]
      have hodd : z * q * (q ^ 2) ^ N = z * q ^ (2 * (N + 1) - 1) := by
        rw [show z * q * (q ^ 2) ^ N = z * (q * (q ^ 2) ^ N) by ring]
        rw [show q * (q ^ 2) ^ N = q ^ (2 * (N + 1) - 1) by
          rw [show 2 * (N + 1) - 1 = 1 + 2 * N by omega]
          rw [pow_add, pow_mul]
          simp]
      have hoddInv : z⁻¹ * q * (q ^ 2) ^ N = z⁻¹ * q ^ (2 * (N + 1) - 1) := by
        rw [show z⁻¹ * q * (q ^ 2) ^ N = z⁻¹ * (q * (q ^ 2) ^ N) by ring]
        rw [show q * (q ^ 2) ^ N = q ^ (2 * (N + 1) - 1) by
          rw [show 2 * (N + 1) - 1 = 1 + 2 * N by omega]
          rw [pow_add, pow_mul]
          simp]
      simp [jacobiProductNatFactor, jacobiProductEvenFactor, jacobiProductOddFactor,
        heven, hodd, hoddInv]
      ring

/-- The product-side definition can be read as a Nat-indexed product starting at `n = 0`. -/
theorem jacobiInfiniteProduct_eq_tprod_natFactor (q z : ℂ) :
    jacobiInfiniteProduct q z = ∏' n : ℕ, jacobiProductNatFactor q z n := by
  rw [jacobiInfiniteProduct]
  rw [tprod_pnat_eq_tprod_succ (f := fun m : ℕ => (1 - q ^ (2 * m)) *
    (1 + z * q ^ (2 * m - 1)) * (1 + z⁻¹ * q ^ (2 * m - 1)))]
  simp [jacobiProductNatFactor, jacobiProductEvenFactor, jacobiProductOddFactor]

/-- The bilateral series `∑_{n = -∞}^{∞} z^n q^{n^2}`. -/
noncomputable def jacobiInfiniteSeries (q z : ℂ) : ℂ :=
  ∑' n : ℤ, z ^ n * q ^ (n ^ 2)

/-- The symmetric finite partial sum of the bilateral JTP series. -/
noncomputable def jacobiSeriesSymmetricPartial (q z : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), z ^ n * q ^ (n ^ 2)

/-- The pair of symmetric nonzero terms added at height `n + 1`. -/
noncomputable def jacobiSeriesSymmetricPairTerm (q z : ℂ) (n : ℕ) : ℂ :=
  z ^ (-(((n + 1 : ℕ) : ℤ))) * q ^ ((-(((n + 1 : ℕ) : ℤ))) ^ 2) +
    z ^ (((n + 1 : ℕ) : ℤ)) * q ^ ((((n + 1 : ℕ) : ℤ)) ^ 2)

/-- The sum of the norms of the two summands in a symmetric nonzero pair. -/
noncomputable def jacobiSeriesSymmetricPairNormMajorant (q z : ℂ) (n : ℕ) : ℝ :=
  ‖z ^ (-(((n + 1 : ℕ) : ℤ))) * q ^ ((-(((n + 1 : ℕ) : ℤ))) ^ 2)‖ +
    ‖z ^ (((n + 1 : ℕ) : ℤ)) * q ^ ((((n + 1 : ℕ) : ℤ)) ^ 2)‖

/-- The sum of the first `N` symmetric nonzero term pairs. -/
noncomputable def jacobiSeriesSymmetricPairPartial (q z : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, jacobiSeriesSymmetricPairTerm q z n

@[simp] theorem jacobiSeriesSymmetricPairPartial_zero (q z : ℂ) :
    jacobiSeriesSymmetricPairPartial q z 0 = 0 := by
  simp [jacobiSeriesSymmetricPairPartial]





@[simp] theorem jacobiSeriesSymmetricPartial_zero (q z : ℂ) :
    jacobiSeriesSymmetricPartial q z 0 = 1 := by
  simp [jacobiSeriesSymmetricPartial]

/-- Symmetric partial sums grow by adding the next negative and positive exponent terms. -/
theorem jacobiSeriesSymmetricPartial_succ (q z : ℂ) (N : ℕ) :
    jacobiSeriesSymmetricPartial q z (N + 1) =
      jacobiSeriesSymmetricPartial q z N + jacobiSeriesSymmetricPairTerm q z N := by
  simp only [jacobiSeriesSymmetricPartial, jacobiSeriesSymmetricPairTerm]
  norm_num only [Int.natCast_add, Int.natCast_one]
  rw [Finset.Icc_succ_succ N N]
  have hdisj : Disjoint (Finset.Icc (-(N : ℤ)) (N : ℤ))
      ({-((N : ℤ) + 1), (N : ℤ) + 1} : Finset ℤ) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    simp [Finset.mem_Icc] at ha hb
    rcases hb with hb | hb <;> omega
  rw [Finset.sum_union hdisj]
  rw [Finset.sum_pair (by omega)]

/-- A symmetric partial sum is the zero term plus the first `N` nonzero symmetric pairs. -/
theorem jacobiSeriesSymmetricPartial_eq_one_add_pairPartial (q z : ℂ) (N : ℕ) :
    jacobiSeriesSymmetricPartial q z N =
      1 + jacobiSeriesSymmetricPairPartial q z N := by
  induction N with
  | zero =>
      simp [jacobiSeriesSymmetricPairPartial]
  | succ N ih =>
      rw [jacobiSeriesSymmetricPartial_succ, ih]
      simp [jacobiSeriesSymmetricPairPartial, Finset.sum_range_succ]
      ring



/--
The one-sided Jacobi series is summable for `‖q‖ < 1`.
The proof uses the quadratic exponent to dominate the terms by a geometric
series: eventually `‖z‖ * ‖q‖^n ≤ 1/2`.
-/
theorem summable_jacobiSeries_nat (q z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => z ^ n * q ^ (n * n) := by
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => ((1 / 2 : ℝ) ^ n))
    ?hgeom ?hbound
  · exact summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  · have hqpow : Tendsto (fun n : ℕ => ‖q‖ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
    have hscale : Tendsto (fun n : ℕ => ‖z‖ * ‖q‖ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hqpow :
        Tendsto (fun n : ℕ => ‖z‖ * ‖q‖ ^ n) atTop (𝓝 (‖z‖ * 0)))
    have hev_atTop : ∀ᶠ n : ℕ in atTop, ‖z‖ * ‖q‖ ^ n ≤ (1 / 2 : ℝ) :=
      hscale.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hev : ∀ᶠ n : ℕ in cofinite, ‖z‖ * ‖q‖ ^ n ≤ (1 / 2 : ℝ) := by
      rw [Filter.eventually_cofinite]
      rcases Filter.eventually_atTop.mp hev_atTop with ⟨N, hN⟩
      refine (Set.finite_lt_nat N).subset ?_
      intro n hn
      simp only [Set.mem_setOf_eq] at hn ⊢
      by_contra hlt
      exact hn (hN n (le_of_not_gt hlt))
    filter_upwards [hev] with n hn
    have hbase_nonneg : 0 ≤ ‖z‖ * ‖q‖ ^ n :=
      mul_nonneg (norm_nonneg z) (pow_nonneg (norm_nonneg q) n)
    have hnorm : ‖z ^ n * q ^ (n * n)‖ = (‖z‖ * ‖q‖ ^ n) ^ n := by
      rw [norm_mul, norm_pow, norm_pow, pow_mul, mul_pow]
    rw [hnorm]
    exact pow_le_pow_left₀ hbase_nonneg hn n

/-- The bilateral Jacobi series defining `jacobiInfiniteSeries` is summable for `‖q‖ < 1`. -/
theorem summable_jacobiInfiniteSeries_terms (q z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℤ => z ^ n * q ^ (n ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact (summable_jacobiSeries_nat q z hq).congr fun n => by
      have hsq : ((n : ℤ) ^ 2) = ((n * n : ℕ) : ℤ) := by
        norm_num [sq, Int.natCast_mul]
      rw [zpow_natCast, hsq, zpow_natCast]
  · exact (summable_jacobiSeries_nat q z⁻¹ hq).congr fun n => by
      have hsq : (-(n : ℤ)) ^ 2 = ((n * n : ℕ) : ℤ) := by
        norm_num [sq, Int.natCast_mul]
      rw [hsq, zpow_natCast]
      simp [zpow_neg, zpow_natCast, inv_pow]

/-- A constant multiple of a geometric sequence has summable norms. -/
theorem summable_norm_mul_geometric_complex (c r : ℂ) (hr : ‖r‖ < 1) :
    Summable fun n : ℕ => ‖c * r ^ n‖ := by
  exact summable_norm_iff.mpr ((summable_geometric_of_norm_lt_one hr).mul_left c)

private theorem summable_norm_jacobiProduct_first_tail (q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun k : ℕ => ‖-q ^ (2 * (k + 1))‖ := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := summable_norm_mul_geometric_complex (-(q ^ 2)) (q ^ 2) hq2
  refine h.congr fun k => ?_
  congr 1
  rw [show -q ^ 2 * (q ^ 2) ^ k = -((q ^ 2) ^ (k + 1)) by
    rw [pow_succ]
    ring]
  rw [pow_mul]

private theorem summable_norm_jacobiProduct_odd_tail (q c : ℂ) (hq : ‖q‖ < 1) :
    Summable fun k : ℕ => ‖c * q ^ (2 * (k + 1) - 1)‖ := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := summable_norm_mul_geometric_complex (c * q) (q ^ 2) hq2
  refine h.congr fun k => ?_
  congr 1
  have hexp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hexp]
  rw [show c * q * (q ^ 2) ^ k = c * q ^ (2 * k + 1) by
    have hqpow : q * (q ^ 2) ^ k = q ^ (2 * k + 1) := by
      rw [← pow_mul]
      rw [show 2 * k + 1 = 1 + 2 * k by omega, pow_add]
      simp
    rw [show c * q * (q ^ 2) ^ k = c * (q * (q ^ 2) ^ k) by ring, hqpow]]

/-- The even `ℕ`-indexed product component is multipliable for `‖q‖ < 1`. -/
theorem multipliable_jacobiProductEvenFactor (q : ℂ) (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => jacobiProductEvenFactor q n := by
  have h := multipliable_one_add_of_summable (summable_norm_jacobiProduct_first_tail q hq)
  simpa [jacobiProductEvenFactor, sub_eq_add_neg] using h

/-- No even product factor vanishes when `‖q‖ < 1`. -/
theorem jacobiProductEvenFactor_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    jacobiProductEvenFactor q n ≠ 0 := by
  intro hzero
  have hqpow_lt : ‖q ^ (2 * (n + 1))‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have h_eq : q ^ (2 * (n + 1)) = 1 := by
    have hzero' : 1 - q ^ (2 * (n + 1)) = 0 := by
      simpa [jacobiProductEvenFactor] using hzero
    linear_combination -hzero'
  rw [h_eq, norm_one] at hqpow_lt
  norm_num at hqpow_lt

/-- The finite even-factor product is the q-Pochhammer `(q²; q²)_N`. -/
theorem qPochhammer_qsq_eq_jacobiProductEvenPartial (q : ℂ) (N : ℕ) :
    qPochhammer (q ^ 2) N =
      ∏ n ∈ Finset.range N, jacobiProductEvenFactor q n := by
  induction N with
  | zero =>
      simp [jacobiProductEvenFactor]
  | succ N ih =>
      rw [qPochhammer_succ, Finset.prod_range_succ, ← ih]
      congr 1
      simp [jacobiProductEvenFactor]
      rw [pow_mul]



/-- The finite q-Pochhammer `(q²; q²)_N` tends to the even-factor product. -/
theorem tendsto_qPoch_qsq (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) N) atTop
      (𝓝 (∏' n : ℕ, jacobiProductEvenFactor q n)) := by
  have h := (multipliable_jacobiProductEvenFactor q hq).tendsto_prod_tprod_nat
  simpa [qPochhammer_qsq_eq_jacobiProductEvenPartial] using h

/-- The even-factor infinite product is nonzero for `‖q‖ < 1`. -/
theorem tprod_jacobiProductEvenFactor_ne_zero (q : ℂ) (hq : ‖q‖ < 1) :
    (∏' n : ℕ, jacobiProductEvenFactor q n) ≠ 0 := by
  refine tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -q ^ (2 * (n + 1))) ?_ ?_
  · intro n
    simpa [jacobiProductEvenFactor, sub_eq_add_neg] using
      jacobiProductEvenFactor_ne_zero q hq n
  · simpa using summable_norm_jacobiProduct_first_tail q hq

/-- Each odd `ℕ`-indexed product component is multipliable for `‖q‖ < 1`. -/
theorem multipliable_jacobiProductOddFactor (q c : ℂ) (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => jacobiProductOddFactor q c n := by
  have h := multipliable_one_add_of_summable (summable_norm_jacobiProduct_odd_tail q c hq)
  simpa [jacobiProductOddFactor] using h

/-- The full Nat-indexed product factor is multipliable for `‖q‖ < 1`. -/
theorem multipliable_jacobiProductNatFactor (q z : ℂ) (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => jacobiProductNatFactor q z n := by
  have h0 := multipliable_jacobiProductEvenFactor q hq
  have h1 := multipliable_jacobiProductOddFactor q z hq
  have h2 := multipliable_jacobiProductOddFactor q z⁻¹ hq
  exact ((h0.mul h1).mul h2).congr fun n => by
    simp [jacobiProductNatFactor, mul_assoc]





/-- The Nat-indexed product factors have product `jacobiInfiniteProduct`. -/
theorem hasProd_jacobiProductNatFactor (q z : ℂ) (hq : ‖q‖ < 1) :
    HasProd (fun n : ℕ => jacobiProductNatFactor q z n) (jacobiInfiniteProduct q z) := by
  have h := (multipliable_jacobiProductNatFactor q z hq).hasProd
  rw [jacobiInfiniteProduct_eq_tprod_natFactor q z]
  exact h

/-- The zero-based finite products converge to the infinite product side. -/
theorem tendsto_jacobiProductPartial (q z : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => jacobiProductPartial q z N) atTop
      (𝓝 (jacobiInfiniteProduct q z)) := by
  have h := (hasProd_jacobiProductNatFactor q z hq).tendsto_prod_nat
  simpa [jacobiProductPartial] using h

/-- The series-side definition is the sum of a genuinely summable family. -/
theorem hasSum_jacobiInfiniteSeries_terms (q z : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℤ => z ^ n * q ^ (n ^ 2)) (jacobiInfiniteSeries q z) :=
  (summable_jacobiInfiniteSeries_terms q z hq).hasSum

/-- The symmetric finite partial sums converge to the bilateral series side. -/
theorem tendsto_jacobiSeriesSymmetricPartial (q z : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => jacobiSeriesSymmetricPartial q z N) atTop
      (𝓝 (jacobiInfiniteSeries q z)) := by
  have hsum := hasSum_jacobiInfiniteSeries_terms q z hq
  have hsym : HasSum (fun n : ℤ => z ^ n * q ^ (n ^ 2)) (jacobiInfiniteSeries q z)
      (SummationFilter.symmetricIcc ℤ) := by
    exact hsum.mono_left (SummationFilter.symmetricIcc ℤ).le_atTop
  simpa [jacobiSeriesSymmetricPartial] using
    (SummationFilter.hasSum_symmetricIcc_iff.mp hsym)

/-- The nonzero symmetric term pairs converge to the bilateral series with the zero term removed. -/
theorem tendsto_jacobiSeriesSymmetricPairPartial (q z : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => jacobiSeriesSymmetricPairPartial q z N) atTop
      (𝓝 (jacobiInfiniteSeries q z - 1)) := by
  have h : Tendsto (fun N : ℕ => jacobiSeriesSymmetricPartial q z N - (1 : ℂ)) atTop
      (𝓝 (jacobiInfiniteSeries q z - 1)) :=
    (tendsto_jacobiSeriesSymmetricPartial q z hq).sub tendsto_const_nhds
  have hcongr : (fun N : ℕ => jacobiSeriesSymmetricPartial q z N - 1) =
      fun N : ℕ => jacobiSeriesSymmetricPairPartial q z N := by
    funext N
    rw [jacobiSeriesSymmetricPartial_eq_one_add_pairPartial]
    ring
  simpa [hcongr] using h

/-- The negative-index half of the symmetric nonzero pair terms is summable for `‖q‖ < 1`. -/
theorem summable_jacobiSeriesSymmetricPairTerm_neg (q z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ =>
      z ^ (-(((n + 1 : ℕ) : ℤ))) * q ^ ((-(((n + 1 : ℕ) : ℤ))) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (summable_jacobiSeries_nat q z⁻¹ hq)
  refine h.congr fun n => ?_
  rw [← zpow_natCast (z⁻¹) (n + 1), inv_zpow']
  rw [show ((n + 1) * (n + 1)) = (n + 1) ^ 2 by ring]
  rw [← zpow_natCast q ((n + 1) ^ 2)]
  rw [show ((-(((n + 1 : ℕ) : ℤ))) ^ 2) = (((n + 1) ^ 2 : ℕ) : ℤ) by
    norm_num [sq, Int.natCast_mul]
    ring]

/-- The positive-index half of the symmetric nonzero pair terms is summable for `‖q‖ < 1`. -/
theorem summable_jacobiSeriesSymmetricPairTerm_pos (q z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ =>
      z ^ (((n + 1 : ℕ) : ℤ)) * q ^ ((((n + 1 : ℕ) : ℤ)) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (summable_jacobiSeries_nat q z hq)
  refine h.congr fun n => ?_
  rw [← zpow_natCast z (n + 1)]
  rw [show ((n + 1) * (n + 1)) = (n + 1) ^ 2 by ring]
  rw [← zpow_natCast q ((n + 1) ^ 2)]
  rw [show ((((n + 1 : ℕ) : ℤ)) ^ 2) = (((n + 1) ^ 2 : ℕ) : ℤ) by
    norm_num [sq, Int.natCast_mul]]

/-- The sequence of symmetric nonzero Jacobi series pairs is summable for `‖q‖ < 1`. -/
theorem summable_jacobiSeriesSymmetricPairTerm (q z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => jacobiSeriesSymmetricPairTerm q z n := by
  have hneg := summable_jacobiSeriesSymmetricPairTerm_neg q z hq
  have hpos := summable_jacobiSeriesSymmetricPairTerm_pos q z hq
  simpa [jacobiSeriesSymmetricPairTerm] using hneg.add hpos

/-- The norm majorant of the symmetric pair terms is summable for `‖q‖ < 1`. -/
theorem summable_jacobiSeriesSymmetricPairNormMajorant (q z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => jacobiSeriesSymmetricPairNormMajorant q z n := by
  have hneg := (summable_jacobiSeriesSymmetricPairTerm_neg q z hq).norm
  have hpos := (summable_jacobiSeriesSymmetricPairTerm_pos q z hq).norm
  simpa [jacobiSeriesSymmetricPairNormMajorant] using hneg.add hpos



/-- The infinite sum of symmetric nonzero pairs is the bilateral series with the zero term removed. -/
theorem hasSum_jacobiSeriesSymmetricPairTerm (q z : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => jacobiSeriesSymmetricPairTerm q z n)
      (jacobiInfiniteSeries q z - 1) := by
  have hsumm := summable_jacobiSeriesSymmetricPairTerm q z hq
  exact (hsumm.hasSum_iff_tendsto_nat).mpr (by
    simpa [jacobiSeriesSymmetricPairPartial] using
      tendsto_jacobiSeriesSymmetricPairPartial q z hq)

/--
The symmetric pair tail beginning at pair index `M` is exactly the bilateral
series tail outside the symmetric partial `[-M, M]`.
-/
theorem hasSum_jacobiSeriesSymmetricPairTerm_tail (q z : ℂ) (hq : ‖q‖ < 1) (M : ℕ) :
    HasSum (fun n : ℕ => jacobiSeriesSymmetricPairTerm q z (n + M))
      (jacobiInfiniteSeries q z - jacobiSeriesSymmetricPartial q z M) := by
  have hfull := hasSum_jacobiSeriesSymmetricPairTerm q z hq
  have htail :
      HasSum (fun n : ℕ => jacobiSeriesSymmetricPairTerm q z (n + M))
        ((jacobiInfiniteSeries q z - 1) -
          ∑ n ∈ Finset.range M, jacobiSeriesSymmetricPairTerm q z n) :=
    (hasSum_nat_add_iff' M).mpr hfull
  convert htail using 1
  rw [jacobiSeriesSymmetricPartial_eq_one_add_pairPartial]
  simp [jacobiSeriesSymmetricPairPartial]
  ring

/-- Tsum form of the symmetric pair tail outside `[-M, M]`. -/
theorem tsum_jacobiSeriesSymmetricPairTerm_tail (q z : ℂ) (hq : ‖q‖ < 1) (M : ℕ) :
    (∑' n : ℕ, jacobiSeriesSymmetricPairTerm q z (n + M)) =
      jacobiInfiniteSeries q z - jacobiSeriesSymmetricPartial q z M :=
  (hasSum_jacobiSeriesSymmetricPairTerm_tail q z hq M).tsum_eq



























private theorem jacobiInfiniteProduct_zero_factor (z : ℂ) (n : ℕ+) :
    (1 - (0 : ℂ) ^ (2 * n.val)) *
      (1 + z * (0 : ℂ) ^ (2 * n.val - 1)) *
      (1 + z⁻¹ * (0 : ℂ) ^ (2 * n.val - 1)) = 1 := by
  have hnpos : 0 < n.val := n.property
  have heven : 2 * n.val ≠ 0 := by omega
  have hodd : 2 * n.val - 1 ≠ 0 := by omega
  simp [heven, hodd]

/-- At `q = 0`, the product side of Jacobi's triple product is identically `1`. -/
theorem jacobiInfiniteProduct_zero (z : ℂ) : jacobiInfiniteProduct 0 z = 1 := by
  rw [jacobiInfiniteProduct]
  rw [show (fun n : ℕ+ => (1 - (0 : ℂ) ^ (2 * n.val)) *
      (1 + z * (0 : ℂ) ^ (2 * n.val - 1)) *
      (1 + z⁻¹ * (0 : ℂ) ^ (2 * n.val - 1))) = (fun _ : ℕ+ => (1 : ℂ)) by
    funext n
    exact jacobiInfiniteProduct_zero_factor z n]
  exact tprod_one

/-- At `q = 0`, the bilateral series side of Jacobi's triple product is `1`. -/
theorem jacobiInfiniteSeries_zero (z : ℂ) : jacobiInfiniteSeries 0 z = 1 := by
  rw [jacobiInfiniteSeries]
  rw [tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn
    have hs : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
    rw [zero_zpow (n ^ 2) hs]
    simp

/-- The Jacobi triple product identity is closed in the degenerate case `q = 0`. -/
theorem jacobiTripleProduct_q_zero (z : ℂ) :
    jacobiInfiniteProduct 0 z = jacobiInfiniteSeries 0 z := by
  rw [jacobiInfiniteProduct_zero, jacobiInfiniteSeries_zero]

end InfiniteForms

end Ch02
end PartI
end RNotesQseries

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 3 — Part I: Second proof (Gaussian polynomials and the q-binomial theorem)

(Hei-Chi Chan, *An Invitation to q-Series*, Ch 3, pp. 11–20.)

Gaussian (q-binomial) coefficients are defined in `Basic.lean`. This file
states and proves the finite q-binomial theorem
`∏_{k=0}^{n-1} (1 + x q^k) = ∑_{k=0}^n [n choose k]_q q^{k(k-1)/2} x^k`.

The main theorem is proved by induction from the defining q-Pascal recursion
for Gaussian binomial coefficients.
-/

namespace RNotesQseries
namespace PartI
namespace Ch03

section CommRing

variable {R : Type*} [CommRing R]





end CommRing

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Left side of the finite q-binomial theorem. -/
def qBinomialLHS (q x : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qBinomialLHS q x n * (1 + x * q ^ n)

/-- A single term on the right side of the finite q-binomial theorem. -/
def qBinomialTerm (q x : R) (n k : Nat) : R :=
  gaussianBinom q n k * q ^ (k * (k - 1) / 2) * x ^ k

/-- Right side of the finite q-binomial theorem (closed-form finite sum). -/
def qBinomialRHS (q x : R) (n : Nat) : R :=
  natSum (fun k => qBinomialTerm q x n k) n

@[simp] theorem qBinomialLHS_zero (q x : R) : qBinomialLHS q x 0 = 1 := rfl

@[simp] theorem qBinomialRHS_zero (q x : R) : qBinomialRHS q x 0 = 1 := by
  simp [qBinomialRHS, qBinomialTerm]

@[simp] theorem qBinomialLHS_one (q x : R) : qBinomialLHS q x 1 = 1 + x := by
  simp [qBinomialLHS]

@[simp] theorem qBinomialRHS_one (q x : R) : qBinomialRHS q x 1 = 1 + x := by
  simp [qBinomialRHS, qBinomialTerm, gaussianBinom, natSum]



lemma natSum_congr_le {f g : Nat → R} :
    ∀ n, (∀ k, k ≤ n → f k = g k) → natSum f n = natSum g n
  | 0, h => by simp [h 0 (by omega)]
  | Nat.succ n, h => by
      rw [natSum_succ, natSum_succ]
      rw [natSum_congr_le n (fun k hk => h k (by omega))]
      rw [h (Nat.succ n) (by omega)]

lemma natSum_add (f g : Nat → R) :
    ∀ n, natSum (fun k => f k + g k) n = natSum f n + natSum g n
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ, natSum_succ, natSum_add f g n]
      ring

lemma natSum_mul_right (f : Nat → R) (a : R) :
    ∀ n, natSum (fun k => f k * a) n = natSum f n * a
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ, natSum_mul_right f a n]
      ring

lemma natSum_mul_left (a : R) (f : Nat → R) :
    ∀ n, natSum (fun k => a * f k) n = a * natSum f n
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ, natSum_mul_left a f n]
      ring

/-- The repository's inclusive `natSum` agrees with the usual Finset range sum. -/
theorem natSum_eq_sum_range (f : ℕ → R) (N : ℕ) :
    natSum f N = ∑ n ∈ Finset.range (N + 1), f n := by
  induction N with
  | zero =>
      simp [natSum]
  | succ N ih =>
      rw [natSum_succ, ih]
      simp [Finset.sum_range_succ, Nat.add_assoc]

lemma natSum_succ_shift (f : Nat → R) :
    ∀ n, natSum f (Nat.succ n) = f 0 + natSum (fun k => f (Nat.succ k)) n
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ_shift f n, natSum_succ]
      ring

@[simp] lemma gaussianBinom_eq_zero_of_lt (q : R) :
    ∀ {n k : Nat}, n < k → gaussianBinom q n k = 0
  | 0, 0, h => by omega
  | 0, Nat.succ k, _ => by rfl
  | Nat.succ n, 0, h => by omega
  | Nat.succ n, Nat.succ k, h => by
      simp [gaussianBinom, gaussianBinom_eq_zero_of_lt q (n := n) (k := Nat.succ k) (by omega),
        gaussianBinom_eq_zero_of_lt q (n := n) (k := k) (by omega)]

@[simp] lemma gaussianBinom_self (q : R) :
    ∀ n : Nat, gaussianBinom q n n = 1
  | 0 => by simp
  | Nat.succ n => by
      simp [gaussianBinom, gaussianBinom_self q n]





lemma qBinomialTerm_zero (q x : R) (n : Nat) :
    qBinomialTerm q x n 0 = 1 := by
  simp [qBinomialTerm]







lemma qBinomialTerm_succ_row_succ (q x : R) (n k : Nat) :
    qBinomialTerm q x (Nat.succ n) (Nat.succ k) =
      gaussianBinom q n (Nat.succ k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k +
        (q ^ (n - k) * gaussianBinom q n k) * q ^ ((Nat.succ k) * k / 2) *
          x ^ Nat.succ k := by
  simp [qBinomialTerm, gaussianBinom, Nat.succ_eq_add_one]
  ring

lemma qBinomialTerm_succ_eq_shift_part (q x : R) (n k : Nat) :
    gaussianBinom q n (Nat.succ k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k =
      qBinomialTerm q x n (Nat.succ k) := by
  simp [qBinomialTerm]

lemma qBinomialTerm_mul_part (q x : R) (n k : Nat) (hk : k ≤ n) :
    (q ^ (n - k) * gaussianBinom q n k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k =
      qBinomialTerm q x n k * (x * q ^ n) := by
  have htri : (Nat.succ k) * k / 2 = k * (k - 1) / 2 + k := by
    simpa [Nat.succ_eq_add_one] using Nat.triangle_succ k
  simp [qBinomialTerm, pow_succ, htri]
  rw [pow_add]
  have hn : n - k + k = n := Nat.sub_add_cancel hk
  calc
    q ^ (n - k) * gaussianBinom q n k * (q ^ (k * (k - 1) / 2) * q ^ k) *
          (x ^ k * x) =
        gaussianBinom q n k * q ^ (k * (k - 1) / 2) * x ^ k *
          (x * (q ^ (n - k) * q ^ k)) := by
      ring
    _ = gaussianBinom q n k * q ^ (k * (k - 1) / 2) * x ^ k * (x * q ^ n) := by
      rw [← pow_add, hn]

lemma qBinomialRHS_eq_one_add_shift (q x : R) :
    ∀ n : Nat,
      qBinomialRHS q x n =
        1 + natSum (fun k => qBinomialTerm q x n (Nat.succ k)) n
  | 0 => by
      simp [qBinomialRHS, qBinomialTerm]
  | Nat.succ n => by
      rw [qBinomialRHS, natSum_succ_shift]
      simp [qBinomialTerm]

lemma qBinomialRHS_succ_eq_one_add_shift (q x : R) (n : Nat) :
    qBinomialRHS q x (Nat.succ n) =
      1 + natSum (fun k => qBinomialTerm q x (Nat.succ n) (Nat.succ k)) n := by
  rw [qBinomialRHS, natSum_succ_shift]
  simp [qBinomialTerm_zero]

lemma natSum_shift_qBinomialTerm_eq_tail (q x : R) (n : Nat) :
    natSum (fun k => qBinomialTerm q x n (Nat.succ k)) n =
      natSum (fun k =>
        gaussianBinom q n (Nat.succ k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k) n := by
  exact natSum_congr_le n (fun k _ => by rw [qBinomialTerm_succ_eq_shift_part])

lemma qBinomialRHS_succ (q x : R) (n : Nat) :
    qBinomialRHS q x (Nat.succ n) = qBinomialRHS q x n * (1 + x * q ^ n) := by
  rw [qBinomialRHS_succ_eq_one_add_shift q x n]
  rw [natSum_congr_le n (fun k _ => qBinomialTerm_succ_row_succ q x n k)]
  rw [natSum_add]
  rw [← natSum_shift_qBinomialTerm_eq_tail q x n]
  rw [natSum_congr_le n (fun k hk => qBinomialTerm_mul_part q x n k hk)]
  rw [natSum_mul_right]
  change
    1 + (natSum (fun k => qBinomialTerm q x n (Nat.succ k)) n +
      qBinomialRHS q x n * (x * q ^ n)) =
        qBinomialRHS q x n * (1 + x * q ^ n)
  rw [qBinomialRHS_eq_one_add_shift q x n]
  ring

/--
The finite q-binomial theorem:
`∏_{k=0}^{n-1} (1 + x q^k) = ∑_{k=0}^n [n choose k]_q q^{k(k-1)/2} x^k`.

-/
theorem finiteQBinomialTheorem (q x : R) (n : Nat) :
    qBinomialLHS q x n = qBinomialRHS q x n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [qBinomialLHS, qBinomialRHS_succ, ih]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

lemma qPochhammer_eq_pred_mul (q : R) {n : Nat} (hn : 0 < n) :
    qPochhammer q n = qPochhammer q (n - 1) * (1 - q ^ n) := by
  cases n with
  | zero => omega
  | succ n =>
      simp

/-- Gaussian binomial closed form in product form:
`[n,m]_q (q;q)_m (q;q)_{n-m} = (q;q)_n`. -/
theorem gaussianBinom_mul_qPochhammer_eq (q : R) :
    ∀ n m, m ≤ n →
      gaussianBinom q n m * qPochhammer q m * qPochhammer q (n - m) =
        qPochhammer q n
  | 0, m, hm => by
      have : m = 0 := by omega
      subst m
      simp
  | Nat.succ n, 0, _ => by
      simp
  | Nat.succ n, Nat.succ k, hkm => by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hkm) with hk_eq | hk_lt
      · subst k
        simp [gaussianBinom_self]
      · have hskn : Nat.succ k ≤ n := by omega
        have hkn : k ≤ n := by omega
        have hleft := gaussianBinom_mul_qPochhammer_eq q n (Nat.succ k) hskn
        have hright := gaussianBinom_mul_qPochhammer_eq q n k hkn
        have hsub_succ : Nat.succ n - Nat.succ k = n - k := by omega
        have hsub_pred : n - Nat.succ k = n - k - 1 := by omega
        have hpoch_tail :
            qPochhammer q (n - k) =
              qPochhammer q (n - Nat.succ k) * (1 - q ^ (n - k)) := by
          rw [qPochhammer_eq_pred_mul q (n := n - k) (by omega)]
          rw [hsub_pred]
        have hpow :
            q ^ (n - k) * q ^ Nat.succ k = q ^ Nat.succ n := by
          rw [← pow_add]
          congr 1
          omega
        simp only [gaussianBinom, hsub_succ, qPochhammer_succ]
        rw [hpoch_tail]
        calc
          (gaussianBinom q n (Nat.succ k) + q ^ (n - k) * gaussianBinom q n k) *
                (qPochhammer q k * (1 - q ^ Nat.succ k)) *
                (qPochhammer q (n - Nat.succ k) * (1 - q ^ (n - k))) =
              (gaussianBinom q n (Nat.succ k) * qPochhammer q (Nat.succ k) *
                    qPochhammer q (n - Nat.succ k)) * (1 - q ^ (n - k)) +
                q ^ (n - k) *
                  (gaussianBinom q n k * qPochhammer q k * qPochhammer q (n - k)) *
                  (1 - q ^ Nat.succ k) := by
            rw [qPochhammer_succ, hpoch_tail]
            ring
          _ = qPochhammer q n * (1 - q ^ (n - k)) +
                q ^ (n - k) * qPochhammer q n * (1 - q ^ Nat.succ k) := by
            rw [hleft, hright]
          _ = qPochhammer q n * (1 - q ^ Nat.succ n) := by
            calc
              qPochhammer q n * (1 - q ^ (n - k)) +
                    q ^ (n - k) * qPochhammer q n * (1 - q ^ Nat.succ k) =
                  qPochhammer q n * (1 - q ^ (n - k) * q ^ Nat.succ k) := by
                ring
              _ = qPochhammer q n * (1 - q ^ Nat.succ n) := by
                rw [hpow]
          _ = qPochhammer q (Nat.succ n) := by
            rw [qPochhammer_succ]

/-- Centered product form for the Gaussian coefficient `[2n, n+r]_q`. -/
theorem gaussianBinom_center_add_mul_qPochhammer_eq (q : R) (n r : Nat) (hr : r ≤ n) :
    gaussianBinom q (2 * n) (n + r) * qPochhammer q (n + r) *
        qPochhammer q (n - r) =
      qPochhammer q (2 * n) := by
  have h := gaussianBinom_mul_qPochhammer_eq q (2 * n) (n + r) (by omega)
  simpa [show 2 * n - (n + r) = n - r by omega] using h

/-- Centered product form for the Gaussian coefficient `[2n, n-r]_q`. -/
theorem gaussianBinom_center_sub_mul_qPochhammer_eq (q : R) (n r : Nat) (hr : r ≤ n) :
    gaussianBinom q (2 * n) (n - r) * qPochhammer q (n - r) *
        qPochhammer q (n + r) =
      qPochhammer q (2 * n) := by
  have h := gaussianBinom_mul_qPochhammer_eq q (2 * n) (n - r) (by omega)
  simpa [show 2 * n - (n - r) = n + r by omega] using h



/-- Multiplicative splitting of the finite q-Pochhammer symbol:
`(a; q)_{m+n} = (a; q)_m (a q^m; q)_n`. -/
theorem qPoch_add (q a : R) (m n : Nat) :
    qPoch a q (m + n) = qPoch a q m * qPoch (a * q ^ m) q n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Nat.add_succ, qPoch_succ, ih, qPoch_succ]
      rw [pow_add]
      ring

/-- Split `(a; q)_n` at an intermediate index `k ≤ n`. -/
theorem qPoch_split (q a : R) (n k : Nat) (hk : k ≤ n) :
    qPoch a q n = qPoch a q k * qPoch (a * q ^ k) q (n - k) := by
  have hsum : k + (n - k) = n := by omega
  simpa [hsum] using qPoch_add q a k (n - k)



lemma qBinomialLHS_neg_eq_qPoch (q z : R) :
    ∀ n : Nat, qBinomialLHS q (-z) n = qPoch z q n
  | 0 => by
      simp [qBinomialLHS]
  | Nat.succ n => by
      rw [qBinomialLHS, qPoch_succ, qBinomialLHS_neg_eq_qPoch q z n]
      ring

/-- Chan's q-binomial theorem (Theorem 3.2):
`(z; q)_n = ∑ [n,k]_q (-1)^k q^{k(k-1)/2} z^k`. -/
theorem qBinomialTheorem_chanForm (q z : R) (n : Nat) :
    qPoch z q n =
      natSum (fun k => gaussianBinom q n k * q ^ (k * (k - 1) / 2) * (-1 : R) ^ k * z ^ k) n := by
  have h := finiteQBinomialTheorem q (-z) n
  rw [qBinomialLHS_neg_eq_qPoch q z n] at h
  calc
    qPoch z q n = qBinomialRHS q (-z) n := h
    _ = natSum
        (fun k => gaussianBinom q n k * q ^ (k * (k - 1) / 2) * (-1 : R) ^ k * z ^ k) n := by
      unfold qBinomialRHS qBinomialTerm
      exact natSum_congr_le n (fun k _ => by
        rw [show (-z) ^ k = (-1 : R) ^ k * z ^ k by
          rw [show -z = (-1 : R) * z by ring]
          rw [mul_pow]]
        ring)

end CommRing

section ComplexLimits

open Filter
open scoped Topology

/-- Finite `(q²;q²)_N` factors are nonzero for `‖q‖ < 1`. -/
theorem qPochhammer_qsq_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    qPochhammer (q ^ 2) N ≠ 0 := by
  rw [Ch02.qPochhammer_qsq_eq_jacobiProductEvenPartial]
  exact Finset.prod_ne_zero_iff.mpr fun n _ => Ch02.jacobiProductEvenFactor_ne_zero q hq n

/--
Ratio form for the centered coefficient `[2N, N+r]_{q²}`, after multiplying by
the finite even q-Pochhammer factor.
-/
theorem qPoch_mul_gaussian_center_add_eq_ratio (q : ℂ) (hq : ‖q‖ < 1)
    (N r : ℕ) (hr : r ≤ N) :
    qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N + r) =
      (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
        (qPoch (q ^ 2) (q ^ 2) (N + r) * qPoch (q ^ 2) (q ^ 2) (N - r)) := by
  have hcenter := gaussianBinom_center_add_mul_qPochhammer_eq (q ^ 2) N r hr
  have hden :
      qPochhammer (q ^ 2) (N + r) * qPochhammer (q ^ 2) (N - r) ≠ 0 := by
    exact mul_ne_zero (qPochhammer_qsq_ne_zero q hq (N + r))
      (qPochhammer_qsq_ne_zero q hq (N - r))
  simp only [qPoch_q_eq_qPochhammer]
  rw [eq_div_iff hden]
  rw [show qPochhammer (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N + r) *
      (qPochhammer (q ^ 2) (N + r) * qPochhammer (q ^ 2) (N - r)) =
      qPochhammer (q ^ 2) N *
        (gaussianBinom (q ^ 2) (2 * N) (N + r) * qPochhammer (q ^ 2) (N + r) *
          qPochhammer (q ^ 2) (N - r)) by ring]
  rw [hcenter]

/--
Ratio form for the centered coefficient `[2N, N-r]_{q²}`, after multiplying by
the finite even q-Pochhammer factor.
-/
theorem qPoch_mul_gaussian_center_sub_eq_ratio (q : ℂ) (hq : ‖q‖ < 1)
    (N r : ℕ) (hr : r ≤ N) :
    qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N - r) =
      (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
        (qPoch (q ^ 2) (q ^ 2) (N - r) * qPoch (q ^ 2) (q ^ 2) (N + r)) := by
  have hcenter := gaussianBinom_center_sub_mul_qPochhammer_eq (q ^ 2) N r hr
  have hden :
      qPochhammer (q ^ 2) (N - r) * qPochhammer (q ^ 2) (N + r) ≠ 0 := by
    exact mul_ne_zero (qPochhammer_qsq_ne_zero q hq (N - r))
      (qPochhammer_qsq_ne_zero q hq (N + r))
  simp only [qPoch_q_eq_qPochhammer]
  rw [eq_div_iff hden]
  rw [show qPochhammer (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N - r) *
      (qPochhammer (q ^ 2) (N - r) * qPochhammer (q ^ 2) (N + r)) =
      qPochhammer (q ^ 2) N *
        (gaussianBinom (q ^ 2) (2 * N) (N - r) * qPochhammer (q ^ 2) (N - r) *
          qPochhammer (q ^ 2) (N + r)) by ring]
  rw [hcenter]

/-- The finite even q-Pochhammer factors have uniformly bounded norms. -/
private theorem exists_qPoch_qsq_norm_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖qPoch (q ^ 2) (q ^ 2) n‖ ≤ B := by
  have hlim := (Ch02.tendsto_qPoch_qsq q hq).norm
  have hbdd : BddAbove (Set.range fun n : ℕ => ‖qPoch (q ^ 2) (q ^ 2) n‖) :=
    hlim.bddAbove_range
  rcases hbdd with ⟨B, hB⟩
  refine ⟨max B 0, le_max_right _ _, fun n => ?_⟩
  exact (hB (Set.mem_range_self n)).trans (le_max_left _ _)

/-- The inverses of the finite even q-Pochhammer factors have uniformly bounded norms. -/
private theorem exists_qPoch_qsq_inv_norm_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ‖(qPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤ D := by
  let A : ℂ := ∏' n : ℕ, Ch02.jacobiProductEvenFactor q n
  have hA_ne : A ≠ 0 := Ch02.tprod_jacobiProductEvenFactor_ne_zero q hq
  have hlim : Tendsto (fun n : ℕ => qPoch (q ^ 2) (q ^ 2) n) atTop (𝓝 A) := by
    simpa [A] using Ch02.tendsto_qPoch_qsq q hq
  have hinv := (hlim.inv₀ hA_ne).norm
  have hbdd : BddAbove (Set.range fun n : ℕ => ‖(qPoch (q ^ 2) (q ^ 2) n)⁻¹‖) :=
    hinv.bddAbove_range
  rcases hbdd with ⟨D, hD⟩
  refine ⟨max D 0, le_max_right _ _, fun n => ?_⟩
  exact (hD (Set.mem_range_self n)).trans (le_max_left _ _)

/--
The centered Gaussian coefficients, after multiplication by `(q²;q²)_N`, are
uniformly bounded in both `N` and the centered offset `r`.
-/
theorem exists_qPoch_mul_gaussian_center_norm_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N r : ℕ, r ≤ N →
      ‖qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N + r)‖ ≤ C ∧
      ‖qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N - r)‖ ≤ C := by
  rcases exists_qPoch_qsq_norm_bound q hq with ⟨B, hB_nonneg, hB⟩
  rcases exists_qPoch_qsq_inv_norm_bound q hq with ⟨D, hD_nonneg, hD⟩
  refine ⟨B * B * D * D, by positivity, fun N r hr => ?_⟩
  have hnum : ‖qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)‖ ≤ B * B := by
    rw [norm_mul]
    exact mul_le_mul (hB N) (hB (2 * N)) (norm_nonneg _) hB_nonneg
  have hnum_nonneg : 0 ≤ B * B := mul_nonneg hB_nonneg hB_nonneg
  have hden_add :
      ‖(qPoch (q ^ 2) (q ^ 2) (N + r) * qPoch (q ^ 2) (q ^ 2) (N - r))⁻¹‖ ≤
        D * D := by
    rw [mul_inv_rev, norm_mul]
    exact mul_le_mul (hD (N - r)) (hD (N + r)) (norm_nonneg _) hD_nonneg
  have hden_sub :
      ‖(qPoch (q ^ 2) (q ^ 2) (N - r) * qPoch (q ^ 2) (q ^ 2) (N + r))⁻¹‖ ≤
        D * D := by
    rw [mul_inv_rev, norm_mul]
    exact mul_le_mul (hD (N + r)) (hD (N - r)) (norm_nonneg _) hD_nonneg
  constructor
  · rw [qPoch_mul_gaussian_center_add_eq_ratio q hq N r hr]
    rw [div_eq_mul_inv, norm_mul]
    calc
      ‖qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)‖ *
          ‖(qPoch (q ^ 2) (q ^ 2) (N + r) * qPoch (q ^ 2) (q ^ 2) (N - r))⁻¹‖
          ≤ (B * B) * (D * D) :=
        mul_le_mul hnum hden_add (norm_nonneg _) hnum_nonneg
      _ = B * B * D * D := by ring
  · rw [qPoch_mul_gaussian_center_sub_eq_ratio q hq N r hr]
    rw [div_eq_mul_inv, norm_mul]
    calc
      ‖qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)‖ *
          ‖(qPoch (q ^ 2) (q ^ 2) (N - r) * qPoch (q ^ 2) (q ^ 2) (N + r))⁻¹‖
          ≤ (B * B) * (D * D) :=
        mul_le_mul hnum hden_sub (norm_nonneg _) hnum_nonneg
      _ = B * B * D * D := by ring

/-- The subsequence `(q²;q²)_{2N}` tends to the even infinite product. -/
theorem tendsto_qPoch_qsq_two_mul (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (2 * N)) atTop
      (𝓝 (∏' n : ℕ, Ch02.jacobiProductEvenFactor q n)) := by
  have h2idx : Tendsto (fun N : ℕ => 2 * N) atTop atTop := by
    exact tendsto_atTop_mono (f := fun N : ℕ => N) (g := fun N => 2 * N)
      (fun N => Nat.le_mul_of_pos_left N (by norm_num : 0 < 2)) tendsto_id
  exact (Ch02.tendsto_qPoch_qsq q hq).comp h2idx

/--
For fixed `r`, the centered positive coefficient in the finite JTP limit has
coefficient limit `1`.
-/
theorem tendsto_qPoch_mul_gaussian_center_add (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) :
    Tendsto (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N + r)) atTop
      (𝓝 1) := by
  let A : ℂ := ∏' n : ℕ, Ch02.jacobiProductEvenFactor q n
  have hA_ne : A ≠ 0 := Ch02.tprod_jacobiProductEvenFactor_ne_zero q hq
  have hN : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) N) atTop (𝓝 A) := by
    simpa [A] using Ch02.tendsto_qPoch_qsq q hq
  have h2N : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (2 * N)) atTop
      (𝓝 A) := by
    simpa [A] using tendsto_qPoch_qsq_two_mul q hq
  have hadd : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (N + r)) atTop
      (𝓝 A) := by
    exact hN.comp (tendsto_add_atTop_nat r)
  have hsub : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (N - r)) atTop
      (𝓝 A) := by
    exact hN.comp (tendsto_sub_atTop_nat r)
  have hratio : Tendsto (fun N : ℕ =>
      (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
        (qPoch (q ^ 2) (q ^ 2) (N + r) * qPoch (q ^ 2) (q ^ 2) (N - r))) atTop
      (𝓝 ((A * A) / (A * A))) := by
    exact (hN.mul h2N).div (hadd.mul hsub) (mul_ne_zero hA_ne hA_ne)
  have heq : (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N + r)) =ᶠ[atTop]
      (fun N : ℕ =>
        (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
          (qPoch (q ^ 2) (q ^ 2) (N + r) * qPoch (q ^ 2) (q ^ 2) (N - r))) := by
    filter_upwards [eventually_ge_atTop r] with N hNge
    exact qPoch_mul_gaussian_center_add_eq_ratio q hq N r hNge
  have hlim : Tendsto (fun N : ℕ =>
      (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
        (qPoch (q ^ 2) (q ^ 2) (N + r) * qPoch (q ^ 2) (q ^ 2) (N - r))) atTop
      (𝓝 1) := by
    simpa [hA_ne] using hratio
  exact hlim.congr' heq.symm

/--
For fixed `r`, the centered negative coefficient in the finite JTP limit has
coefficient limit `1`.
-/
theorem tendsto_qPoch_mul_gaussian_center_sub (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) :
    Tendsto (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N - r)) atTop
      (𝓝 1) := by
  let A : ℂ := ∏' n : ℕ, Ch02.jacobiProductEvenFactor q n
  have hA_ne : A ≠ 0 := Ch02.tprod_jacobiProductEvenFactor_ne_zero q hq
  have hN : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) N) atTop (𝓝 A) := by
    simpa [A] using Ch02.tendsto_qPoch_qsq q hq
  have h2N : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (2 * N)) atTop
      (𝓝 A) := by
    simpa [A] using tendsto_qPoch_qsq_two_mul q hq
  have hadd : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (N + r)) atTop
      (𝓝 A) := by
    exact hN.comp (tendsto_add_atTop_nat r)
  have hsub : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (N - r)) atTop
      (𝓝 A) := by
    exact hN.comp (tendsto_sub_atTop_nat r)
  have hratio : Tendsto (fun N : ℕ =>
      (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
        (qPoch (q ^ 2) (q ^ 2) (N - r) * qPoch (q ^ 2) (q ^ 2) (N + r))) atTop
      (𝓝 ((A * A) / (A * A))) := by
    exact (hN.mul h2N).div (hsub.mul hadd) (mul_ne_zero hA_ne hA_ne)
  have heq : (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N - r)) =ᶠ[atTop]
      (fun N : ℕ =>
        (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
          (qPoch (q ^ 2) (q ^ 2) (N - r) * qPoch (q ^ 2) (q ^ 2) (N + r))) := by
    filter_upwards [eventually_ge_atTop r] with N hNge
    exact qPoch_mul_gaussian_center_sub_eq_ratio q hq N r hNge
  have hlim : Tendsto (fun N : ℕ =>
      (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
        (qPoch (q ^ 2) (q ^ 2) (N - r) * qPoch (q ^ 2) (q ^ 2) (N + r))) atTop
      (𝓝 1) := by
    simpa [hA_ne] using hratio
  exact hlim.congr' heq.symm

/--
For a fixed nonzero symmetric pair height `r + 1`, the Gaussian-weighted finite
JTP pair converges to Chapter 2's symmetric series pair term.
-/
theorem tendsto_qPoch_mul_gaussian_center_pair (q z : ℂ) (hq : ‖q‖ < 1) (r : ℕ) :
    Tendsto (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N *
        (gaussianBinom (q ^ 2) (2 * N) (N - (r + 1)) *
            z ^ (-(((r + 1 : ℕ) : ℤ))) * q ^ ((-(((r + 1 : ℕ) : ℤ))) ^ 2) +
          gaussianBinom (q ^ 2) (2 * N) (N + (r + 1)) *
            z ^ (((r + 1 : ℕ) : ℤ)) * q ^ ((((r + 1 : ℕ) : ℤ)) ^ 2))) atTop
      (𝓝 (Ch02.jacobiSeriesSymmetricPairTerm q z r)) := by
  have hneg := (tendsto_qPoch_mul_gaussian_center_sub q hq (r + 1)).mul_const
    (z ^ (-(((r + 1 : ℕ) : ℤ))) * q ^ ((-(((r + 1 : ℕ) : ℤ))) ^ 2))
  have hpos := (tendsto_qPoch_mul_gaussian_center_add q hq (r + 1)).mul_const
    (z ^ (((r + 1 : ℕ) : ℤ)) * q ^ ((((r + 1 : ℕ) : ℤ)) ^ 2))
  convert hneg.add hpos using 1
  · ext N
    ring
  · simp [Ch02.jacobiSeriesSymmetricPairTerm]

/-- The first `M` Gaussian-weighted symmetric nonzero pairs from the finite JTP RHS. -/
noncomputable def gaussianWeightedPairTerm (q z : ℂ) (N r : ℕ) : ℂ :=
  gaussianBinom (q ^ 2) (2 * N) (N - (r + 1)) *
      z ^ (-(((r + 1 : ℕ) : ℤ))) * q ^ ((-(((r + 1 : ℕ) : ℤ))) ^ 2) +
    gaussianBinom (q ^ 2) (2 * N) (N + (r + 1)) *
      z ^ (((r + 1 : ℕ) : ℤ)) * q ^ ((((r + 1 : ℕ) : ℤ)) ^ 2)

/-- Wrapped form of the fixed Gaussian-weighted pair limit. -/
theorem tendsto_qPoch_mul_gaussianWeightedPairTerm (q z : ℂ) (hq : ‖q‖ < 1)
    (r : ℕ) :
    Tendsto (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTerm q z N r) atTop
      (𝓝 (Ch02.jacobiSeriesSymmetricPairTerm q z r)) := by
  simpa [gaussianWeightedPairTerm] using tendsto_qPoch_mul_gaussian_center_pair q z hq r

/-- The first `M` Gaussian-weighted symmetric nonzero pairs from the finite JTP RHS. -/
noncomputable def gaussianWeightedPairPartial (q z : ℂ) (N M : ℕ) : ℂ :=
  ∑ r ∈ Finset.range M, gaussianWeightedPairTerm q z N r

@[simp] theorem gaussianWeightedPairPartial_zero (q z : ℂ) (N : ℕ) :
    gaussianWeightedPairPartial q z N 0 = 0 := by
  simp [gaussianWeightedPairPartial]



/-- The tail of Gaussian-weighted symmetric nonzero pairs from indices `M, ..., K - 1`. -/
noncomputable def gaussianWeightedPairTail (q z : ℂ) (N M K : ℕ) : ℂ :=
  ∑ r ∈ Finset.Ico M K, gaussianWeightedPairTerm q z N r

/--
The zero-extended shifted Gaussian tail summand. For fixed lower index `M`,
the moving finite tail `M ≤ r < N` is represented by the `k`-indexed summand
with `r = M + k`, extended by zero once `M + k ≥ N`.
-/
noncomputable def gaussianWeightedTailSummand (q z : ℂ) (N M k : ℕ) : ℂ :=
  if M + k < N then
    qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTerm q z N (M + k)
  else
    0

/--
Uniform domination of the zero-extended Gaussian tail summands by Chapter 2's
two-term symmetric-pair norm majorant.
-/
theorem exists_gaussianWeightedTailSummand_pairMajorant_bound (q z : ℂ)
    (hq : ‖q‖ < 1) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ N in atTop, ∀ k,
        ‖gaussianWeightedTailSummand q z N M k‖ ≤
          C * Ch02.jacobiSeriesSymmetricPairNormMajorant q z (k + M) := by
  rcases exists_qPoch_mul_gaussian_center_norm_bound q hq with ⟨C, hC_nonneg, hC⟩
  refine ⟨C, hC_nonneg, Eventually.of_forall fun N k => ?_⟩
  by_cases hlt : M + k < N
  · have hMk : M + k = k + M := by omega
    have hoff : k + M + 1 ≤ N := by omega
    have hcoeff := hC N (k + M + 1) hoff
    let negTerm : ℂ :=
      z ^ (-(((k + M + 1 : ℕ) : ℤ))) * q ^ ((-(((k + M + 1 : ℕ) : ℤ))) ^ 2)
    let posTerm : ℂ :=
      z ^ (((k + M + 1 : ℕ) : ℤ)) * q ^ ((((k + M + 1 : ℕ) : ℤ)) ^ 2)
    let coeffNeg : ℂ :=
      qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N - (k + M + 1))
    let coeffPos : ℂ :=
      qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N + (k + M + 1))
    have hterm :
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTerm q z N (k + M) =
          coeffNeg * negTerm + coeffPos * posTerm := by
      dsimp [coeffNeg, coeffPos, negTerm, posTerm]
      simp [gaussianWeightedPairTerm]
      ring
    rw [gaussianWeightedTailSummand, if_pos hlt, hMk, hterm]
    calc
      ‖coeffNeg * negTerm + coeffPos * posTerm‖
          ≤ ‖coeffNeg * negTerm‖ + ‖coeffPos * posTerm‖ :=
        norm_add_le _ _
      _ ≤ C * ‖negTerm‖ + C * ‖posTerm‖ := by
        have hneg : ‖coeffNeg * negTerm‖ ≤ C * ‖negTerm‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hcoeff.2 (norm_nonneg _)
        have hpos : ‖coeffPos * posTerm‖ ≤ C * ‖posTerm‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hcoeff.1 (norm_nonneg _)
        exact add_le_add
          hneg hpos
      _ = C * Ch02.jacobiSeriesSymmetricPairNormMajorant q z (k + M) := by
        dsimp [negTerm, posTerm]
        rw [Ch02.jacobiSeriesSymmetricPairNormMajorant]
        rw [mul_add]
        norm_num [Int.natCast_add]
  · rw [gaussianWeightedTailSummand, if_neg hlt, norm_zero]
    exact mul_nonneg hC_nonneg (by
      rw [Ch02.jacobiSeriesSymmetricPairNormMajorant]
      positivity)

/-- Pointwise limit of each zero-extended shifted Gaussian tail summand. -/
theorem tendsto_gaussianWeightedTailSummand (q z : ℂ) (hq : ‖q‖ < 1)
    (M k : ℕ) :
    Tendsto (fun N : ℕ => gaussianWeightedTailSummand q z N M k) atTop
      (𝓝 (Ch02.jacobiSeriesSymmetricPairTerm q z (M + k))) := by
  have hbase := tendsto_qPoch_mul_gaussianWeightedPairTerm q z hq (M + k)
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (M + k)] with N hN
  simp [gaussianWeightedTailSummand, hN]

/-- The moving Gaussian tail as a shifted range sum. -/
theorem qPoch_mul_gaussianWeightedPairTail_eq_shiftedRange_sum (q z : ℂ)
    (N M : ℕ) :
    qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N =
      ∑ k ∈ Finset.range (N - M),
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTerm q z N (M + k) := by
  simp only [gaussianWeightedPairTail, Finset.mul_sum]
  rw [Finset.sum_Ico_eq_sum_range]

/-- The moving Gaussian tail as a shifted range sum of zero-extended summands. -/
theorem qPoch_mul_gaussianWeightedPairTail_eq_shiftedTailSummand_sum (q z : ℂ)
    (N M : ℕ) :
    qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N =
      ∑ k ∈ Finset.range (N - M), gaussianWeightedTailSummand q z N M k := by
  rw [qPoch_mul_gaussianWeightedPairTail_eq_shiftedRange_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hklt : k < N - M := by simpa using hk
  have hMN : M + k < N := by omega
  simp [gaussianWeightedTailSummand, hMN]

/-- Tsum form of the zero-extended shifted Gaussian tail summands. -/
theorem tsum_gaussianWeightedTailSummand (q z : ℂ) (N M : ℕ) :
    (∑' k : ℕ, gaussianWeightedTailSummand q z N M k) =
      qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N := by
  rw [tsum_eq_sum (s := Finset.range (N - M))]
  · rw [qPoch_mul_gaussianWeightedPairTail_eq_shiftedTailSummand_sum]
  · intro k hk
    have hkge : N - M ≤ k := by simpa using hk
    have hnot : ¬ M + k < N := by omega
    simp [gaussianWeightedTailSummand, hnot]

/--
Splitting the full `N`-pair Gaussian block into its first `M` pairs and the
remaining finite tail.
-/
theorem gaussianWeightedPairPartial_eq_add_tail (q z : ℂ) {N M : ℕ} (hMN : M ≤ N) :
    gaussianWeightedPairPartial q z N N =
      gaussianWeightedPairPartial q z N M + gaussianWeightedPairTail q z N M N := by
  simp only [gaussianWeightedPairPartial, gaussianWeightedPairTail]
  exact (Finset.sum_range_add_sum_Ico _ hMN).symm



/--
For fixed `M`, the first `M` Gaussian-weighted finite-JTP pairs converge to
Chapter 2's symmetric pair partial after multiplication by `(q²;q²)_N`.
-/
theorem tendsto_qPoch_mul_gaussianWeightedPairPartial (q z : ℂ) (hq : ‖q‖ < 1)
    (M : ℕ) :
    Tendsto (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairPartial q z N M) atTop
      (𝓝 (Ch02.jacobiSeriesSymmetricPairPartial q z M)) := by
  simpa [gaussianWeightedPairPartial, gaussianWeightedPairTerm,
    Ch02.jacobiSeriesSymmetricPairPartial, Finset.mul_sum]
    using tendsto_finset_sum (Finset.range M)
      (fun r _ => tendsto_qPoch_mul_gaussian_center_pair q z hq r)

/-- The centered term plus the first `M` Gaussian-weighted symmetric nonzero pairs. -/
noncomputable def gaussianWeightedSymmetricPartial (q z : ℂ) (N M : ℕ) : ℂ :=
  gaussianBinom (q ^ 2) (2 * N) N + gaussianWeightedPairPartial q z N M

/--
Splitting the full centered Gaussian block into a fixed symmetric core and its
remaining finite nonzero-pair tail.
-/
theorem gaussianWeightedSymmetricPartial_eq_add_tail (q z : ℂ) {N M : ℕ} (hMN : M ≤ N) :
    gaussianWeightedSymmetricPartial q z N N =
      gaussianWeightedSymmetricPartial q z N M + gaussianWeightedPairTail q z N M N := by
  simp only [gaussianWeightedSymmetricPartial]
  rw [gaussianWeightedPairPartial_eq_add_tail q z hMN]
  ring

/--
For fixed `M`, the centered Gaussian-weighted finite-JTP block converges to
Chapter 2's symmetric series partial after multiplication by `(q²;q²)_N`.
-/
theorem tendsto_qPoch_mul_gaussianWeightedSymmetricPartial (q z : ℂ)
    (hq : ‖q‖ < 1) (M : ℕ) :
    Tendsto (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedSymmetricPartial q z N M) atTop
      (𝓝 (Ch02.jacobiSeriesSymmetricPartial q z M)) := by
  have hzero := tendsto_qPoch_mul_gaussian_center_add q hq 0
  have hpairs := tendsto_qPoch_mul_gaussianWeightedPairPartial q z hq M
  convert hzero.add hpairs using 1
  · ext N
    simp [gaussianWeightedSymmetricPartial]
    ring
  · rw [Ch02.jacobiSeriesSymmetricPartial_eq_one_add_pairPartial]

/-- A single Gaussian-weighted Laurent summand after the finite-JTP substitution. -/
noncomputable def gaussianWeightedLaurentSummand (q z : ℂ) (N k : ℕ) : ℂ :=
  gaussianBinom (q ^ 2) (2 * N) k * z ^ ((k : Int) - (N : Int)) *
    q ^ (((k : Int) - (N : Int)) ^ 2)

/--
The full centered symmetric Gaussian block is exactly the weighted Laurent
`natSum` over `k = 0, ..., 2N`, just reordered into symmetric pairs.
-/
theorem gaussianWeightedSymmetricPartial_eq_weightedLaurentNatSum (q z : ℂ) (N : ℕ) :
    gaussianWeightedSymmetricPartial q z N N =
      natSum (gaussianWeightedLaurentSummand q z N) (2 * N) := by
  rw [natSum_eq_sum_range]
  rw [show 2 * N + 1 = N + (N + 1) by omega]
  rw [Finset.sum_range_add]
  rw [Finset.sum_range_succ']
  rw [← Finset.sum_range_reflect (gaussianWeightedLaurentSummand q z N) N]
  simp only [gaussianWeightedSymmetricPartial, gaussianWeightedPairPartial,
    gaussianWeightedPairTerm, gaussianWeightedLaurentSummand]
  rw [Finset.sum_add_distrib]
  have hleft :
      (∑ j ∈ Finset.range N,
        gaussianBinom (q ^ 2) (2 * N) (N - 1 - j) *
          z ^ ((↑(N - 1 - j) : Int) - ↑N) * q ^ (((↑(N - 1 - j) : Int) - ↑N) ^ 2)) =
      ∑ r ∈ Finset.range N,
        gaussianBinom (q ^ 2) (2 * N) (N - (r + 1)) *
          z ^ (-(((r + 1 : ℕ) : ℤ))) * q ^ ((-(((r + 1 : ℕ) : ℤ))) ^ 2) := by
    refine Finset.sum_congr rfl ?_
    intro r hr
    have hrlt : r < N := by simpa using hr
    have hidx : N - 1 - r = N - (r + 1) := by omega
    have hcast : ((N - (r + 1) : ℕ) : ℤ) - (N : ℤ) =
        -(((r + 1 : ℕ) : ℤ)) := by
      omega
    rw [hidx, hcast]
  have hright :
      (∑ k ∈ Finset.range N,
        gaussianBinom (q ^ 2) (2 * N) (N + (k + 1)) *
          z ^ ((↑(N + (k + 1)) : Int) - ↑N) * q ^ (((↑(N + (k + 1)) : Int) - ↑N) ^ 2)) =
      ∑ r ∈ Finset.range N,
        gaussianBinom (q ^ 2) (2 * N) (N + (r + 1)) *
          z ^ (((r + 1 : ℕ) : ℤ)) * q ^ ((((r + 1 : ℕ) : ℤ)) ^ 2) := by
    refine Finset.sum_congr rfl ?_
    intro r _
    have hcast : ((N + (r + 1) : ℕ) : ℤ) - (N : ℤ) = (((r + 1 : ℕ) : ℤ)) := by
      omega
    rw [hcast]
  rw [hleft, hright]
  simp
  ring

end ComplexLimits

section FiniteJTP

open Filter
open scoped Topology

variable {R : Type*} [Field R]

/--
The `k`-indexed summand for Chan's finite Jacobi triple product.

This encodes the bilateral index `l = k - n`, with `k = 0, ..., 2n`.
Using the integer power `(-z) ^ l` keeps the negative Laurent monomials
instead of truncating negative indices through `Int.toNat`.
-/
def finiteJTPSummand (q z : R) (n k : Nat) : R :=
  let l : Int := (k : Int) - (n : Int)
  gaussianBinom q (2 * n) k *
    q ^ ((l * (l - 1) / 2).toNat) *
    (-z) ^ l

/--
The finite bilateral sum in Chan Eq (3.15), encoded as the ordinary finite
sum over `k = 0, ..., 2n` after the change of variables `l = k - n`.
-/
def finiteJTPRHS (q z : R) (n : Nat) : R :=
  natSum (fun k => finiteJTPSummand q z n k) (2 * n)









lemma triangular_succ_add (n : Nat) :
    triangular (Nat.succ n) = triangular n + Nat.succ n := by
  simpa [triangular, Nat.succ_eq_add_one, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] using Nat.triangle_succ (Nat.succ n)

lemma qPoch_succ_front (a q : R) (n : Nat) :
    qPoch a q (Nat.succ n) = (1 - a) * qPoch (a * q) q n := by
  have h := qPoch_add q a 1 n
  simpa [qPoch, Nat.one_add, pow_one, mul_comm, mul_left_comm, mul_assoc] using h

lemma one_sub_div_qpow_succ (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n : Nat) :
    1 - z / q ^ Nat.succ n =
      (-z) * (q ^ Nat.succ n)⁻¹ * (1 - z⁻¹ * q ^ Nat.succ n) := by
  have hqpow : q ^ Nat.succ n ≠ 0 := pow_ne_zero _ hq
  field_simp [hz, hqpow]
  ring

lemma qPoch_substitute_div_qpow (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) :
    ∀ n : Nat,
      qPoch (z / q ^ n) q n =
        (-z) ^ n * (q ^ triangular n)⁻¹ * qPoch (z⁻¹ * q) q n
  | 0 => by
      simp [triangular]
  | Nat.succ n => by
      have hqpow : q ^ n ≠ 0 := pow_ne_zero _ hq
      have hqpow_succ : q ^ Nat.succ n ≠ 0 := pow_ne_zero _ hq
      calc
        qPoch (z / q ^ Nat.succ n) q (Nat.succ n)
            = (1 - z / q ^ Nat.succ n) *
                qPoch ((z / q ^ Nat.succ n) * q) q n := by
              rw [qPoch_succ_front]
        _ = (1 - z / q ^ Nat.succ n) * qPoch (z / q ^ n) q n := by
              have harg : (z / q ^ Nat.succ n) * q = z / q ^ n := by
                rw [pow_succ]
                field_simp [hq, hqpow]
              rw [harg]
        _ = ((-z) * (q ^ Nat.succ n)⁻¹ * (1 - z⁻¹ * q ^ Nat.succ n)) *
              qPoch (z / q ^ n) q n := by
              rw [one_sub_div_qpow_succ q z hz hq n]
        _ = ((-z) * (q ^ Nat.succ n)⁻¹ * (1 - z⁻¹ * q ^ Nat.succ n)) *
              ((-z) ^ n * (q ^ triangular n)⁻¹ * qPoch (z⁻¹ * q) q n) := by
              rw [qPoch_substitute_div_qpow q z hz hq n]
        _ = (-z) ^ Nat.succ n * (q ^ triangular (Nat.succ n))⁻¹ *
              qPoch (z⁻¹ * q) q (Nat.succ n) := by
              rw [qPoch_succ, triangular_succ_add]
              rw [pow_add]
              field_simp [hz, hq, hqpow, hqpow_succ]
              rw [pow_succ (-z) n, pow_succ q n]
              ring_nf

lemma qPoch_substitute_div_qpow_two_mul (q z : R) (hz : z ≠ 0) (hq : q ≠ 0)
    (n : Nat) :
    qPoch (z / q ^ n) q (2 * n) =
      (-z) ^ n * (q ^ triangular n)⁻¹ *
        (qPoch (z⁻¹ * q) q n * qPoch z q n) := by
  have hsplit := qPoch_split q (z / q ^ n) (2 * n) n (by omega)
  have hqpow : q ^ n ≠ 0 := pow_ne_zero _ hq
  have harg : (z / q ^ n) * q ^ n = z := by
    field_simp [hqpow]
  calc
    qPoch (z / q ^ n) q (2 * n)
        = qPoch (z / q ^ n) q n * qPoch ((z / q ^ n) * q ^ n) q (2 * n - n) := hsplit
    _ = qPoch (z / q ^ n) q n * qPoch z q n := by
          rw [harg]
          congr 1
          congr 1
          omega
    _ = (-z) ^ n * (q ^ triangular n)⁻¹ *
          (qPoch (z⁻¹ * q) q n * qPoch z q n) := by
          rw [qPoch_substitute_div_qpow q z hz hq n]
          ring

/--
Rearranged finite reflection identity for the centered product
`(z / q^n; q)_{2n}`.  This is the division-free form of
`qPoch_substitute_div_qpow_two_mul`.
-/
theorem qPoch_reflection_two_mul_shifted (q z : R) (hq : q ≠ 0) (hz : z ≠ 0)
    (n : Nat) :
    qPoch (z / q ^ n) q (2 * n) * q ^ triangular n =
      (-z) ^ n * qPoch (z⁻¹ * q) q n * qPoch z q n := by
  have hqtri : q ^ triangular n ≠ 0 := pow_ne_zero _ hq
  rw [qPoch_substitute_div_qpow_two_mul q z hz hq n]
  field_simp [hqtri]

/-! ### Summand and sum identities for the finite Jacobi triple product -/

/-- `(-z)^(n:Nat) * (-z)^((k:Int) - (n:Int)) = (-z)^(k:Nat)` when `z ≠ 0`. -/
private lemma neg_z_zpow_shift (z : R) (hz : z ≠ 0) (n k : Nat) :
    (-z) ^ (n : Nat) * (-z) ^ ((k : Int) - (n : Int)) = (-z) ^ (k : Nat) := by
  have hnz : (-z : R) ≠ 0 := neg_ne_zero.mpr hz
  rw [← zpow_natCast (-z) n, ← zpow_natCast (-z) k, ← zpow_add₀ hnz]
  congr 1
  ring

/-- The integer `l * (l - 1) / 2` is non-negative. -/
private lemma int_l_mul_l_sub_one_div_two_nonneg (l : Int) : 0 ≤ l * (l - 1) / 2 := by
  apply Int.ediv_nonneg _ (by omega)
  nlinarith [sq_nonneg (2 * l - 1)]

/-- Two divides any product of consecutive integers. -/
private lemma int_two_dvd_mul_pred (l : Int) : (2 : Int) ∣ l * (l - 1) := by
  rcases Int.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (l - 1), by rw [hm]; ring⟩
  · exact ⟨l * m, by rw [hm]; ring⟩

/-- Key Nat-level exponent identity for the finite JTP:
`(l*(l-1)/2).toNat + n*k = k*(k-1)/2 + triangular n` where `l = k - n`. -/
private lemma finiteJTP_exponent_shift (n k : Nat) :
    ((((k : Int) - (n : Int)) * (((k : Int) - (n : Int)) - 1) / 2).toNat) + n * k =
      k * (k - 1) / 2 + triangular n := by
  set l : Int := (k : Int) - (n : Int)
  have hl_nn : 0 ≤ l * (l - 1) / 2 := int_l_mul_l_sub_one_div_two_nonneg l
  apply Nat.cast_injective (R := Rat)
  have hE_cast :
      (((((l * (l - 1) / 2 : Int).toNat) : Nat) : Rat) =
        (l : Rat) * ((l : Rat) - 1) / 2) := by
    have hto_int : (((l * (l - 1) / 2 : Int).toNat : Int) = l * (l - 1) / 2) :=
      Int.toNat_of_nonneg hl_nn
    have hto_rat :
        (((((l * (l - 1) / 2 : Int).toNat) : Nat) : Rat) =
          ((l * (l - 1) / 2 : Int) : Rat)) := by
      exact_mod_cast hto_int
    rw [hto_rat]
    rw [Int.cast_div (int_two_dvd_mul_pred l)
      (by norm_num : ((2 : Int) : Rat) ≠ 0)]
    push_cast
    ring
  have hk_cast :
      (((k * (k - 1) / 2 : Nat) : Rat) =
        (k : Rat) * ((k : Rat) - 1) / 2) := by
    rw [← Nat.choose_two_right k]
    rw [Nat.cast_choose_two Rat k]
  have htri_cast :
      ((triangular n : Nat) : Rat) = (n : Rat) * ((n : Rat) + 1) / 2 := by
    rw [show triangular n = Nat.choose (n + 1) 2 by
      rw [Nat.choose_two_right]
      simp [triangular, Nat.mul_comm]]
    rw [Nat.cast_choose_two Rat (n + 1)]
    push_cast
    ring
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [hE_cast, hk_cast, htri_cast]
  subst l
  push_cast
  ring

/-- Each summand of `finiteJTPRHS`, multiplied by `(-z)^n`, equals the
corresponding q-binomial theorem term (at `z/q^n`) times `q^{tri n}`. -/
private lemma summand_shift (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n k : Nat) :
    (-z) ^ n * finiteJTPSummand q z n k =
      gaussianBinom q (2 * n) k * q ^ (k * (k - 1) / 2) * (-1) ^ k *
        (z / q ^ n) ^ k * q ^ (triangular n) := by
  simp only [finiteJTPSummand]
  set l : Int := (k : Int) - (n : Int)
  have hqn : q ^ n ≠ 0 := pow_ne_zero _ hq
  have hqnk : q ^ (n * k) ≠ 0 := pow_ne_zero _ hq
  have hqtri : q ^ (triangular n) ≠ 0 := pow_ne_zero _ hq
  -- Step 1: (-z)^n * (-z)^l = (-z)^k
  have hzpow : (-z) ^ n * (-z) ^ l = (-z) ^ k := neg_z_zpow_shift z hz n k
  -- Step 2: (-z)^k = (-1)^k * z^k
  have hneg_z_k : (-z : R) ^ k = (-1 : R) ^ k * z ^ k := by
    rw [show (-z : R) = (-1 : R) * z from by ring, mul_pow]
  -- Step 3: (z/q^n)^k = z^k / q^{nk}
  have hdiv_k : (z / q ^ n) ^ k = z ^ k / q ^ (n * k) := by
    rw [div_pow, ← pow_mul]
  -- Step 4: Exponent identity
  have hexp := finiteJTP_exponent_shift n k
  -- Combine: LHS = gauss * q^{toNat} * (-z)^n * (-z)^l = gauss * q^{toNat} * (-1)^k * z^k
  -- RHS = gauss * q^{k(k-1)/2} * (-1)^k * z^k / q^{nk} * q^{tri n}
  -- So need: q^{toNat} = q^{k(k-1)/2 + tri n - nk}
  -- which is: q^{toNat + nk} = q^{k(k-1)/2 + tri n}
  -- which is hexp
  rw [hdiv_k]
  field_simp [hqn, hqnk, hqtri]
  calc
    (-z) ^ n * gaussianBinom q (2 * n) k * q ^ (l * (l - 1) / 2).toNat *
          (-z) ^ l * q ^ (n * k)
        = gaussianBinom q (2 * n) k * ((-1 : R) ^ k * z ^ k) *
            (q ^ (l * (l - 1) / 2).toNat * q ^ (n * k)) := by
          rw [show (-z) ^ n * gaussianBinom q (2 * n) k *
              q ^ (l * (l - 1) / 2).toNat * (-z) ^ l * q ^ (n * k) =
              gaussianBinom q (2 * n) k * q ^ (l * (l - 1) / 2).toNat *
                ((-z) ^ n * (-z) ^ l) * q ^ (n * k) by ring]
          rw [hzpow, hneg_z_k]
          ring
    _ = gaussianBinom q (2 * n) k * ((-1 : R) ^ k * z ^ k) *
            q ^ ((l * (l - 1) / 2).toNat + n * k) := by
          rw [pow_add]
    _ = gaussianBinom q (2 * n) k * ((-1 : R) ^ k * z ^ k) *
            q ^ (k * (k - 1) / 2 + triangular n) := by
          rw [show (l * (l - 1) / 2).toNat + n * k =
            k * (k - 1) / 2 + triangular n from by simpa [l] using hexp]
    _ = gaussianBinom q (2 * n) k * q ^ (k * (k - 1) / 2) *
          (-1 : R) ^ k * z ^ k * q ^ triangular n := by
          rw [pow_add]
          ring

/--
After the substitution `q ↦ q²`, `z ↦ -zq`, a finite-JTP summand is exactly
the Laurent monomial `z^l q^{l²}` times the finite Gaussian factor, where
`l = k - n`.
-/
theorem finiteJTPSummand_qsq_neg_zq (q z : ℂ) (hq : q ≠ 0) (n k : Nat) :
    finiteJTPSummand (q ^ 2) (-(z * q)) n k =
      gaussianBinom (q ^ 2) (2 * n) k * z ^ ((k : Int) - (n : Int)) *
        q ^ (((k : Int) - (n : Int)) ^ 2) := by
  simp only [finiteJTPSummand]
  set l : Int := (k : Int) - (n : Int)
  have hl_nonneg : 0 ≤ l * (l - 1) / 2 := int_l_mul_l_sub_one_div_two_nonneg l
  have htwo : (2 : Int) ∣ l * (l - 1) := int_two_dvd_mul_pred l
  have hpow : (q ^ 2) ^ (l * (l - 1) / 2).toNat = q ^ (l * (l - 1)) := by
    have hto : (((l * (l - 1) / 2).toNat : Int) = l * (l - 1) / 2) :=
      Int.toNat_of_nonneg hl_nonneg
    rw [← zpow_natCast (q ^ 2) (l * (l - 1) / 2).toNat]
    rw [hto]
    change (q ^ (2 : ℤ)) ^ (l * (l - 1) / 2) = q ^ (l * (l - 1))
    rw [← zpow_mul q (2 : ℤ) (l * (l - 1) / 2)]
    congr 1
    have hdiv := Int.ediv_mul_cancel htwo
    omega
  rw [hpow]
  rw [show -(-(z * q)) = z * q by ring]
  rw [mul_zpow]
  rw [show gaussianBinom (q ^ 2) (2 * n) k * q ^ (l * (l - 1)) * (z ^ l * q ^ l) =
      gaussianBinom (q ^ 2) (2 * n) k * z ^ l * (q ^ (l * (l - 1)) * q ^ l) by
    ring]
  rw [← zpow_add₀ hq]
  congr 2
  ring

/-- The finite-JTP RHS after `q ↦ q²`, `z ↦ -zq` as a weighted symmetric Laurent sum. -/
theorem finiteJTPRHS_qsq_neg_zq (q z : ℂ) (hq : q ≠ 0) (n : Nat) :
    finiteJTPRHS (q ^ 2) (-(z * q)) n =
      natSum (fun k =>
        gaussianBinom (q ^ 2) (2 * n) k * z ^ ((k : Int) - (n : Int)) *
          q ^ (((k : Int) - (n : Int)) ^ 2)) (2 * n) := by
  unfold finiteJTPRHS
  exact natSum_congr_le (2 * n) fun k _ => finiteJTPSummand_qsq_neg_zq q z hq n k

/-- The core sum identity: `(-z)^n * finiteJTPRHS = qPoch(z/q^n, q, 2n) * q^{tri n}`. -/
private lemma finiteJTPRHS_mul_neg_z_pow (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n : Nat) :
    (-z) ^ n * finiteJTPRHS q z n =
      qPoch (z / q ^ n) q (2 * n) * q ^ (triangular n) := by
  rw [qBinomialTheorem_chanForm q (z / q ^ n) (2 * n)]
  simp only [finiteJTPRHS]
  -- LHS = ∑ ((-z)^n * summand_k), RHS = (∑ chan_k) * q^{tri n} = ∑ (chan_k * q^{tri n})
  rw [← natSum_mul_left ((-z) ^ n)
    (fun k => finiteJTPSummand q z n k) (2 * n)]
  rw [← natSum_mul_right
    (fun k => gaussianBinom q (2 * n) k * q ^ (k * (k - 1) / 2) *
      (-1) ^ k * (z / q ^ n) ^ k) (q ^ triangular n) (2 * n)]
  exact natSum_congr_le (2 * n) fun k _ => summand_shift q z hz hq n k

/--
**The finite Jacobi triple product** (Chan, Theorem 3.3):
`(z; q)_n (z⁻¹ q; q)_n = ∑_{k=0}^{2n} [2n, k]_q  q^{(k−n)(k−n−1)/2} (−z)^{k−n}`.
-/
theorem finite_jacobi_triple_product (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n : Nat) :
    qPoch z q n * qPoch (z⁻¹ * q) q n = finiteJTPRHS q z n := by
  have hnz : (-z) ^ n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hz)
  have hrefl := qPoch_reflection_two_mul_shifted q z hq hz n
  have hsum := finiteJTPRHS_mul_neg_z_pow q z hz hq n
  -- hrefl : qPoch(z/q^n, q, 2n) * q^{tri n} = (-z)^n * (z⁻¹q;q)_n * (z;q)_n
  -- hsum  : (-z)^n * finiteJTPRHS = qPoch(z/q^n, q, 2n) * q^{tri n}
  -- Therefore: (-z)^n * finiteJTPRHS = (-z)^n * (z;q)_n * (z⁻¹q;q)_n
  have h : (-z) ^ n * finiteJTPRHS q z n =
      (-z) ^ n * (qPoch z q n * qPoch (z⁻¹ * q) q n) := by
    rw [hsum, hrefl]; ring
  exact (mul_left_cancel₀ hnz h).symm

/--
Chapter 2's zero-based finite product is the even q-Pochhammer factor times
Chapter 3's finite JTP RHS after the substitution `q ↦ q²`, `z ↦ -zq`.
-/
theorem jacobiProductPartial_eq_qPoch_mul_finiteJTPRHS (q z : ℂ)
    (hq : q ≠ 0) (hz : z ≠ 0) (n : Nat) :
    Ch02.jacobiProductPartial q z n =
      qPoch (q ^ 2) (q ^ 2) n * finiteJTPRHS (q ^ 2) (-(z * q)) n := by
  rw [Ch02.jacobiProductPartial_eq_qPoch]
  have hparam : (-(z * q))⁻¹ * q ^ 2 = -(z⁻¹ * q) := by
    field_simp [hq, hz]
  have hfinite := finite_jacobi_triple_product (q ^ 2) (-(z * q))
    (neg_ne_zero.mpr (mul_ne_zero hz hq)) (pow_ne_zero 2 hq) n
  rw [hparam] at hfinite
  rw [← hfinite]
  ring

/--
Chapter 2's finite product partial as the even q-Pochhammer factor times a
Gaussian-weighted symmetric Laurent sum. This is the finite-limit form needed
to pass from Chapter 3's finite JTP to Chapter 2's infinite JTP.
-/
theorem jacobiProductPartial_eq_qPoch_mul_weightedLaurentSum (q z : ℂ)
    (hq : q ≠ 0) (hz : z ≠ 0) (n : Nat) :
    Ch02.jacobiProductPartial q z n =
      qPoch (q ^ 2) (q ^ 2) n *
        natSum (fun k =>
          gaussianBinom (q ^ 2) (2 * n) k * z ^ ((k : Int) - (n : Int)) *
            q ^ (((k : Int) - (n : Int)) ^ 2)) (2 * n) := by
  rw [jacobiProductPartial_eq_qPoch_mul_finiteJTPRHS q z hq hz n]
  rw [finiteJTPRHS_qsq_neg_zq q z hq n]

/--
Chapter 2's finite product partial in the centered symmetric-block form that
matches the fixed symmetric partial convergence interface.
-/
theorem jacobiProductPartial_eq_qPoch_mul_gaussianWeightedSymmetricPartial (q z : ℂ)
    (hq : q ≠ 0) (hz : z ≠ 0) (N : Nat) :
    Ch02.jacobiProductPartial q z N =
      qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedSymmetricPartial q z N N := by
  rw [jacobiProductPartial_eq_qPoch_mul_weightedLaurentSum q z hq hz N]
  rw [gaussianWeightedSymmetricPartial_eq_weightedLaurentNatSum]
  congr 1

/--
Finite-JTP limit form split into a fixed centered symmetric block and the
remaining finite nonzero-pair tail.
-/
theorem jacobiProductPartial_eq_qPoch_mul_fixedSymmetricPartial_add_tail (q z : ℂ)
    (hq : q ≠ 0) (hz : z ≠ 0) {N M : Nat} (hMN : M ≤ N) :
    Ch02.jacobiProductPartial q z N =
      qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedSymmetricPartial q z N M +
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N := by
  rw [jacobiProductPartial_eq_qPoch_mul_gaussianWeightedSymmetricPartial q z hq hz N]
  rw [gaussianWeightedSymmetricPartial_eq_add_tail q z hMN]
  ring

/--
Reduction of the nonzero-`q` Jacobi triple product to the remaining Gaussian
tail limit from the finite-JTP approach.
-/
theorem jacobiTripleProduct_of_gaussianWeightedTail_tendsto (q z : ℂ)
    (hq_norm : ‖q‖ < 1) (hq : q ≠ 0) (hz : z ≠ 0) (M : Nat)
    (htail :
      Tendsto (fun N : ℕ =>
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N) atTop
        (𝓝 (Ch02.jacobiInfiniteSeries q z - Ch02.jacobiSeriesSymmetricPartial q z M))) :
    Ch02.jacobiInfiniteProduct q z = Ch02.jacobiInfiniteSeries q z := by
  have hproduct := Ch02.tendsto_jacobiProductPartial q z hq_norm
  have hcore := tendsto_qPoch_mul_gaussianWeightedSymmetricPartial q z hq_norm M
  have hsum :
      Tendsto (fun N : ℕ =>
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedSymmetricPartial q z N M +
          qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N) atTop
        (𝓝 (Ch02.jacobiInfiniteSeries q z)) := by
    have h := hcore.add htail
    simpa using h
  have hdecomp :
      (fun N : ℕ => Ch02.jacobiProductPartial q z N) =ᶠ[atTop]
        (fun N : ℕ =>
          qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedSymmetricPartial q z N M +
            qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N) := by
    filter_upwards [eventually_ge_atTop M] with N hMN
    exact jacobiProductPartial_eq_qPoch_mul_fixedSymmetricPartial_add_tail q z hq hz hMN
  have hproduct_to_series : Tendsto (fun N : ℕ => Ch02.jacobiProductPartial q z N) atTop
      (𝓝 (Ch02.jacobiInfiniteSeries q z)) :=
    hsum.congr' hdecomp.symm
  exact tendsto_nhds_unique hproduct hproduct_to_series

/--
Equivalent finite-JTP reduction where the remaining Gaussian tail is required
to converge to the `tsum` of Chapter 2's symmetric pair tail.
-/
theorem jacobiTripleProduct_of_gaussianWeightedTail_tendsto_tsum (q z : ℂ)
    (hq_norm : ‖q‖ < 1) (hq : q ≠ 0) (hz : z ≠ 0) (M : Nat)
    (htail :
      Tendsto (fun N : ℕ =>
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N) atTop
        (𝓝 (∑' n : ℕ, Ch02.jacobiSeriesSymmetricPairTerm q z (n + M)))) :
    Ch02.jacobiInfiniteProduct q z = Ch02.jacobiInfiniteSeries q z := by
  refine jacobiTripleProduct_of_gaussianWeightedTail_tendsto q z hq_norm hq hz M ?_
  simpa [Ch02.tsum_jacobiSeriesSymmetricPairTerm_tail q z hq_norm M] using htail

/--
Dominated-convergence reduction for the finite-JTP Gaussian tail. It remains
to provide a summable bound for the zero-extended shifted tail summands.
-/
theorem jacobiTripleProduct_of_gaussianWeightedTail_dominated (q z : ℂ)
    (hq_norm : ‖q‖ < 1) (hq : q ≠ 0) (hz : z ≠ 0) (M : Nat)
    (bound : ℕ → ℝ) (h_sum : Summable bound)
    (h_bound :
      ∀ᶠ N in atTop, ∀ k,
        ‖gaussianWeightedTailSummand q z N M k‖ ≤ bound k) :
    Ch02.jacobiInfiniteProduct q z = Ch02.jacobiInfiniteSeries q z := by
  have htail_tsum :
      Tendsto (fun N : ℕ => ∑' k : ℕ, gaussianWeightedTailSummand q z N M k) atTop
        (𝓝 (∑' k : ℕ, Ch02.jacobiSeriesSymmetricPairTerm q z (k + M))) := by
    exact tendsto_tsum_of_dominated_convergence h_sum
      (fun k => by
        simpa [Nat.add_comm] using tendsto_gaussianWeightedTailSummand q z hq_norm M k)
      h_bound
  have htail :
      Tendsto (fun N : ℕ =>
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N) atTop
        (𝓝 (∑' k : ℕ, Ch02.jacobiSeriesSymmetricPairTerm q z (k + M))) :=
    htail_tsum.congr' (Eventually.of_forall fun N =>
      tsum_gaussianWeightedTailSummand q z N M)
  refine jacobiTripleProduct_of_gaussianWeightedTail_tendsto_tsum q z hq_norm hq hz M ?_
  simpa [Nat.add_comm] using htail



/--
Cancellation-free domination reduction: it is enough to bound the zero-extended
Gaussian tail summand by a constant multiple of the sum of the two norms in
the corresponding Chapter 2 symmetric pair.
-/
theorem jacobiTripleProduct_of_gaussianWeightedTail_norm_le_pairMajorant (q z : ℂ)
    (hq_norm : ‖q‖ < 1) (hq : q ≠ 0) (hz : z ≠ 0) (M : Nat) (C : ℝ)
    (h_bound :
      ∀ᶠ N in atTop, ∀ k,
        ‖gaussianWeightedTailSummand q z N M k‖ ≤
          C * Ch02.jacobiSeriesSymmetricPairNormMajorant q z (k + M)) :
    Ch02.jacobiInfiniteProduct q z = Ch02.jacobiInfiniteSeries q z := by
  have hmajorant : Summable fun r : ℕ =>
      Ch02.jacobiSeriesSymmetricPairNormMajorant q z r :=
    Ch02.summable_jacobiSeriesSymmetricPairNormMajorant q z hq_norm
  have hshift : Summable fun k : ℕ =>
      Ch02.jacobiSeriesSymmetricPairNormMajorant q z (k + M) := by
    exact (summable_nat_add_iff M).mpr hmajorant
  exact jacobiTripleProduct_of_gaussianWeightedTail_dominated q z hq_norm hq hz M
    (fun k => C * Ch02.jacobiSeriesSymmetricPairNormMajorant q z (k + M))
    (hshift.mul_left C) h_bound

/--
Jacobi's triple product, proved in Chapter 3 from the finite JTP and the
uniform Gaussian-tail domination package.
-/
theorem jacobiTripleProduct_via_finiteJTP (q z : ℂ) (hq_norm : ‖q‖ < 1) (hz : z ≠ 0) :
    Ch02.jacobiInfiniteProduct q z = Ch02.jacobiInfiniteSeries q z := by
  by_cases hq : q = 0
  · subst q
    exact Ch02.jacobiTripleProduct_q_zero z
  · rcases exists_gaussianWeightedTailSummand_pairMajorant_bound q z hq_norm 0 with
      ⟨C, _hC_nonneg, hbound⟩
    exact jacobiTripleProduct_of_gaussianWeightedTail_norm_le_pairMajorant q z hq_norm hq hz 0 C
      hbound





end FiniteJTP

end Ch03

namespace Ch02

/--
Jacobi's triple product identity (Chan Theorem 2.1, Eq. 2.1), proved via the
finite Jacobi triple product and Gaussian-tail domination from Chapter 3.
-/
theorem jacobiTripleProduct (q z : ℂ) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    jacobiInfiniteProduct q z = jacobiInfiniteSeries q z :=
  Ch03.jacobiTripleProduct_via_finiteJTP q z hq hz

end Ch02

end PartI
end RNotesQseries

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Audited Jacobi triple-product facade

This module isolates the large Chapter 3 dependency.  The public theorem below
is the only upstream analytic result used by the direct Ramanujan-theta bridge.
-/

namespace RNotes.Upstream

noncomputable abbrev jacobiInfiniteProduct (q z : ℂ) : ℂ :=
  RNotesQseries.PartI.Ch02.jacobiInfiniteProduct q z

noncomputable abbrev jacobiInfiniteSeries (q z : ℂ) : ℂ :=
  RNotesQseries.PartI.Ch02.jacobiInfiniteSeries q z

theorem jacobiTripleProduct (q z : ℂ) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    jacobiInfiniteProduct q z = jacobiInfiniteSeries q z :=
  RNotesQseries.PartI.Ch02.jacobiTripleProduct q z hq hz

theorem jacobiInfiniteProduct_eq_tprod_natFactor (q z : ℂ) :
    jacobiInfiniteProduct q z =
      ∏' n : ℕ, RNotesQseries.PartI.Ch02.jacobiProductNatFactor q z n :=
  RNotesQseries.PartI.Ch02.jacobiInfiniteProduct_eq_tprod_natFactor q z

end RNotes.Upstream

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Direct Jacobi triple product for Ramanujan's `f(a,b)`

The public representation stays in the direct two-parameter notation.  A
square root of `a*b` is chosen only inside the proof that transports the
audited `q,z` Jacobi triple product; the term and product calculations
eliminate that choice.
-/

namespace RNotes

/-- The direct q-Pochhammer product attached to Ramanujan's `f(a,b)`. -/
noncomputable def ramanujanThetaProduct (a b : ℂ) : ℂ :=
  qPochhammerInfinity (-a) (a * b) *
    qPochhammerInfinity (-b) (a * b) *
      qPochhammerInfinity (a * b) (a * b)

theorem thetaTerm_eq_jacobiTerm_of_sq
    (a b r : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ^ 2 = a * b) (n : ℤ) :
    ramanujanThetaTerm a b n = (a / r) ^ n * r ^ (n ^ 2) := by
  have hr0 : r ≠ 0 := by
    intro hz
    have : a * b = 0 := by simpa [hz] using hr.symm
    exact (mul_ne_zero ha hb) this
  have hchoose : ∀ m : ℕ, 2 * Nat.choose m 2 + m = m ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hs : Nat.choose (Nat.succ m) 2 = Nat.choose m 2 + m := by
          simpa [Nat.succ_eq_add_one] using choose_two_succ m
        rw [hs]
        calc
          2 * (Nat.choose m 2 + m) + (m + 1) =
              (2 * Nat.choose m 2 + m) + (2 * m + 1) := by omega
          _ = m ^ 2 + (2 * m + 1) := by rw [ih]
          _ = (m + 1) ^ 2 := by ring
  cases n with
  | ofNat n =>
      simp only [Int.ofNat_eq_natCast, ramanujanThetaTerm_natCast,
        thetaNatTerm, zpow_natCast]
      have hz :
          ((n : ℤ) ^ 2) = ((2 * Nat.choose n 2 + n : ℕ) : ℤ) := by
        exact_mod_cast (hchoose n).symm
      rw [hz, zpow_natCast]
      rw [div_pow, pow_add, pow_mul, hr, mul_pow]
      field_simp [hr0]
  | negSucc n =>
      rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega]
      rw [ramanujanThetaTerm_neg_natCast]
      simp only [thetaNatTerm, zpow_neg, zpow_natCast, inv_mul_eq_div]
      have hz :
          (-((n + 1 : ℕ) : ℤ)) ^ 2 =
            ((2 * Nat.choose (n + 1) 2 + (n + 1) : ℕ) : ℤ) := by
        rw [neg_sq]
        exact_mod_cast (hchoose (n + 1)).symm
      rw [hz, zpow_natCast]
      rw [pow_add r (2 * Nat.choose (n + 1) 2) (n + 1),
        pow_mul r 2 (Nat.choose (n + 1) 2), hr, div_pow, mul_pow]
      field_simp [ha, hr0]
      rw [← pow_mul r (n + 1) 2, Nat.mul_comm (n + 1) 2,
        pow_mul r 2 (n + 1), hr, mul_pow]
      ring

theorem jacobiProductNatFactor_eq_thetaProductFactor_of_sq
    (a b r : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ^ 2 = a * b) (n : ℕ) :
    RNotesQseries.PartI.Ch02.jacobiProductNatFactor r (a / r) n =
      qPochhammerFactor (-a) (a * b) n *
        qPochhammerFactor (-b) (a * b) n *
          qPochhammerFactor (a * b) (a * b) n := by
  have hr0 : r ≠ 0 := by
    intro hz
    have : a * b = 0 := by simpa [hz] using hr.symm
    exact (mul_ne_zero ha hb) this
  simp only [RNotesQseries.PartI.Ch02.jacobiProductNatFactor,
    RNotesQseries.PartI.Ch02.jacobiProductEvenFactor,
    RNotesQseries.PartI.Ch02.jacobiProductOddFactor,
    qPochhammerFactor]
  have heven : r ^ (2 * (n + 1)) = (a * b) ^ (n + 1) := by
    rw [pow_mul, hr]
  have hodd : r ^ (2 * (n + 1) - 1) = r * (a * b) ^ n := by
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
      pow_add, pow_mul, hr]
    ring
  rw [heven, hodd]
  field_simp [ha, hr0]
  rw [hr]
  ring

theorem jacobiInfiniteProduct_eq_thetaProduct_of_sq
    (a b r : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ‖a * b‖ < 1) (hr : r ^ 2 = a * b) :
    RNotes.Upstream.jacobiInfiniteProduct r (a / r) =
      ramanujanThetaProduct a b := by
  have h1 : Multipliable (qPochhammerFactor (-a) (a * b)) :=
    (qPochhammer_converges (-a) (a * b) hab).multipliable
  have h2 : Multipliable (qPochhammerFactor (-b) (a * b)) :=
    (qPochhammer_converges (-b) (a * b) hab).multipliable
  have h3 : Multipliable (qPochhammerFactor (a * b) (a * b)) :=
    (qPochhammer_converges (a * b) (a * b) hab).multipliable
  rw [RNotes.Upstream.jacobiInfiniteProduct_eq_tprod_natFactor,
    ramanujanThetaProduct, qPochhammerInfinity, qPochhammerInfinity,
    qPochhammerInfinity]
  calc
    (∏' n : ℕ,
        RNotesQseries.PartI.Ch02.jacobiProductNatFactor r (a / r) n) =
        ∏' n : ℕ,
          (qPochhammerFactor (-a) (a * b) n *
            qPochhammerFactor (-b) (a * b) n) *
              qPochhammerFactor (a * b) (a * b) n := by
      apply tprod_congr
      intro n
      rw [jacobiProductNatFactor_eq_thetaProductFactor_of_sq a b r ha hb hr n]
    _ = ((∏' n : ℕ, qPochhammerFactor (-a) (a * b) n) *
          ∏' n : ℕ, qPochhammerFactor (-b) (a * b) n) *
            ∏' n : ℕ, qPochhammerFactor (a * b) (a * b) n := by
      rw [(h1.mul h2).tprod_mul h3, h1.tprod_mul h2]

/--
Jacobi's triple product in the direct `f(a,b)` notation, on the nondegenerate
locus.  Degenerate parameter formulas are kept separate.
-/
theorem ramanujanTheta_eq_thetaProduct
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : ‖a * b‖ < 1) :
    ramanujanTheta a b = ramanujanThetaProduct a b := by
  rcases IsAlgClosed.exists_pow_nat_eq (a * b) (by norm_num : 0 < 2) with
    ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    intro hz
    have : a * b = 0 := by simpa [hz] using hr.symm
    exact (mul_ne_zero ha hb) this
  have hrnorm : ‖r‖ < 1 := by
    have hsq : ‖r‖ ^ 2 < 1 := by
      rw [← norm_pow, hr]
      exact hab
    have habs : |‖r‖| < 1 := (sq_lt_one_iff_abs_lt_one ‖r‖).mp hsq
    simpa [abs_of_nonneg (norm_nonneg r)] using habs
  have hz : a / r ≠ 0 := div_ne_zero ha hr0
  calc
    ramanujanTheta a b = RNotes.Upstream.jacobiInfiniteSeries r (a / r) := by
      unfold ramanujanTheta RNotes.Upstream.jacobiInfiniteSeries
        RNotesQseries.PartI.Ch02.jacobiInfiniteSeries
      apply tsum_congr
      intro n
      exact thetaTerm_eq_jacobiTerm_of_sq a b r ha hb hr n
    _ = RNotes.Upstream.jacobiInfiniteProduct r (a / r) :=
      (RNotes.Upstream.jacobiTripleProduct r (a / r) hrnorm hz).symm
    _ = ramanujanThetaProduct a b :=
      jacobiInfiniteProduct_eq_thetaProduct_of_sq a b r ha hb hab hr

end RNotes

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Analytic root-of-unity products for Part I, Entry 1.2.2

The finite orbit identity lifts to convergent q-Pochhammer products. Absolute
convergence is supplied by the open unit disk, including possible zero
factors; no infinite-product rearrangement is justified by totalized values.
-/

namespace RNotes.PartI.Chapter01.ThirdIdentityProducts

open RNotes
open scoped BigOperators

/-- Rotating the first q-Pochhammer parameter through a complete fifth-root
orbit raises both parameters to the fifth power. We commute the finite orbit
product with the convergent infinite product, then use the linear-factor
identity at each index. -/
theorem qpoch_fifth_orbit (z a q : ℂ) (hz : IsPrimitiveRoot z 5)
    (hq : ‖q‖ < 1) :
    (∏ j ∈ Finset.range 5, qPochhammerInfinity (z^j*a) q) =
      qPochhammerInfinity (a^5) (q^5) := by
  unfold qPochhammerInfinity
  rw [← Multipliable.tprod_finsetProd
    (fun j (_ : j ∈ Finset.range 5) =>
      (qPochhammer_converges (z^j*a) q hq).multipliable)]
  apply tprod_congr
  intro n
  simp only [qPochhammerFactor]
  calc
    _ = ∏ j ∈ Finset.range 5, (1-z^j*(a*q^n)) := by
      apply Finset.prod_congr rfl
      intro j hj
      ring
    _ = 1-(a*q^n)^5 := ThirdIdentityAlgebra.primitive_fifth_linear_product z (a*q^n) hz
    _ = _ := by simp only [mul_pow, ← pow_mul]; rw [Nat.mul_comm n 5]

/-- Splitting an infinite q-Pochhammer product into its five residue classes
changes its base to `q^5`. This keeps all five factors separately, so the
identity remains valid even at zeros of a residue product. -/
theorem qpoch_five_dissection (a q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity a q =
      ∏ j : Fin 5, qPochhammerInfinity (a*q^j.val) (q^5) := by
  let e : ℕ ≃ Fin 5 × ℕ := (Nat.divModEquiv 5).trans (Equiv.prodComm _ _)
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hterm (j : Fin 5) (n : ℕ) :
      qPochhammerFactor a q (e.symm (j,n)) =
        qPochhammerFactor (a*q^j.val) (q^5) n := by
    change 1-a*q^(n*5+j.val) = 1-(a*q^j.val)*(q^5)^n
    simp only [pow_add, ← pow_mul]
    rw [Nat.mul_comm n 5]
    ring
  have hfull : Multipliable (fun p : Fin 5 × ℕ => qPochhammerFactor a q (e.symm p)) :=
    (e.symm.multipliable_iff (f := qPochhammerFactor a q)).mpr
      (qPochhammer_converges a q hq).multipliable
  have hfiber (j : Fin 5) : Multipliable (fun n : ℕ => qPochhammerFactor a q (e.symm (j,n))) := by
    simp_rw [hterm]
    exact (qPochhammer_converges (a*q^j.val) (q^5) hq5).multipliable
  rw [qPochhammerInfinity, ← e.symm.tprod_eq (qPochhammerFactor a q), hfull.tprod_prod' hfiber,
    tprod_fintype]
  apply Finset.prod_congr rfl
  intro j hj
  unfold qPochhammerInfinity
  exact tprod_congr (hterm j)


/-- For simultaneous root rotations of the parameter and base, split the
infinite index into five residue classes first. Each column then has a fixed
base `q^5`, and its rotating parameter is controlled by `k+l*t`. -/
theorem qpoch_mixed_rotation (z a q : ℂ) (hz : IsPrimitiveRoot z 5)
    (hq : ‖q‖ < 1) (k l : ℕ) :
    (∏ j : Fin 5, qPochhammerInfinity (z^(j.val*k)*a) (z^(j.val*l)*q)) =
      ∏ t : Fin 5, ∏ j : Fin 5,
        qPochhammerInfinity ((z^(k+l*t.val))^j.val*(a*q^t.val)) (q^5) := by
  have hznorm : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by norm_num)
  have hbase (j : Fin 5) : (z^(j.val*l)*q)^5 = q^5 := by
    rw [mul_pow, ← pow_mul, show j.val*l*5 = 5*(j.val*l) by ring,
      pow_mul, hz.pow_eq_one]
    simp
  have hparam (j t : Fin 5) :
      z^(j.val*k)*a*(z^(j.val*l)*q)^t.val =
        (z^(k+l*t.val))^j.val*(a*q^t.val) := by
    simp only [mul_pow, ← pow_mul]
    rw [show (k+l*t.val)*j.val = j.val*k+(j.val*l)*t.val by ring, pow_add]
    ring
  calc
    _ = ∏ j : Fin 5, ∏ t : Fin 5,
        qPochhammerInfinity ((z^(k+l*t.val))^j.val*(a*q^t.val)) (q^5) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [qpoch_five_dissection _ _ (by simpa [norm_mul, norm_pow, hznorm] using hq)]
      apply Finset.prod_congr rfl
      intro t ht
      rw [hbase, hparam]
    _ = _ := Finset.prod_comm


/-- A root-power orbit is either the constant orbit, when `5` divides its
exponent, or a full primitive orbit. This dichotomy isolates exactly the
exceptional residue needed by the mixed product. -/
theorem qpoch_orbit_power (z a q : ℂ) (hz : IsPrimitiveRoot z 5)
    (hq : ‖q‖ < 1) (k : ℕ) :
    (∏ j : Fin 5, qPochhammerInfinity ((z^k)^j.val*a) q) =
      if k % 5 = 0 then (qPochhammerInfinity a q)^5
        else qPochhammerInfinity (a^5) (q^5) := by
  by_cases hk : k % 5 = 0
  · rw [if_pos hk, pow_eq_pow_mod k hz.pow_eq_one, hk]
    simp
  · rw [if_neg hk, Fin.prod_univ_eq_prod_range
      (fun j => qPochhammerInfinity ((z^k)^j*a) q) 5]
    apply qpoch_fifth_orbit _ _ _ _ hq
    apply hz.pow_of_coprime
    apply Nat.Coprime.symm
    exact (Nat.prime_five.coprime_iff_not_dvd).mpr
      (fun h => hk (Nat.mod_eq_zero_of_dvd h))

/-- Evaluation of every column after the five-class dissection. The sole
exceptional residue gives an ordinary fifth power; the other columns give
q-Pochhammer products with base `q^25`. -/
theorem qpoch_mixed_evaluated (z a q : ℂ) (hz : IsPrimitiveRoot z 5)
    (hq : ‖q‖ < 1) (k : ℕ) :
    (∏ j : Fin 5, qPochhammerInfinity (z^(j.val*k)*a) (z^(j.val*3)*q)) =
      ∏ t : Fin 5,
        if (k+3*t.val) % 5 = 0 then (qPochhammerInfinity (a*q^t.val) (q^5))^5
          else qPochhammerInfinity ((a*q^t.val)^5) ((q^5)^5) := by
  rw [qpoch_mixed_rotation z a q hz hq k 3]
  apply Finset.prod_congr rfl
  intro t ht
  apply qpoch_orbit_power _ _ _ hz
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)


/-- The parameter rotation of weight one has exceptional index `3`.
Multiplying back precisely that missing factor yields a denominator-free
identity, including every zero of that factor. -/
theorem qpoch_mixed_clear_one (z a q : ℂ) (hz : IsPrimitiveRoot z 5)
    (hq : ‖q‖ < 1) :
    (∏ j : Fin 5, qPochhammerInfinity (z^(j.val*1)*a) (z^(j.val*3)*q)) *
      qPochhammerInfinity (a^5*q^15) (q^25) =
      qPochhammerInfinity (a^5) (q^5) *
        (qPochhammerInfinity (a*q^3) (q^5))^5 := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [qpoch_mixed_evaluated z a q hz hq 1,
    qpoch_five_dissection (a^5) (q^5) hq5]
  simp only [Fin.prod_univ_succ]
  norm_num
  simp only [mul_pow, ← pow_mul]
  norm_num
  ring

/-- The parameter rotation of weight two has exceptional index `1`.
The proof keeps the missing factor rather than cancelling it, preserving
validity when the theta denominator later vanishes. -/
theorem qpoch_mixed_clear_two (z a q : ℂ) (hz : IsPrimitiveRoot z 5)
    (hq : ‖q‖ < 1) :
    (∏ j : Fin 5, qPochhammerInfinity (z^(j.val*2)*a) (z^(j.val*3)*q)) *
      qPochhammerInfinity (a^5*q^5) (q^25) =
      qPochhammerInfinity (a^5) (q^5) *
        (qPochhammerInfinity (a*q) (q^5))^5 := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [qpoch_mixed_evaluated z a q hz hq 2,
    qpoch_five_dissection (a^5) (q^5) hq5]
  simp only [Fin.prod_univ_succ]
  norm_num
  simp only [mul_pow, ← pow_mul]
  norm_num
  ring

/-- The base-factor rotation has weight three and exceptional index `4`.
This is the third q-Pochhammer component of the theta product identity. -/
theorem qpoch_mixed_clear_three (z a q : ℂ) (hz : IsPrimitiveRoot z 5)
    (hq : ‖q‖ < 1) :
    (∏ j : Fin 5, qPochhammerInfinity (z^(j.val*3)*a) (z^(j.val*3)*q)) *
      qPochhammerInfinity (a^5*q^20) (q^25) =
      qPochhammerInfinity (a^5) (q^5) *
        (qPochhammerInfinity (a*q^4) (q^5))^5 := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [qpoch_mixed_evaluated z a q hz hq 3,
    qpoch_five_dissection (a^5) (q^5) hq5]
  simp only [Fin.prod_univ_succ]
  norm_num
  simp only [mul_pow, ← pow_mul]
  norm_num
  ring

end RNotes.PartI.Chapter01.ThirdIdentityProducts

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The theta product in Entry 1.2.2

Source: Andrews--Berndt, Part I, Lemma 1.2.4, printed pp. 14--16,
full-volume PDF pp. 25--27, equations (1.2.7)--(1.2.8); its `p=5,j=1,k=2`
specialization is (1.2.20), printed p. 18, PDF p. 29. The fifth-root product
is proved by Jacobi's triple product and residue-class
rearrangements of absolutely convergent q-products. Multiplying the three
cleared mixed-orbit identities retains every zero of the theta denominator.
The zero-parameter boundary is evaluated directly from the theta series.
-/

namespace RNotes.PartI.Chapter01.ThirdIdentityTheta
open RNotes
open RNotes.PartI.Chapter01.Entry_1_2_2
open RNotes.PartI.Chapter01.ThirdIdentityProducts
open scoped BigOperators

/-- Jacobi's product with both theta arguments negative. The normalization
makes the q-Pochhammer parameters unsigned monomials and keeps their common
base equal to the product of the monomials. -/
theorem negativeThetaProduct (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ‖a*b‖ < 1) :
    ramanujanTheta (-a) (-b) = qPochhammerInfinity a (a*b) *
      qPochhammerInfinity b (a*b) * qPochhammerInfinity (a*b) (a*b) := by
  simpa [ramanujanThetaProduct] using
    ramanujanTheta_eq_thetaProduct (-a) (-b) (neg_ne_zero.mpr ha)
      (neg_ne_zero.mpr hb) (by simpa using hab)

/-- The fifth-root theta product on the nonzero parameter locus. The three
mixed q-product identities have exactly the three Jacobi factors of the
large theta as their missing factors; multiplying them needs no cancellation.
This is the product lemma used in the third identity, with the common base
written `a*b` to expose its algebraic structure. -/
theorem thetaProduct_nonzero (z a b : ℂ) (hz : IsPrimitiveRoot z 5)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : ‖a*b‖ < 1) :
    ramanujanTheta (-(b^5*(a*b)^5)) (-(a^5*(a*b)^15)) *
      (∏ j : Fin 5, ramanujanTheta (-(z^j.val*a)) (-(z^(j.val*2)*b))) =
    ramanujanTheta (-(a^5)) (-(b^5)) *
      ramanujanTheta (-(b*(a*b))) (-(a*(a*b)^3)) ^ 5 := by
  let s := a*b
  have hs : ‖s‖ < 1 := hab
  have hs0 : s ≠ 0 := mul_ne_zero ha hb
  have hs5 : ‖s^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg s) hs (by norm_num)
  have hs25 : ‖s^25‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg s) hs (by norm_num)
  have hznorm : ‖z‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by norm_num)
  have hz0 : z ≠ 0 := hz.ne_zero (by norm_num)
  have baseA : (b^5*s^5)*(a^5*s^15) = s^25 := by dsimp [s]; ring
  have baseB : a^5*b^5 = s^5 := by dsimp [s]; ring
  have baseC : (b*s)*(a*s^3) = s^5 := by dsimp [s]; ring
  have hA : ramanujanTheta (-(b^5*s^5)) (-(a^5*s^15)) =
      qPochhammerInfinity (b^5*s^5) (s^25) *
      qPochhammerInfinity (a^5*s^15) (s^25) *
      qPochhammerInfinity (s^25) (s^25) := by
    rw [negativeThetaProduct _ _ (by simp [hb, hs0]) (by simp [ha, hs0])
      (by rw [baseA]; exact hs25), baseA]
  have hB : ramanujanTheta (-(a^5)) (-(b^5)) =
      qPochhammerInfinity (a^5) (s^5) * qPochhammerInfinity (b^5) (s^5) *
      qPochhammerInfinity (s^5) (s^5) := by
    rw [negativeThetaProduct _ _ (by simp [ha]) (by simp [hb])
      (by rw [baseB]; exact hs5), baseB]
  have hC : ramanujanTheta (-(b*s)) (-(a*s^3)) =
      qPochhammerInfinity (b*s) (s^5) * qPochhammerInfinity (a*s^3) (s^5) *
      qPochhammerInfinity (s^5) (s^5) := by
    rw [negativeThetaProduct _ _ (by simp [hb, hs0]) (by simp [ha, hs0])
      (by rw [baseC]; exact hs5), baseC]
  have hrot (j : Fin 5) : ramanujanTheta (-(z^j.val*a)) (-(z^(j.val*2)*b)) =
      qPochhammerInfinity (z^(j.val*1)*a) (z^(j.val*3)*s) *
      qPochhammerInfinity (z^(j.val*2)*b) (z^(j.val*3)*s) *
      qPochhammerInfinity (z^(j.val*3)*s) (z^(j.val*3)*s) := by
    have hp : (z^j.val*a)*(z^(j.val*2)*b) = z^(j.val*3)*s := by
      dsimp [s]
      rw [show j.val*3 = j.val+j.val*2 by omega, pow_add]
      ring
    rw [negativeThetaProduct _ _ (by simp [ha, hz0]) (by simp [hb, hz0])
      (by rw [hp]; simpa [norm_mul, norm_pow, hznorm] using hs), hp]
    simp
  have hp1 := qpoch_mixed_clear_one z a s hz hs
  have hp2 := qpoch_mixed_clear_two z b s hz hs
  have hp3 := qpoch_mixed_clear_three z s s hz hs
  have he3 : s^5*s^20 = s^25 := by ring
  have he4 : s*s^4 = s^5 := by ring
  rw [he3, he4] at hp3
  change ramanujanTheta (-(b^5*s^5)) (-(a^5*s^15)) * _ =
    ramanujanTheta (-(a^5)) (-(b^5)) * ramanujanTheta (-(b*s)) (-(a*s^3))^5
  rw [hA, hB, hC]
  simp_rw [hrot]
  simp only [Finset.prod_mul_distrib]
  convert congrArg₂ (· * ·) (congrArg₂ (· * ·) hp1 hp2) hp3 using 1 <;> (try rfl) <;> ring

/-- The denominator-cleared theta product in the variables of Entry 1.2.2.
The nonzero case specializes the three-factor product argument to
`a=r`, `b=λr²`. At `r=0` every theta is 1; at `λ=0` the identity is the
finite cyclotomic factorization `∏(1-ζʲr)=1-r⁵`. No theta value is cancelled. -/
theorem thetaProduct (l r z : ℂ) (hz : IsPrimitiveRoot z 5)
    (hdom : sourceDomain l r) :
    A l (r^5) * (∏ j ∈ Finset.range 5, T l (z^j*r)) = C l (r^5) := by
  by_cases hr : r = 0
  · subst r
    norm_num [A, T, C, ramanujanTheta_right_zero]
  by_cases hl : l = 0
  · subst l
    simpa [A, T, C, ramanujanTheta_right_zero, sub_eq_add_neg] using
      ThirdIdentityAlgebra.primitive_fifth_linear_product z r hz
  have hs : ‖r*(l*r^2)‖ < 1 := by
    have he : r*(l*r^2) = l*r^3 := by ring
    rw [he]
    exact hdom
  have h := thetaProduct_nonzero z r (l*r^2) hz hr
    (mul_ne_zero hl (pow_ne_zero _ hr)) hs
  have hA : A l (r^5) =
      ramanujanTheta (-((l*r^2)^5*(r*(l*r^2))^5))
        (-(r^5*(r*(l*r^2))^15)) := by
    unfold A
    congr 1 <;> ring
  have hC : C l (r^5) =
      ramanujanTheta (-(r^5)) (-((l*r^2)^5)) *
        ramanujanTheta (-((l*r^2)*(r*(l*r^2))))
          (-(r*(r*(l*r^2))^3))^5 := by
    unfold C
    congr 2 <;> congr 1 <;> ring
  have hT : (∏ j ∈ Finset.range 5, T l (z^j*r)) =
      ∏ j : Fin 5, ramanujanTheta (-(z^j.val*r)) (-(z^(j.val*2)*(l*r^2))) := by
    rw [Fin.prod_univ_eq_prod_range
      (fun j => ramanujanTheta (-(z^j*r)) (-(z^(j*2)*(l*r^2)))) 5]
    apply Finset.prod_congr rfl
    intro j hj
    unfold T
    congr 1
    simp only [mul_pow, pow_mul]
    ring
  rw [hA, hT, hC]
  exact h

end RNotes.PartI.Chapter01.ThirdIdentityTheta

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Rotation assembly for the third identity of Entry 1.2.2

Equations (1.2.18)--(1.2.19), printed page 18 (PDF page 29), multiply
the first identity along a fifth-root orbit. We use its denominator-cleared
form, so the assembly also holds at zero parameters and zeros of the common
theta denominator. The analytic evaluation of the theta product is separate.
-/

namespace RNotes.PartI.Chapter01.Entry_1_2_2

open scoped BigOperators

/-- Multiplication by a fifth root of unity preserves the convergence disk,
because its norm is one. No nonzero condition on the parameter is needed. -/
theorem sourceDomain_rotation (lambda r z : ℂ) (hz : z ^ 5 = 1)
    (hdom : sourceDomain lambda r) (j : ℕ) :
    sourceDomain lambda (z ^ j * r) := by
  have hn : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz (by norm_num)
  simpa only [sourceDomain, norm_mul, norm_pow, hn, one_pow, one_mul] using hdom

/-- The first identity at a rotated fifth root has the same three numerators
and denominator factor, since the fifth power of the parameter is unchanged. -/
theorem theta_rotation_eq (lambda r z : ℂ) (hz : z ^ 5 = 1)
    (hdom : sourceDomain lambda r) (j : ℕ) :
    T lambda (z ^ j * r) = NP lambda (r ^ 5) -
      (z ^ j * r) ^ 2 * NQ lambda (r ^ 5) - z ^ j * r * A lambda (r ^ 5) := by
  have hp : (z ^ j * r) ^ 5 = r ^ 5 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm j 5, pow_mul, hz, one_pow, one_mul]
  have h := firstCleared lambda (z ^ j * r) (sourceDomain_rotation lambda r z hz hdom j)
  rw [hp] at h
  linear_combination -h

/-- Normalize a rotated theta factor by its inverse root. The inverse is a
natural power `z^(5-j)`, retaining a polynomial statement at every parameter. -/
theorem normalized_theta_rotation (lambda r z : ℂ) (hz : z ^ 5 = 1)
    (hdom : sourceDomain lambda r) (j : ℕ) (hj : j < 5) :
    z ^ (5-j) * T lambda (z ^ j * r) =
      z ^ (5-j) * NP lambda (r ^ 5) - z ^ j * (r ^ 2 * NQ lambda (r ^ 5)) -
        r * A lambda (r ^ 5) := by
  have hi : z ^ (5-j) * z ^ j = 1 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega), hz]
  rw [theta_rotation_eq lambda r z hz hdom j]
  linear_combination -(z ^ j * r ^ 2 * NQ lambda (r ^ 5) + r * A lambda (r ^ 5)) * hi

/-- Multiplying the five rotated first identities gives the homogeneous
polynomial from equation (1.2.19). The inverse rotation factors multiply to
`z^15=1`, so no root factor or division remains in the product. -/
theorem theta_rotation_product (lambda r z : ℂ) (hz : IsPrimitiveRoot z 5)
    (hdom : sourceDomain lambda r) :
    (∏ j ∈ Finset.range 5, T lambda (z ^ j * r)) =
      NP lambda (r ^ 5) ^ 5 - (r ^ 2 * NQ lambda (r ^ 5)) ^ 5 -
        (r * A lambda (r ^ 5)) ^ 5 -
        5 * NP lambda (r ^ 5) * (r ^ 2 * NQ lambda (r ^ 5)) *
          (r * A lambda (r ^ 5)) ^ 3 -
        5 * NP lambda (r ^ 5) ^ 2 * (r ^ 2 * NQ lambda (r ^ 5)) ^ 2 *
          (r * A lambda (r ^ 5)) := by
  have hphase : (∏ j ∈ Finset.range 5, z ^ (5-j)) = 1 := by
    norm_num [Finset.prod_range_succ]
    calc
      z ^ 5 * z ^ 4 * z ^ 3 * z ^ 2 * z = (z ^ 5) ^ 3 := by ring
      _ = 1 := by rw [hz.pow_eq_one]; norm_num
  calc
    _ = ∏ j ∈ Finset.range 5, z ^ (5-j) * T lambda (z ^ j * r) := by
      rw [Finset.prod_mul_distrib, hphase, one_mul]
    _ = ∏ j ∈ Finset.range 5,
        (z ^ (5-j) * NP lambda (r ^ 5) - z ^ j * (r ^ 2 * NQ lambda (r ^ 5)) -
          r * A lambda (r ^ 5)) := by
      apply Finset.prod_congr rfl
      intro j hj
      exact normalized_theta_rotation lambda r z hz.pow_eq_one hdom j
        (Finset.mem_range.mp hj)
    _ = _ := ThirdIdentityAlgebra.primitive_fifth_product z _ _ _ hz

end RNotes.PartI.Chapter01.Entry_1_2_2

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 1.2.2: product identities and regular-locus formulas

The first-identity module supplies the common theta expressions and their
five-residue dissection. The remaining identities use a determinant-five
lattice decomposition and the homogeneous fifth-root product, respectively.
The ordinary quotients are recovered only on their explicit regular locus.
-/

namespace RNotes.PartI.Chapter01.Entry_1_2_2

open RNotes



/-- Cleared (1.2.3), obtained by multiplying the printed identity by
`r^5*A^6`. With `X=NP`, `Y=r^2*NQ`, and `D=r*A`, its homogeneous form is
`A*(X^5-Y^5-D^5-5*X*Y*D^3-5*X^2*Y^2*D)=C`.
The fifth-root product in equations (1.2.18)--(1.2.20) supplies this form
without cancellation, including zeros of the common theta denominator. -/
theorem thirdCleared
    (lambda r : ℂ) (hdom : sourceDomain lambda r) :
    A lambda (r ^ 5) *
      ((NP lambda (r ^ 5)) ^ 5 - (r ^ 2 * NQ lambda (r ^ 5)) ^ 5 -
        (r * A lambda (r ^ 5)) ^ 5 -
        5 * NP lambda (r ^ 5) * (r ^ 2 * NQ lambda (r ^ 5)) *
          (r * A lambda (r ^ 5)) ^ 3 -
        5 * (NP lambda (r ^ 5)) ^ 2 * (r ^ 2 * NQ lambda (r ^ 5)) ^ 2 *
          (r * A lambda (r ^ 5))) = C lambda (r ^ 5) := by
  have hz := Complex.isPrimitiveRoot_exp 5 (by norm_num : (5 : ℕ) ≠ 0)
  have h := ThirdIdentityTheta.thetaProduct lambda r _ hz hdom
  rw [theta_rotation_product lambda r _ hz hdom] at h
  exact h

/-! ## Printed regular-locus statements (derived from the cleared cores) -/





/-- The printed (1.2.3) `P^5 - Q^5 = 1 + 5PQ + 5P^2Q^2 + C/(q A^6)`. -/
theorem identity_123
    (lambda r : ℂ) (hdom : sourceDomain lambda r) (hreg : regularLocus lambda r) :
    P lambda r ^ 5 - Q lambda r ^ 5 =
      1 + 5 * (P lambda r * Q lambda r) +
        5 * (P lambda r ^ 2 * Q lambda r ^ 2) +
        C lambda (r ^ 5) / (r ^ 5 * A lambda (r ^ 5) ^ 6) := by
  have h := thirdCleared lambda r hdom
  rcases hreg with ⟨hr, hA⟩
  dsimp [P, Q]
  field_simp
  linear_combination h

end RNotes.PartI.Chapter01.Entry_1_2_2

end


/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_2_2_p03`

Title: Reconstructed P,Q identity 3.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.2.2, p. 13, eq. (1.2.3).
Follows from: rnote theorem `RNotes.PartI.Chapter01.Entry_1_2_2.identity_123` (cleared core `RNotes.PartI.Chapter01.Entry_1_2_2.thirdCleared`, with `C lambda q` the theta product of (1.2.3)); statement: none in `RNotes/PartI/Chapter01/Statements.lean` (source locators only).
Difference: the node uses `t` with `q = Complex.exp t` and `q^(1/5) = Complex.exp (t / 5)`; rnote uses `r` with `q = r ^ 5`. Take `r = Complex.exp (t / 5)`; then `r ^ 5 = Complex.exp t`, powers like `Complex.exp (7 * t)` in `ch1P`/`ch1Q` become `(r ^ 5) ^ 7`, and `r ≠ 0` (the first half of rnote's `regularLocus`) is automatic.
Difference: node hypothesis `‖l ^ 5 * Complex.exp (3 * t)‖ < 1` versus rnote `sourceDomain lambda r : ‖lambda * r ^ 3‖ < 1`; equivalent, the former is the fifth power of the latter's norm. Node `hden1` is the second half of rnote `regularLocus` (`A lambda (r ^ 5) ≠ 0`).
Difference: platform `ch1P l t`, `ch1Q l t` versus rnote `RNotes.PartI.Chapter01.Entry_1_2_2.P lambda r = NP lambda (r ^ 5) / (r * A lambda (r ^ 5))` and `Q lambda r = NQ lambda (r ^ 5) / (A lambda (r ^ 5) / r)`; same numerators; `ch1Q` has denominator `Complex.exp (-t / 5) * A` where rnote has `A / r` (equal because `Complex.exp (-t / 5) = r⁻¹`).
Difference: rnote right side `1 + 5 * (P * Q) + 5 * (P ^ 2 * Q ^ 2) + C lambda (r ^ 5) / (r ^ 5 * A lambda (r ^ 5) ^ 6)`; the node groups as `(5 * P) * Q`, `(5 * P ^ 2) * Q ^ 2` (ring) and expands `C` with `Complex.exp t` for `r ^ 5`.
Difference: platform `ramanujanTheta` and `eulerF` (= `qPochInf q q`) versus rnote `RNotes.ramanujanTheta` (tsum of `ramanujanThetaTerm` with `thetaForwardExponent`/`thetaBackwardExponent`) and `RNotes.eulerFunction` (= `qPochhammerInfinity q q`); after unfolding they are the same bilateral series and the same product.
-/
namespace RamanujanLostNotebook.PartI

private theorem entry1_2_2_p03_theta (a b : ℂ) :
    ramanujanTheta a b = RNotes.ramanujanTheta a b := rfl

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (t : ℂ) (l : ℂ) (hl : ‖l ^ 5 * Complex.exp (3 * t)‖ < 1) (hden1 : (ramanujanTheta (((-(l ^ 10)) * ((Complex.exp (t)) ^ 5))) (((-(l ^ 15)) * ((Complex.exp (t)) ^ 10)))) ≠ 0) :
    (((ch1P (l) (t)) ^ 5) - ((ch1Q (l) (t)) ^ 5)) = (((1 + ((5 * (ch1P (l) (t))) * (ch1Q (l) (t)))) + ((5 * ((ch1P (l) (t)) ^ 2)) * ((ch1Q (l) (t)) ^ 2))) + (((ramanujanTheta ((-(Complex.exp (t)))) (((-(l ^ 5)) * ((Complex.exp (t)) ^ 2)))) * ((ramanujanTheta (((-(l ^ 2)) * (Complex.exp (t)))) (((-(l ^ 3)) * ((Complex.exp (t)) ^ 2)))) ^ 5)) / ((Complex.exp (t)) * ((ramanujanTheta (((-(l ^ 10)) * ((Complex.exp (t)) ^ 5))) (((-(l ^ 15)) * ((Complex.exp (t)) ^ 10)))) ^
        6)))) := by
  let r : ℂ := Complex.exp (t / 5)
  have hr5 : r ^ 5 = Complex.exp t := by
    calc
      r ^ 5 = Complex.exp (5 * (t / 5)) := by
        simpa [r] using (Complex.exp_nat_mul (t / 5) 5).symm
      _ = Complex.exp t := by
        congr 1
        ring
  have h2 : Complex.exp (2 * t) = Complex.exp t ^ 2 := by
    simpa using Complex.exp_nat_mul t 2
  have h3 : Complex.exp (3 * t) = Complex.exp t ^ 3 := by
    simpa using Complex.exp_nat_mul t 3
  have h4 : Complex.exp (4 * t) = Complex.exp t ^ 4 := by
    simpa using Complex.exp_nat_mul t 4
  have h5 : Complex.exp (5 * t) = Complex.exp t ^ 5 := by
    simpa using Complex.exp_nat_mul t 5
  have h7 : Complex.exp (7 * t) = Complex.exp t ^ 7 := by
    simpa using Complex.exp_nat_mul t 7
  have h8 : Complex.exp (8 * t) = Complex.exp t ^ 8 := by
    simpa using Complex.exp_nat_mul t 8
  have h10 : Complex.exp (10 * t) = Complex.exp t ^ 10 := by
    simpa using Complex.exp_nat_mul t 10
  have h11 : Complex.exp (11 * t) = Complex.exp t ^ 11 := by
    simpa using Complex.exp_nat_mul t 11
  have h13 : Complex.exp (13 * t) = Complex.exp t ^ 13 := by
    simpa using Complex.exp_nat_mul t 13
  have h14 : Complex.exp (14 * t) = Complex.exp t ^ 14 := by
    simpa using Complex.exp_nat_mul t 14
  have hinv : Complex.exp (-t / 5) = r⁻¹ := by
    change Complex.exp (-t / 5) = (Complex.exp (t / 5))⁻¹
    rw [show -t / 5 = -(t / 5) by ring, Complex.exp_neg]
  have hdom : RNotes.PartI.Chapter01.Entry_1_2_2.sourceDomain l r := by
    change ‖l * r ^ 3‖ < 1
    have hp : ‖l * r ^ 3‖ ^ 5 < 1 := by
      rw [← norm_pow, show (l * r ^ 3) ^ 5 = l ^ 5 * (r ^ 5) ^ 3 by ring,
        hr5, ← h3]
      exact hl
    by_contra hn
    have hle : 1 ≤ ‖l * r ^ 3‖ := le_of_not_gt hn
    have hpow : (1 : ℝ) ^ 5 ≤ ‖l * r ^ 3‖ ^ 5 := by
      gcongr
    simp only [one_pow] at hpow
    exact (not_lt_of_ge hpow) hp
  have hreg : RNotes.PartI.Chapter01.Entry_1_2_2.regularLocus l r := by
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    simpa only [RNotes.PartI.Chapter01.Entry_1_2_2.A,
      hr5, entry1_2_2_p03_theta, neg_mul] using hden1
  have hP : ch1P l t = RNotes.PartI.Chapter01.Entry_1_2_2.P l r := by
    simp only [ch1P, RNotes.PartI.Chapter01.Entry_1_2_2.P,
      RNotes.PartI.Chapter01.Entry_1_2_2.NP,
      RNotes.PartI.Chapter01.Entry_1_2_2.A,
      hr5, h2, h5, h7, h8, h10, h13, entry1_2_2_p03_theta, neg_mul] <;> rfl
  have hQ : ch1Q l t = RNotes.PartI.Chapter01.Entry_1_2_2.Q l r := by
    simp only [ch1Q, RNotes.PartI.Chapter01.Entry_1_2_2.Q,
      RNotes.PartI.Chapter01.Entry_1_2_2.NQ,
      RNotes.PartI.Chapter01.Entry_1_2_2.A,
      hr5, h4, h5, h10, h11, h14, hinv, entry1_2_2_p03_theta, neg_mul] <;>
      simp only [div_eq_mul_inv, mul_comm]
  rw [hP, hQ]
  simpa only [RNotes.PartI.Chapter01.Entry_1_2_2.C,
    RNotes.PartI.Chapter01.Entry_1_2_2.A,
    hr5, entry1_2_2_p03_theta, neg_mul, mul_assoc] using
    RNotes.PartI.Chapter01.Entry_1_2_2.identity_123 l r hdom hreg
