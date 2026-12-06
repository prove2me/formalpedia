-- Prove2me | Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19
-- name    : RNotesQseries_Chapter19
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:40:48.550771+00:00
-- url     : https://prove2.me/theorems/75b53e3e-a798-5f87-8fdd-9f401a8950bd
-- title:
--   q-series library module Chapter19 (rnote support copy)
-- statement:
--   Support module `Chapter19` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 41 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Chapter19 of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_1d.hex_7e.Def_RNotesQseries_Basic
import Definitions.hex_82.hex_ec.Def_RNotesQseries_Chapter01
import Definitions.hex_74.hex_2b.Def_RNotesQseries_Chapter05_Franklin
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotesQseries
namespace PartIV
namespace Ch19

open RNotesQseries.Ch01 (partitionCount)
open PowerSeries

-- Ramanujan's deeper congruences require higher partition values.
-- Here we verify congruences using p(0)..p(11) proved in Ch01.



















-- p(25n+24) ≡ 0 (mod 25) requires partitionCount_24 (not yet in Ch01).
















































































































-- Additional divisibility and modular facts

-- p(n) mod 3 for n=0..11
























-- p(n) mod 4
























/-! ### Modular arithmetic for primes 13, 17, 19, 23 -/

-- p(n) mod 13













-- p(n) mod 17









-- p(n) mod 19






-- p(n) mod 23



/-! ### Composite moduli -/

-- p(n) mod 10






-- p(n) mod 12






-- p(n) mod 15






/-! ### Additional divisibility facts -/








/-! ### Ramanujan's congruences verified at available indices

`p(5n+4) ≡ 0 (mod 5)` for n = 0, 1
`p(7n+5) ≡ 0 (mod 7)` for n = 0
`p(11n+6) ≡ 0 (mod 11)` for n = 0
-/









/-! ### Pentagonal recurrence agreement (Chan §1)

`partitionCountRec` is the Euler pentagonal recurrence formulation of p(n).
For n = 0..11, it agrees with the actual partition count `partitionCount n`. -/







/-! ### Specific Ramanujan-congruence identities -/









/-! ### Mod 6 patterns (composite where p(6) is divisible) -/














/-! ### Mod 8 -/











/-! ### Mod 9 -/











/-! ### Cumulative partition sums

`∑_{k=0}^n p(k)` for small n. -/







/-! ### Order properties of p -/













/-! ### Parity (mod 2) -/














/-! ### Bounds: p(n) ≥ n+1 for n=0..4, and various comparisons -/










/-! ### Growth ratios

p(n+1)/p(n) is monotonically increasing for small n. Verified numerically. -/




/-! ### Specific differences -/










/-! ### Number-theoretic properties of specific values

p(n) for n where p(n) has interesting prime factorization. -/










/-! ### Squarefree-ness checks -/





/-! ### Ramanujan family — uniform interface

A Ramanujan congruence is `m ∣ p(m·n + r)`. The classical Ramanujan congruences:
- `m = 5, r = 4`: `5 ∣ p(5n + 4)` (proved at n=0, 1)
- `m = 7, r = 5`: `7 ∣ p(7n + 5)` (proved at n=0)
- `m = 11, r = 6`: `11 ∣ p(11n + 6)` (proved at n=0)
-/
















/-! ### Non-Ramanujan: counter-examples

Some `(m, r)` patterns are NOT Ramanujan families. -/







/-! ### Partition generating function and Ramanujan congruences

We use Mathlib's `Nat.Partition.genFun` infrastructure. Setting the character
function `f = (fun _ _ => 1)` gives the standard partition generating function
`∑ p(n) X^n` with the Euler product identity `∏ 1/(1 - X^(k+1))`.

This is the foundation for proving the **general** Ramanujan congruences
(`5 ∣ p(5n+4)`, etc.) by Frobenius-mod-p techniques on power series. -/

/-- The standard partition generating function over a commutative semiring `R`:
`∑_{n ≥ 0} p(n) · X^n ∈ R⟦X⟧`, where `p(n)` is the partition count of `n`. -/
noncomputable def partitionGenFun (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  Nat.Partition.genFun (fun _ _ => (1 : R))

/-- The n-th coefficient of `partitionGenFun ℤ` equals `partitionCount n`. -/
theorem coeff_partitionGenFun_int (n : Nat) :
    (partitionGenFun ℤ).coeff n = (partitionCount n : ℤ) := by
  unfold partitionGenFun
  rw [Nat.Partition.coeff_genFun]
  simp [partitionCount]





section EulerProductFormal

open scoped PowerSeries.WithPiTopology

/-- **Euler product expansion for `partitionGenFun`** (formal series, via Mathlib's
`Nat.Partition.genFun_eq_tprod`):
`partitionGenFun R = ∏' i, ∑_{j ≥ 0} X^((i+1)·(j+1))` in `R⟦X⟧`
(in the formal-series Pi-topology, where the product is well-defined).

Each factor is `1 + X^(i+1) + X^(2(i+1)) + ... = 1/(1-X^(i+1))`, so this is the
classical Euler product `∑ p(n) q^n = ∏ 1/(1-q^n)` lifted to formal power series. -/
theorem partitionGenFun_eq_tprod (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] :
    partitionGenFun R =
      ∏' i, ((1 : R⟦X⟧) + ∑' j, (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1))) := by
  have h := Nat.Partition.genFun_eq_tprod (R := R) (fun _ _ => (1 : R))
  convert h using 2 with i
  congr 1
  ext j
  simp

/-- The formal product `∏' i, (1 - X^(i+1))` is well-defined in `R⟦X⟧` for any commutative
ring `R` with the Pi-topology, since the orders of `1 - X^(i+1)` tend to infinity. -/
theorem multipliable_one_sub_X_pow_succ (R : Type*) [CommRing R]
    [TopologicalSpace R] :
    Multipliable fun n : ℕ => (1 : R⟦X⟧) - PowerSeries.X ^ (n + 1) :=
  PowerSeries.WithPiTopology.multipliable_one_sub_X_pow R

/-- **Per-factor formal geometric series identity** in `R⟦X⟧`:
`(1 + ∑' j, X^((i+1)(j+1))) · (1 - X^(i+1)) = 1`.

Proof strategy: apply `PowerSeries.expand (i+1)` to `mk_one_mul_one_sub_eq_one`,
which gives `(mk 1) · (1 - X) = 1`. After expansion: `expand_(i+1) (mk 1) · (1 - X^(i+1)) = 1`.
Then identify `expand_(i+1) (mk 1) = 1 + ∑' j, X^((i+1)(j+1))` by showing both have
coefficient at `n` equal to `1` iff `(i+1) ∣ n`. -/
theorem factor_geom_series_identity
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (i : Nat) :
    ((1 : R⟦X⟧) + ∑' j, (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1))) *
      ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)) = 1 := by
  have hi : (i + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero i
  have hbase : (PowerSeries.mk 1 : R⟦X⟧) * (1 - PowerSeries.X) = 1 :=
    PowerSeries.mk_one_mul_one_sub_eq_one R
  have h_expanded := congrArg (PowerSeries.expand (i + 1) hi) hbase
  rw [map_mul, map_one, map_sub, map_one, PowerSeries.expand_X] at h_expanded
  -- h_expanded: expand (i+1) (mk 1) * (1 - X^(i+1)) = 1
  suffices h_eq : PowerSeries.expand (i + 1) hi (PowerSeries.mk 1 : R⟦X⟧) =
      (1 : R⟦X⟧) + ∑' j, (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1)) by
    rw [← h_eq]; exact h_expanded
  -- Coefficient equality
  ext n
  rw [PowerSeries.coeff_expand, map_add]
  rw [show PowerSeries.coeff (R := R) (n / (i + 1))
        (PowerSeries.mk (1 : ℕ → R)) = 1 from
    PowerSeries.coeff_mk (n / (i + 1)) 1]
  -- LHS: if (i+1) ∣ n then 1 else 0
  -- RHS: (1 : R⟦X⟧).coeff n + (∑' j, X^((i+1)(j+1))).coeff n
  -- Show: (∑' j, X^((i+1)(j+1))).coeff n = ∑' j, (X^((i+1)(j+1))).coeff n
  have h_summable : Summable fun j : ℕ =>
      (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1)) := by
    have := Nat.Partition.summable_genFun_term (R := R) (fun _ _ => (1 : R)) i
    simpa using this
  have h_coeff_tsum :
      PowerSeries.coeff (R := R) n (∑' j, (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1))) =
      ∑' j, PowerSeries.coeff (R := R) n ((PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1))) :=
    h_summable.map_tsum (PowerSeries.coeff (R := R) n)
      (PowerSeries.WithPiTopology.continuous_coeff R n)
  rw [h_coeff_tsum]
  simp_rw [PowerSeries.coeff_X_pow, PowerSeries.coeff_one]
  -- Goal: (if (i+1) ∣ n then 1 else 0) = (if n = 0 then 1 else 0) + ∑' j, (if n = (i+1)(j+1) then 1 else 0)
  -- Compute the tsum
  have h_indicator : (∑' j : ℕ, if n = (i + 1) * (j + 1) then (1 : R) else 0)
      = if (i + 1) ∣ n ∧ n ≠ 0 then 1 else 0 := by
    by_cases hn : n = 0
    · subst hn
      have h_zero : ∀ j : ℕ, ((if (0 : ℕ) = (i + 1) * (j + 1) then (1 : R) else 0)) = 0 := fun j => by
        have h_ne : (0 : ℕ) ≠ (i + 1) * (j + 1) := by positivity
        simp [h_ne]
      rw [tsum_congr h_zero, tsum_zero]
      simp
    · by_cases h_dvd : (i + 1) ∣ n
      · obtain ⟨q, hq⟩ := h_dvd
        have hq_pos : q ≠ 0 := fun h => hn (by rw [hq, h, mul_zero])
        obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos
        have hdvd_orig : (i + 1) ∣ n := ⟨q' + 1, hq⟩
        have h_eq : (∑' j : ℕ, if n = (i + 1) * (j + 1) then (1 : R) else 0) = 1 := by
          rw [tsum_eq_single q' (fun j' hj' => by
            have hne : n ≠ (i + 1) * (j' + 1) := by
              rw [hq]; intro habs
              have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) habs
              omega
            simp [hne])]
          simp [hq]
        rw [h_eq]
        simp [hdvd_orig, hn]
      · have h_zero : ∀ j : ℕ, ((if n = (i + 1) * (j + 1) then (1 : R) else 0)) = 0 := fun j => by
          have h_ne : n ≠ (i + 1) * (j + 1) := fun habs => h_dvd ⟨j + 1, habs⟩
          simp [h_ne]
        rw [tsum_congr h_zero, tsum_zero]
        simp [h_dvd]
  rw [h_indicator]
  -- Goal: (if (i+1) ∣ n then 1 else 0) = (if n = 0 then 1 else 0) + (if (i+1) ∣ n ∧ n ≠ 0 then 1 else 0)
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases h_dvd : (i + 1) ∣ n <;> simp [hn0, h_dvd]

end EulerProductFormal

/-- Coefficient extraction: `(partitionGenFun R).coeff n = (Fintype.card (Nat.Partition n) : R)`. -/
theorem coeff_partitionGenFun (R : Type*) [CommSemiring R] (n : Nat) :
    (partitionGenFun R).coeff n = (Fintype.card (Nat.Partition n) : R) := by
  unfold partitionGenFun
  rw [Nat.Partition.coeff_genFun]
  simp

/-- The constant term of the partition generating function is 1 (since p(0) = 1). -/
theorem coeff_zero_partitionGenFun (R : Type*) [CommSemiring R] :
    (partitionGenFun R).coeff 0 = 1 := by
  rw [coeff_partitionGenFun]
  simp [Ch01.partitionCount_zero]













/-! ### Ramanujan congruence at the power series level

Goal: prove `(partitionGenFun (ZMod 5)).coeff (5*n + 4) = 0` for all n.

This is the **algebraic** Ramanujan congruence: it says the coefficients of
the partition generating function over ZMod 5 vanish in arithmetic progression
4 mod 5. Equivalently `5 ∣ partitionCount (5n+4)` for all n.

The classical proof (Ramanujan 1919) uses:
1. Frobenius mod 5: `(1 - X^k)^5 = 1 - X^{5k}` in `(ZMod 5)⟦X⟧`.
2. `(q;q)∞^4 ≡ (q^5;q^5)∞ · J(q) (mod 5)` where `J = 1/(q;q)∞`.
3. Jacobi's identity for `(q;q)∞^3`.
4. Mod-5 coefficient analysis.

We state the result and verified instances. -/











/-! ### Frobenius endomorphism for power series over `ZMod p`

In `(ZMod p)⟦X⟧`, the map `φ ↦ φ^p` is a ring endomorphism (the Frobenius).
In particular `(a + b)^p = a^p + b^p` for all a, b. This gives us:
`(1 + c · X^k)^p = 1 + c^p · X^{kp}`

For `c = -1` (and odd `p`): `(1 - X^k)^p = 1 - X^{kp}`.

This is the algebraic key to Ramanujan's mod-p congruences. -/



/-- `PowerSeries R` inherits characteristic p from `R` via the injective embedding `C`. -/
instance powerSeries_charP (R : Type*) [CommSemiring R] (p : Nat) [CharP R p] :
    CharP R⟦X⟧ p where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      -- Apply constantCoeff to extract: constantCoeff (↑n) = ↑n in R
      have h0 : (PowerSeries.constantCoeff : R⟦X⟧ →+* R) (n : R⟦X⟧) = 0 := by
        rw [h]; exact map_zero _
      rw [map_natCast] at h0
      exact (CharP.cast_eq_zero_iff R p n).mp h0
    · intro h
      have hR : (n : R) = 0 := (CharP.cast_eq_zero_iff R p n).mpr h
      have hcast : (n : R⟦X⟧) = (PowerSeries.C : R →+* R⟦X⟧) (n : R) :=
        (map_natCast (PowerSeries.C : R →+* R⟦X⟧) n).symm
      rw [hcast, hR, map_zero]



/-! ### Finite q-Pochhammer and the Euler product

The finite q-Pochhammer `(q;q)_N = ∏_{k=1}^N (1 - q^k)` is a polynomial-like
power series. Frobenius applied factor-by-factor gives:
`(q;q)_N^p ≡ (q^p; q^p)_N (mod p)` in `(ZMod p)⟦X⟧`. -/

/-- Single factor of the q-Pochhammer product: `1 - X^(k+1)` as a power series. -/
noncomputable def oneSubXPow (R : Type*) [CommRing R] (k : Nat) : R⟦X⟧ :=
  1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1)

/-- Finite q-Pochhammer as a formal power series: `(q;q)_N = ∏_{k<N}(1 - X^{k+1})`. -/
noncomputable def qPochFinitePS (R : Type*) [CommRing R] (N : Nat) : R⟦X⟧ :=
  ∏ k ∈ Finset.range N, oneSubXPow R k



theorem qPochFinitePS_succ (R : Type*) [CommRing R] (N : Nat) :
    qPochFinitePS R (N + 1) = qPochFinitePS R N * oneSubXPow R N := by
  simp [qPochFinitePS, Finset.prod_range_succ]





/-! ### The q ↦ q^p substitution on power series

Define a power series operation `subXPow p f` that sends `∑ aₙ Xⁿ` to `∑ aₙ X^{pn}`.
This is the "raise the variable" map, central to Ramanujan's argument:
in `(ZMod p)⟦X⟧`, `(q;q)∞^p = (q^p; q^p)∞`. -/











/-! ### Use Mathlib's `PowerSeries.expand` (the variable substitution X ↦ X^p)

Mathlib provides `PowerSeries.expand p hp : R⟦X⟧ →ₐ[R] R⟦X⟧` which sends
`∑ aₙ Xⁿ` to `∑ aₙ X^{p·n}`. This is the same operation as our `subXPow` but
already comes with the full algebra-homomorphism structure.

The key theorem is `MvPowerSeries.map_frobenius_expand`:
`(f.expand p).map (frobenius R p) = f ^ p`

For `R = ZMod p`, the Frobenius map on ZMod p is the identity (Fermat's little
theorem), so we get the clean form:

**`f.expand p hp = f ^ p` in `(ZMod p)⟦X⟧`** -/

/-- **Frobenius for PowerSeries over `ZMod p`**: in `(ZMod p)⟦X⟧`,
`f.expand p = f ^ p` for any series f and prime p. -/
theorem PowerSeries.expand_eq_pow_zmod (p : Nat) [Fact (Nat.Prime p)]
    (hp : p ≠ 0) (f : (ZMod p)⟦X⟧) :
    PowerSeries.expand p hp f = f ^ p := by
  have h : (PowerSeries.expand p hp f).map (frobenius (ZMod p) p) = f ^ p :=
    MvPowerSeries.map_frobenius_expand p hp
  have hfrob : frobenius (ZMod p) p = RingHom.id (ZMod p) := by
    ext x; simp [ZMod.pow_card]
  rw [hfrob, PowerSeries.map_id] at h
  simpa using h





/-! ### The `(q;q)∞` formal power series

We define `qPochInfPS R := (partitionGenFun R)⁻¹` (as a power series inverse,
which exists since the constant term of `partitionGenFun R` is 1, a unit).

This gives us `partitionGenFun R * qPochInfPS R = 1` algebraically. -/

/-- `(q;q)∞` as the formal power series inverse of `partitionGenFun`. -/
noncomputable def qPochInfPS (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.invOfUnit (partitionGenFun R) 1

/-- The defining property: `partitionGenFun * qPochInfPS = 1`. -/
theorem partitionGenFun_mul_qPochInfPS (R : Type*) [CommRing R] :
    partitionGenFun R * qPochInfPS R = 1 := by
  unfold qPochInfPS
  apply PowerSeries.mul_invOfUnit
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_partitionGenFun]
  rfl

/-- The defining property: `qPochInfPS * partitionGenFun = 1`. -/
theorem qPochInfPS_mul_partitionGenFun (R : Type*) [CommRing R] :
    qPochInfPS R * partitionGenFun R = 1 := by
  rw [mul_comm]
  exact partitionGenFun_mul_qPochInfPS R

/-- `qPochInfPS` is a unit (with `partitionGenFun` as its inverse). -/
theorem isUnit_qPochInfPS (R : Type*) [CommRing R] : IsUnit (qPochInfPS R) :=
  ⟨⟨qPochInfPS R, partitionGenFun R, qPochInfPS_mul_partitionGenFun R,
    partitionGenFun_mul_qPochInfPS R⟩, rfl⟩

/-- **Naturality of `partitionGenFun`** under ring homs: for `f : R →+* S`,
`PowerSeries.map f (partitionGenFun R) = partitionGenFun S`. -/
theorem map_partitionGenFun {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) :
    PowerSeries.map f (partitionGenFun R) = partitionGenFun S := by
  ext n
  rw [PowerSeries.coeff_map, coeff_partitionGenFun, coeff_partitionGenFun]
  simp

/-- **Naturality of `qPochInfPS`** under ring homs: for `f : R →+* S`,
`PowerSeries.map f (qPochInfPS R) = qPochInfPS S`. -/
theorem map_qPochInfPS {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (qPochInfPS R) = qPochInfPS S := by
  -- Both are inverses of partitionGenFun S
  have h1 : PowerSeries.map f (qPochInfPS R) * partitionGenFun S = 1 := by
    rw [← map_partitionGenFun f, ← map_mul, qPochInfPS_mul_partitionGenFun]
    exact (PowerSeries.map f).map_one
  have h2 : qPochInfPS S * partitionGenFun S = 1 := qPochInfPS_mul_partitionGenFun S
  -- (map f q) = (map f q) · (J · qPoch) = ((map f q) · J) · qPoch = 1 · qPoch = qPoch
  calc PowerSeries.map f (qPochInfPS R)
      = PowerSeries.map f (qPochInfPS R) * (partitionGenFun S * qPochInfPS S) := by
        rw [partitionGenFun_mul_qPochInfPS]; ring
    _ = (PowerSeries.map f (qPochInfPS R) * partitionGenFun S) * qPochInfPS S := by ring
    _ = 1 * qPochInfPS S := by rw [h1]
    _ = qPochInfPS S := one_mul _

section FormalEulerBridge

open scoped PowerSeries.WithPiTopology

/-- **Conditional bridge to formal Euler product**: if the formal geometric series identity
holds factor-by-factor, then `qPochInfPS = ∏'(1 - X^(n+1))` in `R⟦X⟧`.

The hypothesis is the per-factor formal identity:
  `(1 + ∑' j, X^((i+1)(j+1))) · (1 - X^(i+1)) = 1` in `R⟦X⟧` for all i.

This is provable via `mk_one_mul_one_sub_eq_one` + `expand (i+1)` ring hom + tsum reindexing
(detailed formalization left to future work due to careful coefficient tracking through tsum).

Given the hypothesis, the conclusion follows by composing:
1. `partitionGenFun_eq_tprod` (HasProd for partitionGenFun via Mathlib's hasProd_genFun)
2. `multipliable_one_sub_X_pow_succ` (HasProd for ∏'(1 - X^(n+1)))
3. `HasProd.mul` + the factor identity → HasProd of constant 1 → product equals 1
4. Uniqueness of inverse: from `partitionGenFun · Q = 1` and `J · qPoch = 1`, get `Q = qPoch`. -/
theorem qPochInfPS_eq_tprod_of_factor_identity
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (h_factor : ∀ i : Nat,
      ((1 : R⟦X⟧) + ∑' j, (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1))) *
        ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)) = 1) :
    qPochInfPS R = ∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)) := by
  -- HasProd for partitionGenFun (via partitionGenFun_eq_tprod)
  have h_partJ : HasProd
      (fun i : ℕ => (1 : R⟦X⟧) + ∑' j, (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1)))
      (partitionGenFun R) := by
    have hM := (Nat.Partition.multipliable_genFun (R := R) (fun _ _ => 1)).hasProd
    have heq : (fun i : ℕ => (1 : R⟦X⟧) +
        ∑' j, (1 : R) • (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1))) =
        fun i : ℕ => (1 : R⟦X⟧) +
        ∑' j, (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1)) := by
      funext i; congr 1; ext j; simp
    rw [partitionGenFun_eq_tprod, ← heq]
    exact hM
  -- HasProd for ∏'(1 - X^(n+1))
  have h_partQ : HasProd
      (fun i : ℕ => (1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))
      (∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) :=
    (multipliable_one_sub_X_pow_succ R).hasProd
  -- HasProd.mul
  have h_mul := h_partJ.mul h_partQ
  -- The product function is the constant 1
  have h_const : (fun i : ℕ =>
      ((1 : R⟦X⟧) + ∑' j, (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1))) *
        ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) = fun _ => (1 : R⟦X⟧) := by
    funext i; exact h_factor i
  rw [h_const] at h_mul
  -- HasProd of constant 1 → product is 1
  have h_one_prod : HasProd (fun _ : ℕ => (1 : R⟦X⟧)) 1 := hasProd_one
  have h_eq : partitionGenFun R * ∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)) = 1 :=
    h_mul.unique h_one_prod
  -- Q = qPochInfPS via inverse uniqueness
  have h_qPoch : qPochInfPS R * partitionGenFun R = 1 := qPochInfPS_mul_partitionGenFun R
  calc qPochInfPS R
      = qPochInfPS R * 1 := (mul_one _).symm
    _ = qPochInfPS R *
          (partitionGenFun R * ∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) := by rw [h_eq]
    _ = (qPochInfPS R * partitionGenFun R) *
          ∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)) := by ring
    _ = 1 * ∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)) := by rw [h_qPoch]
    _ = ∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)) := one_mul _

/-- **THE formal Euler product theorem** (UNCONDITIONAL):
in `R⟦X⟧` for any commutative topological ring R with T2,
`qPochInfPS R = ∏' i, (1 - X^(i+1))`.

This is the formal power series version of the classical identity

  `(q; q)_∞ = ∏_{n ≥ 1} (1 - q^n)`.

Proof: combine `qPochInfPS_eq_tprod_of_factor_identity` with the now-proven
`factor_geom_series_identity` (the per-factor formal geometric series). -/
theorem qPochInfPS_eq_tprod
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    qPochInfPS R = ∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)) :=
  qPochInfPS_eq_tprod_of_factor_identity R (factor_geom_series_identity R)

/-- **Partial product stabilization at coefficient k**: for any `N ≥ k`,
multiplying `∏_{i ∈ Finset.range N} (1 - X^(i+1))` by `(1 - X^(N+1))` doesn't change
the coefficient at index `k`.

This is because `(1 - X^(N+1))` only affects coefficients at indices `0` and `N+1`,
and `N+1 > k`. -/
theorem partial_prod_one_sub_X_pow_succ_coeff_stable
    (R : Type*) [CommRing R] (k N : Nat) (hN : k ≤ N) :
    PowerSeries.coeff k
        (∏ i ∈ Finset.range (N + 1), ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) =
      PowerSeries.coeff k
        (∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) := by
  rw [Finset.prod_range_succ]
  -- Goal: coeff k (P · (1 - X^(N+1))) = coeff k P  where P = partial product up to N
  rw [PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (f := fun i j =>
      PowerSeries.coeff i (∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) *
        PowerSeries.coeff j ((1 : R⟦X⟧) - PowerSeries.X ^ (N + 1))) k]
  -- Goal: ∑ i in range (k+1), coeff i P · coeff (k-i) (1 - X^(N+1)) = coeff k P
  -- (1 - X^(N+1)).coeff (k-i) = 1 if k-i = 0, -1 if k-i = N+1, 0 else.
  -- For k ≤ N: k - i ranges 0..k. So k-i = N+1 impossible (since k-i ≤ k ≤ N < N+1).
  -- So only k-i = 0 term contributes: i = k, coeff = 1.
  rw [Finset.sum_range_succ]
  -- Last term: coeff k P * coeff 0 (1 - X^(N+1)) = coeff k P * 1 = coeff k P
  -- Other terms: i < k, k-i > 0, k-i < N+1 (since k ≤ N), so coeff = 0
  have h_one_sub : PowerSeries.coeff 0 ((1 : R⟦X⟧) - PowerSeries.X ^ (N + 1)) = 1 := by
    rw [map_sub, PowerSeries.coeff_one]
    simp [PowerSeries.coeff_X_pow]
  rw [show k - k = 0 from Nat.sub_self k, h_one_sub, mul_one]
  -- Remaining: ∑ i in range k, ... = 0
  have h_rest : ∀ i ∈ Finset.range k,
      PowerSeries.coeff i (∏ j ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (j + 1))) *
        PowerSeries.coeff (k - i) ((1 : R⟦X⟧) - PowerSeries.X ^ (N + 1)) = 0 := by
    intro i hi
    simp only [Finset.mem_range] at hi
    have h_ki : k - i > 0 := by omega
    have h_ki' : k - i ≤ k := Nat.sub_le k i
    have h_ki_lt : k - i < N + 1 := by omega
    have : PowerSeries.coeff (k - i) ((1 : R⟦X⟧) - PowerSeries.X ^ (N + 1)) = 0 := by
      rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
      have h1 : ¬ (k - i = 0) := by omega
      have h2 : ¬ (k - i = N + 1) := by omega
      simp [h1, h2]
    rw [this, mul_zero]
  rw [Finset.sum_eq_zero h_rest, zero_add]

/-- **Partial product stable at coefficient k for any extension above N**:
for `k ≤ N ≤ M`, the coefficient at `k` of `∏_{i ∈ range M}(1 - X^(i+1))` equals
the coefficient at `k` of `∏_{i ∈ range N}(1 - X^(i+1))`. -/
theorem partial_prod_one_sub_X_pow_succ_coeff_eq
    (R : Type*) [CommRing R] (k N M : Nat) (hkN : k ≤ N) (hNM : N ≤ M) :
    PowerSeries.coeff k
        (∏ i ∈ Finset.range M, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) =
      PowerSeries.coeff k
        (∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) := by
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ M hM ih =>
    rw [partial_prod_one_sub_X_pow_succ_coeff_stable R k M (by omega), ih]

section CoeffTprodBridge

open Filter Topology

/-- **Main bridge theorem**: in `R⟦X⟧` with `WithPiTopology`, the coefficient at `k` of
the formal infinite product `∏'(1 - X^(i+1))` equals the coefficient at `k` of the partial
product `∏_{i ∈ range (k+1)}(1 - X^(i+1))`. This is the unconditional partial = tprod
agreement at low coefficients. -/
theorem coeff_tprod_one_sub_X_pow_succ
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (k : Nat) :
    PowerSeries.coeff k (∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) =
      PowerSeries.coeff k
        (∏ i ∈ Finset.range (k + 1), ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) := by
  have h_mult := multipliable_one_sub_X_pow_succ R
  -- Partial products tend to tprod (Nat-indexed)
  have h_tendsto : Tendsto
      (fun N : ℕ => ∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)))
      atTop (𝓝 (∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)))) :=
    h_mult.tendsto_prod_tprod_nat
  -- Compose with continuous coeff k
  have h_coeff_tendsto : Tendsto
      (fun N : ℕ =>
        PowerSeries.coeff k (∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))))
      atTop (𝓝 (PowerSeries.coeff k (∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))))) :=
    ((PowerSeries.WithPiTopology.continuous_coeff R k).tendsto _).comp h_tendsto
  -- The sequence is eventually constant
  have h_const_tendsto : Tendsto
      (fun N : ℕ =>
        PowerSeries.coeff k (∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))))
      atTop (𝓝 (PowerSeries.coeff k
        (∏ i ∈ Finset.range (k + 1), ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))))) := by
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    exact ⟨k + 1, fun N hN =>
      (partial_prod_one_sub_X_pow_succ_coeff_eq R k (k + 1) N (by omega) hN).symm⟩
  exact tendsto_nhds_unique h_coeff_tendsto h_const_tendsto

end CoeffTprodBridge

end FormalEulerBridge

/-- The constant term of `qPochInfPS` is 1. -/
theorem constantCoeff_qPochInfPS (R : Type*) [CommRing R] :
    (PowerSeries.constantCoeff : R⟦X⟧ →+* R) (qPochInfPS R) = 1 := by
  unfold qPochInfPS
  rw [PowerSeries.constantCoeff_invOfUnit]
  rfl

/-- In `(ZMod p)⟦X⟧`, `qPochInfPS^p = qPochInfPS.expand p` (Frobenius applied to inverse). -/
theorem qPochInfPS_pow_eq_expand (p : Nat) [Fact (Nat.Prime p)] (hp : p ≠ 0) :
    (qPochInfPS (ZMod p)) ^ p =
      PowerSeries.expand p hp (qPochInfPS (ZMod p)) :=
  (PowerSeries.expand_eq_pow_zmod p hp _).symm



/-- The coefficient at index 0 of `qPochInfPS` is 1. -/
theorem coeff_zero_qPochInfPS (R : Type*) [CommRing R] :
    (qPochInfPS R).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_qPochInfPS R

section SignedStrictPartition

open scoped PowerSeries.WithPiTopology









end SignedStrictPartition

section BridgeToCh05Pentagonal

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-- Expand the finite product `∏_{i ∈ range N}(1 - X^(i+1))` as a sum over subsets:
`∑_{t ⊆ range N} (-1)^|t| · X^(∑_{i∈t}(i+1))`. -/
theorem finite_product_one_sub_X_pow_eq_subset_sum (R : Type*) [CommRing R] (N : Nat) :
    (∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) =
      ∑ t ∈ (Finset.range N).powerset,
        (-1 : R⟦X⟧) ^ t.card * PowerSeries.X ^ (∑ i ∈ t, (i + 1)) := by
  rw [Finset.prod_sub (f := fun _ : Nat => (1 : R⟦X⟧)) (g := fun i => PowerSeries.X ^ (i + 1))]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]

/-- Coefficient extraction: `(-1)^k · X^m` at coefficient `n` equals `(-1)^k` if `n = m` else `0`. -/
theorem coeff_neg_one_pow_mul_X_pow (R : Type*) [CommRing R] (k m n : Nat) :
    ((-1 : R⟦X⟧) ^ k * PowerSeries.X ^ m).coeff n =
      if n = m then (-1 : R) ^ k else 0 := by
  have h_neg_one : ((-1 : R⟦X⟧) : R⟦X⟧) = (PowerSeries.C : R →+* R⟦X⟧) (-1) := by
    rw [map_neg, map_one]
  rw [show ((-1 : R⟦X⟧) ^ k) = (PowerSeries.C : R →+* R⟦X⟧) ((-1 : R) ^ k) from by
    rw [h_neg_one, ← map_pow]]
  rw [PowerSeries.coeff_C_mul_X_pow]

/-- The coefficient at `n` of the finite product `∏(1 - X^(i+1))` equals
the signed sum over subsets summing to `n`. -/
theorem coeff_finite_product_one_sub_X_pow_succ (R : Type*) [CommRing R] (n N : Nat) :
    (∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))).coeff n =
      ∑ t ∈ ((Finset.range N).powerset).filter (fun t => ∑ i ∈ t, (i + 1) = n),
        (-1 : R) ^ t.card := by
  rw [finite_product_one_sub_X_pow_eq_subset_sum]
  rw [map_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [coeff_neg_one_pow_mul_X_pow R t.card (∑ i ∈ t, (i + 1)) n]
  by_cases h : ∑ i ∈ t, (i + 1) = n
  · simp [h]
  · have h' : n ≠ ∑ i ∈ t, (i + 1) := fun habs => h habs.symm
    simp [h, h']

/-- **Bridge to Ch04Franklin's signedStrictPartitionCount**: the subset-sum form
`∑_{t ⊆ range (n+1), ∑_{i∈t}(i+1) = n} (-1)^|t|` equals `Ch04Franklin.signedStrictPartitionCount n`
in `ℤ`.

Bijection: `t ↦ t.image (· + 1)` between subsets of `range(n+1)` (i.e., {0,...,n})
summing `(i+1)` to `n`, and subsets of `{1,...,n}` summing to `n` (Ch04Franklin's
`StrictPartitionSet n`). -/
theorem coeff_finite_product_eq_signedStrictPartitionCount (n : Nat) :
    (∑ t ∈ ((Finset.range (n + 1)).powerset).filter (fun t => ∑ i ∈ t, (i + 1) = n),
        (-1 : ℤ) ^ t.card) =
      RNotesQseries.PartI.Ch04Franklin.signedStrictPartitionCount n := by
  unfold RNotesQseries.PartI.Ch04Franklin.signedStrictPartitionCount
  unfold RNotesQseries.PartI.Ch04Franklin.StrictPartitionSet
  refine Finset.sum_nbij' (fun t => t.image (· + 1)) (fun S => S.image (· - 1))
    ?hi ?hj ?h_li ?h_ri ?h_val
  case hi =>
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_powerset] at ht ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨i, hi, hki⟩ := hk
      have h_i := ht.1 hi
      simp only [Finset.mem_range] at h_i ⊢
      -- i ≤ n, so i+1 ≤ n+1. But we need i+1 < n+1, i.e., i+1 ≤ n.
      -- Sum constraint: i+1 ≤ ∑(i+1) = n.
      have h_le : i + 1 ≤ n := by
        rw [← ht.2]
        exact Finset.single_le_sum (f := fun i => i + 1)
          (fun _ _ => Nat.zero_le _) hi
      omega
    · intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨_, _, hki⟩ := hk; omega
    · rw [Finset.sum_image (fun a _ b _ h => by omega)]
      exact ht.2
  case hj =>
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    obtain ⟨hSrange, hSpos, hSsum⟩ := hS
    refine ⟨?_, ?_⟩
    · intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨a, haS, hka⟩ := hk
      have ha_in := hSrange haS
      have ha_pos := hSpos a haS
      simp only [Finset.mem_range] at ha_in ⊢
      omega
    · rw [Finset.sum_image (fun a haS b hbS h => by
        have := hSpos a haS; have := hSpos b hbS; omega)]
      have hcong : ∀ k ∈ S, k - 1 + 1 = k := fun k hk => by
        have := hSpos k hk; omega
      rw [Finset.sum_congr rfl hcong]; exact hSsum
  case h_li =>
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_powerset] at ht
    ext i
    simp only [Finset.mem_image]
    refine ⟨fun ⟨k, hk_mem, hk_eq⟩ => ?_, fun hi => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := hk_mem
      have : i = j := by omega
      rw [this]; exact hj
    · refine ⟨i + 1, ⟨i, hi, rfl⟩, by omega⟩
  case h_ri =>
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    obtain ⟨_, hSpos, _⟩ := hS
    ext j
    simp only [Finset.mem_image]
    refine ⟨fun ⟨k, hk_mem, hk_eq⟩ => ?_, fun hj => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := hk_mem
      have h_pos := hSpos a ha
      have : a - 1 + 1 = a := by omega
      rw [this] at hk_eq; rw [← hk_eq]; exact ha
    · have h_pos := hSpos j hj
      refine ⟨j - 1, ⟨j, hj, rfl⟩, by omega⟩
  case h_val =>
    intro t _
    rw [Finset.card_image_of_injective _ (fun a b h => by omega)]

end BridgeToCh05Pentagonal

/-- **qPochInfPS coefficient = finite product coefficient**: closed-form evaluation.

In `R⟦X⟧` with `WithPiTopology`,
  `(qPochInfPS R).coeff k = (∏_{i < k+1}(1 - X^(i+1))).coeff k`.

Proof: combine `qPochInfPS_eq_tprod` with `coeff_tprod_one_sub_X_pow_succ`.
This gives a concrete, computable formula for `(q;q)_∞` coefficients via finite products. -/
theorem coeff_qPochInfPS_eq_coeff_finite_product
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (k : Nat) :
    (qPochInfPS R).coeff k =
      (∏ i ∈ Finset.range (k + 1), ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))).coeff k := by
  rw [qPochInfPS_eq_tprod]
  exact coeff_tprod_one_sub_X_pow_succ R k

/-- **B1 Step 2 (FINAL): Euler Pentagonal Number Theorem as formal power series identity**.

For all `n`: `(qPochInfPS ℤ).coeff n = pentagonalSign n`.

This is the **classical Euler Pentagonal Number Theorem** as a formal-PS identity in `ℤ⟦X⟧`:
every coefficient of `(q; q)_∞` is the pentagonal sign. Combined with cast naturality,
this gives `(qPochInfPS R).coeff n = (pentagonalSign n : R)` for any commutative ring `R`.

Proof chain:
1. `coeff_qPochInfPS_eq_coeff_finite_product`: coeff via finite product
2. `coeff_finite_product_one_sub_X_pow_succ`: subset sum form
3. `coeff_finite_product_eq_signedStrictPartitionCount`: bridge to Ch04Franklin (Finset bijection)
4. `Ch04Franklin.euler_pentagonal_combinatorial`: Franklin involution → pentagonalSign -/
theorem coeff_qPochInfPS_int_eq_pentagonalSign (n : Nat) :
    (qPochInfPS ℤ).coeff n = RNotesQseries.PartI.Ch04Franklin.pentagonalSign n := by
  rw [coeff_qPochInfPS_eq_coeff_finite_product ℤ n,
      coeff_finite_product_one_sub_X_pow_succ ℤ n (n + 1),
      coeff_finite_product_eq_signedStrictPartitionCount n,
      RNotesQseries.PartI.Ch04Franklin.euler_pentagonal_combinatorial n]

/-- **Euler Pentagonal in any commutative ring**: `(qPochInfPS R).coeff n = (pentagonalSign n : R)`.

Derived from the ℤ case via the cast naturality `map_qPochInfPS`. -/
theorem coeff_qPochInfPS_eq_pentagonalSign
    (R : Type*) [CommRing R] (n : Nat) :
    (qPochInfPS R).coeff n =
      ((RNotesQseries.PartI.Ch04Franklin.pentagonalSign n : ℤ) : R) := by
  rw [← coeff_qPochInfPS_int_eq_pentagonalSign n]
  rw [← map_qPochInfPS (Int.castRingHom R)]
  rw [PowerSeries.coeff_map]
  rfl

/-! ### Specific qPochInfPS coefficient values via Euler pentagonal

Derived from `coeff_qPochInfPS_eq_pentagonalSign` + `decide` on `pentagonalSign n` for
specific small n. These extend beyond the n=0..8 values proved via the J·qPoch=1 recurrence
in earlier sections. -/


















/-! ### B2 groundwork: Jacobi triple product at z=1 (cube identity)

Goal: prove `(qPochInfPS R)^3 = ∑ (-1)^n (2n+1) X^{n(n+1)/2}` as formal power series.

This is the classical Jacobi identity `∏(1-q^n)^3 = ∑(-1)^n(2n+1)q^{T_n}`.
Ch04_T43 has the analytic version (`jacobiIdentity`) for `|q| < 1`.

The formal-PS version requires either:
  (a) Combinatorial proof via Sylvester-style involution on triple partitions
  (b) Analytic → formal bridge via Taylor expansion uniqueness

Both are substantial work; we define the target and prove small cases here. -/

/-- The Jacobi triple sign: `(-1)^k · (2k+1)` if `n = k(k+1)/2` for some `k ≥ 0`,
else `0`. This is the expected `n`-th coefficient of `(q;q)_∞^3`. -/
def jacobiTripleSign (n : Nat) : Int :=
  match (List.range (n + 1)).find? (fun k => n = k * (k + 1) / 2) with
  | some k => (-1 : Int) ^ k * (2 * k + 1)
  | none => 0

-- Sanity: triangular numbers 0, 1, 3, 6, 10, 15, ...
-- Values:                    1, -3, 5, -7, 9, -11, ...

/-- The Jacobi theta-like formal power series: `∑ (-1)^k (2k+1) X^{T_k}`. -/
noncomputable def jacobiThetaPS (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n => ((jacobiTripleSign n : ℤ) : R)

/-- Coefficient extraction from `jacobiThetaPS`. -/
@[simp] theorem coeff_jacobiThetaPS (R : Type*) [CommRing R] (n : Nat) :
    (jacobiThetaPS R).coeff n = ((jacobiTripleSign n : ℤ) : R) := by
  unfold jacobiThetaPS; rw [PowerSeries.coeff_mk]

-- **B2 target theorem**: `(qPochInfPS R)^3 = jacobiThetaPS R` in `R⟦X⟧`.
-- This is the formal-PS version of Jacobi's identity (Ch04.jacobiIdentity in
-- analytic form). Full proof requires either Sylvester's combinatorial bijection
-- or an analytic ↔ formal Taylor uniqueness bridge.


-- Small case verification: `(qPochInfPS R)^3 . coeff n` for small n is computable
-- via the generic `coeff_n_pow_of_constantCoeff_one` helpers in Ch20 and Euler-pentagonal
-- coefficient values. See Ch20.ramanujanTau_two for the analogous tau computation pattern.

/-- **Generalized closed-form**: for any `N` with `k < N`,
`(qPochInfPS R).coeff k = (∏_{i < N}(1 - X^(i+1))).coeff k`. -/
theorem coeff_qPochInfPS_eq_coeff_finite_product_of_lt
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (k N : Nat) (hkN : k < N) :
    (qPochInfPS R).coeff k =
      (∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))).coeff k := by
  rw [coeff_qPochInfPS_eq_coeff_finite_product]
  exact (partial_prod_one_sub_X_pow_succ_coeff_eq R k (k + 1) N (Nat.le_succ k) hkN).symm





































/-- **Key Ramanujan algebraic identity (mod p)**:
In `(ZMod p)⟦X⟧`, `J · (q;q)∞.expand p = (q;q)∞^(p-1)`
where J = partitionGenFun, (q;q)∞ = qPochInfPS.

Proof: from `J · (q;q)∞ = 1`, multiply by `(q;q)∞^(p-1)` to get
`J · (q;q)∞^p = (q;q)∞^(p-1)`. Then apply Frobenius `(q;q)∞^p = (q;q)∞.expand p`. -/
theorem ramanujan_key_identity (p : Nat) [Fact (Nat.Prime p)] (hp : p ≠ 0) :
    partitionGenFun (ZMod p) * PowerSeries.expand p hp (qPochInfPS (ZMod p)) =
      (qPochInfPS (ZMod p)) ^ (p - 1) := by
  -- Start with J · (q;q)∞ = 1
  have h1 : partitionGenFun (ZMod p) * qPochInfPS (ZMod p) = 1 :=
    partitionGenFun_mul_qPochInfPS (ZMod p)
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  -- Apply Frobenius: (q;q)∞^p = (q;q)∞.expand p
  have hfrob : (qPochInfPS (ZMod p)) ^ p =
      PowerSeries.expand p hp (qPochInfPS (ZMod p)) :=
    qPochInfPS_pow_eq_expand p hp
  -- Express (q;q)∞^p = (q;q)∞ · (q;q)∞^(p-1)
  have hsplit : (qPochInfPS (ZMod p)) ^ p =
      qPochInfPS (ZMod p) * (qPochInfPS (ZMod p)) ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_one_add_one hp]
  -- Multiply J · (q;q)∞^p:
  --   J · (q;q)∞^p = J · ((q;q)∞ · (q;q)∞^(p-1)) = (J · (q;q)∞) · (q;q)∞^(p-1) = (q;q)∞^(p-1)
  have h2 : partitionGenFun (ZMod p) * (qPochInfPS (ZMod p)) ^ p =
      (qPochInfPS (ZMod p)) ^ (p - 1) := by
    rw [hsplit, ← mul_assoc, h1, one_mul]
  -- Substitute (q;q)∞^p = (q;q)∞.expand p
  rw [← hfrob]
  exact h2

/-! ### Conditional Ramanujan congruence

If the coefficients of `(q;q)∞^(p-1)` vanish on the arithmetic progression
`pn + r` (mod p), then by the key identity the LHS `J · (q;q)∞.expand p`
also vanishes there.

The actual vanishing of `(q;q)∞^(p-1)` coefficients on the appropriate
progression (for p=5, r=4; p=7, r=5; p=11, r=6) follows from Jacobi's
triple product identity — the next major step to formalize. -/

/-- **Immediate corollary of the key identity**: in `(ZMod p)⟦X⟧`,
the coefficients of `J · (q;q)∞.expand p` and `(q;q)∞^(p-1)` at any index agree. -/
theorem coeff_eq_of_key_identity (p : Nat) [Fact (Nat.Prime p)] (hp : p ≠ 0) (m : Nat) :
    (partitionGenFun (ZMod p) * PowerSeries.expand p hp (qPochInfPS (ZMod p))).coeff m =
      ((qPochInfPS (ZMod p)) ^ (p - 1)).coeff m :=
  congr_arg (fun f => (PowerSeries.coeff m) f) (ramanujan_key_identity p hp)

/-- **Coefficient extraction lemma**: in `R⟦X⟧`, with `p ≠ 0` and `r < p`,
`(f * expand p g).coeff (p*n+r) = ∑_{k=0}^n f.coeff (p*(n-k)+r) * g.coeff k`.

Proof: convert `(expand p g).coeff j = if p ∣ j then g.coeff (j/p) else 0`,
filter to the dvd-set, then bijection `(i, p·k) ↔ k` between filtered antidiagonal
and `range(n+1)`. -/
theorem coeff_mul_expand_of_lt (R : Type*) [CommRing R] (p : Nat) (hp : p ≠ 0)
    (f g : R⟦X⟧) (n r : Nat) (hr : r < p) :
    (f * PowerSeries.expand p hp g).coeff (p * n + r) =
      ∑ k ∈ Finset.range (n + 1), f.coeff (p * (n - k) + r) * g.coeff k := by
  rw [PowerSeries.coeff_mul]
  -- Step 1: rewrite each term using coeff_expand
  have hterm : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal (p * n + r),
      f.coeff ij.1 * (PowerSeries.expand p hp g).coeff ij.2 =
        if p ∣ ij.2 then f.coeff ij.1 * g.coeff (ij.2 / p) else 0 := by
    intro ij _
    rw [PowerSeries.coeff_expand p hp]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  -- Step 2: extract the if-then-else as a filter
  rw [← Finset.sum_filter]
  -- Step 3: bijection between filtered antidiagonal and range(n+1)
  apply Finset.sum_bij' (fun ij _ => ij.2 / p) (fun k _ => (p * (n - k) + r, p * k))
  · -- (i,j) ∈ filtered → j/p ∈ range(n+1)
    intro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hij
    obtain ⟨hsum, hdvd⟩ := hij
    simp only [Finset.mem_range]
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Nat.mul_div_cancel_left _ (p.pos_of_ne_zero hp)]
    by_contra h; push_neg at h
    have h1 : p * (n + 1) ≤ p * k := Nat.mul_le_mul_left _ h
    have hmul : p * (n + 1) = p * n + p := by ring
    have h3 : p * k ≤ p * n + r := by rw [← hk]; omega
    linarith
  · -- k ∈ range(n+1) → (p(n-k)+r, pk) ∈ filtered
    intro k hk
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
    simp only [Finset.mem_range] at hk
    refine ⟨?_, ⟨k, rfl⟩⟩
    have : p * (n - k) + r + p * k = p * (n - k) + p * k + r := by ring
    rw [this, ← Nat.mul_add, Nat.sub_add_cancel (by omega : k ≤ n)]
  · -- left inverse: (i,j) → j/p → (p(n-(j/p))+r, p(j/p)) should equal (i,j)
    intro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hij
    obtain ⟨hsum, hdvd⟩ := hij
    obtain ⟨k, hk⟩ := hdvd
    simp only [hk, Nat.mul_div_cancel_left _ (p.pos_of_ne_zero hp)]
    have hkn : k ≤ n := by
      by_contra h; push_neg at h
      have h1 : p * (n + 1) ≤ p * k := Nat.mul_le_mul_left _ h
      have hmul : p * (n + 1) = p * n + p := by ring
      have h3 : p * k ≤ p * n + r := by rw [← hk]; omega
      linarith
    have hi : i = p * (n - k) + r := by
      have h_eq : p * (n - k) + p * k = p * n := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hkn]
      omega
    refine Prod.ext ?_ rfl
    exact hi.symm
  · -- right inverse: k → (p(n-k)+r, pk) → pk/p = k
    intro k _
    exact Nat.mul_div_cancel_left _ (p.pos_of_ne_zero hp)
  · -- functional equality: f.coeff i * g.coeff (j/p) = f.coeff (p(n-(j/p))+r) * g.coeff (j/p)
    intro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hij
    obtain ⟨hsum, hdvd⟩ := hij
    obtain ⟨k, hk⟩ := hdvd
    have hkn : k ≤ n := by
      by_contra h; push_neg at h
      have h1 : p * (n + 1) ≤ p * k := Nat.mul_le_mul_left _ h
      have hmul : p * (n + 1) = p * n + p := by ring
      have h3 : p * k ≤ p * n + r := by rw [← hk]; omega
      linarith
    simp only [hk, Nat.mul_div_cancel_left _ (p.pos_of_ne_zero hp)]
    have hi : i = p * (n - k) + r := by
      have h_eq : p * (n - k) + p * k = p * n := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hkn]
      omega
    rw [hi]



/-! ### Conditional Ramanujan theorem

If the coefficients of `(q;q)∞^(p-1)` vanish on the arithmetic progression
`p·n + r` (in `(ZMod p)⟦X⟧`), then `partitionCount(p·n + r) ≡ 0 (mod p)`. -/

/-- **Conditional Ramanujan**: from algebraic vanishing of `(q;q)∞^(p-1)` on
`pn+r`, derive the partition congruence by induction. -/
theorem ramanujan_from_pochInf_vanishes (p : Nat) [Fact (Nat.Prime p)] (hp : p ≠ 0)
    (r : Nat) (hr : r < p)
    (hvanish : ∀ n, ((qPochInfPS (ZMod p)) ^ (p - 1)).coeff (p * n + r) = 0) :
    ∀ n, ((partitionCount (p * n + r) : Nat) : ZMod p) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    -- Extract coefficient via the coefficient extraction lemma + key identity:
    have hext := coeff_mul_expand_of_lt (ZMod p) p hp
      (partitionGenFun (ZMod p)) (qPochInfPS (ZMod p)) n r hr
    -- LHS by key identity = ((q;q)∞^(p-1)).coeff (p*n+r) = 0
    have hkey := coeff_eq_of_key_identity p hp (p * n + r)
    rw [hext] at hkey
    -- hkey: ∑_{k=0}^n J.coeff (p*(n-k)+r) * (q;q)∞.coeff k =
    --       ((q;q)∞^(p-1)).coeff (p*n+r)
    rw [hvanish n] at hkey
    -- hkey: ∑_{k=0}^n J.coeff (p*(n-k)+r) * (q;q)∞.coeff k = 0
    -- Peel off k=0 term
    rw [Finset.sum_range_succ'] at hkey
    simp only [Nat.sub_zero, coeff_zero_qPochInfPS, mul_one] at hkey
    -- hkey: ∑_{k ∈ range n} J.coeff (p*(n-(k+1))+r) * (q;q)∞.coeff (k+1) +
    --       J.coeff (p*n+r) = 0
    -- By IH, J.coeff (p*(n-(k+1))+r) = 0 for k ∈ range n (since n-(k+1) < n)
    have hzero_sum : ∑ k ∈ Finset.range n,
        (partitionGenFun (ZMod p)).coeff (p * (n - (k + 1)) + r) *
          (qPochInfPS (ZMod p)).coeff (k + 1) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_range] at hk
      have h_lt : n - (k + 1) < n := by omega
      -- J.coeff (p*(n-(k+1))+r) = partitionCount (p*(n-(k+1))+r) (in ZMod p) = 0 by IH
      rw [coeff_partitionGenFun]
      show ((Fintype.card (Nat.Partition (p * (n - (k + 1)) + r)) : Nat) : ZMod p) *
        _ = 0
      have : ((partitionCount (p * (n - (k + 1)) + r) : Nat) : ZMod p) = 0 := IH _ h_lt
      simp [partitionCount] at this
      rw [this]; ring
    rw [hzero_sum, zero_add] at hkey
    -- hkey: J.coeff (p*n+r) = 0
    rw [coeff_partitionGenFun] at hkey
    show ((partitionCount (p * n + r) : Nat) : ZMod p) = 0
    simp [partitionCount]
    exact hkey

/-! ### Ramanujan congruences — conditional corollaries

The three classical Ramanujan partition congruences are mod 5, 7, 11, each
on a specific residue class. Below are the conditional statements: assuming
the corresponding `(q;q)∞^(p-1)` coefficient vanishes on the progression. -/







/-! ### N=0 Ramanujan identity: closed-form bridge

For `0 ≤ r < p`, the algebraic identity collapses cleanly:
`((q;q)∞^(p-1)).coeff r = (p(r) : ZMod p)`.

This is the n=0 case of the conditional Ramanujan. The LHS can be computed
directly from the Euler-pentagonal coefficients of qPochInfPS via the
binomial expansion. -/



/-! ### Status note: path to full Ramanujan mod 5

**Completed real theorems**:
- `powerSeries_charP`: CharP instance for PowerSeries (R⟦X⟧ inherits char from R)
- `PowerSeries.expand_eq_pow_zmod`: Frobenius — `f.expand p = f^p` in (ZMod p)⟦X⟧
- `partitionGenFun`: formal partition generating function (via Mathlib's `Nat.Partition.genFun`)
- `coeff_partitionGenFun_int/_rat`: connection to Ch01's `partitionCount`
- `qPochInfPS`: formal `(q;q)∞` via `PowerSeries.invOfUnit`
- `partitionGenFun_mul_qPochInfPS`: `J · (q;q)∞ = 1`
- `ramanujan_key_identity`: in (ZMod p)⟦X⟧, `J · (q;q)∞.expand p = (q;q)∞^(p-1)`
- `coeff_eq_of_key_identity`: coefficient corollary

**Remaining for full Ramanujan mod 5** (each substantial):

1. **Euler pentagonal** as formal power series:
   `(q;q)∞ = ∑_{n ∈ ℤ} (-1)^n X^{n(3n-1)/2}`
   Reference: Ch04Franklin's `euler_pentagonal_combinatorial` (Franklin involution),
   bridged via `signedStrictPartitionCount n = qPochInfPS.coeff n` (cast).

2. **Jacobi identity** as formal power series:
   `(q;q)∞^3 = ∑_{k ≥ 0} (-1)^k (2k+1) X^{k(k+1)/2}`
   Reference: Ch03's Jacobi triple product, specialized.

3. **Mod-5 vanishing analysis**: show `((q;q)∞^4).coeff (5n+4) = 0` in (ZMod 5)⟦X⟧
   by analyzing pairs `(m, k)` with `m(3m-1)/2 + k(k+1)/2 = 5n+4`, showing the
   `(2k+1)` factor is always ≡ 0 (mod 5).

4. **Coefficient extraction + induction**: from `coeff_eq_of_key_identity`,
   derive the linear recurrence `partitionCount(5n+4) = -∑_{k≥1} ...`,
   then induct on n.

Steps 1-2 are substantial but reuse existing Q-series infrastructure.
Step 3 is finite combinatorial. Step 4 is straightforward induction. -/

end Ch19
end PartIV
end RNotesQseries


