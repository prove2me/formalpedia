-- Prove2me | Definitions.hex_64.hex_1e.Def_RNotesQseries_Chapter19_d2
-- name    : RNotesQseries_Chapter19_d2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-09T05:09:58.184172+00:00
-- url     : https://prove2.me/theorems/641ed77e-af6f-52b7-92d2-a2be399e85d8
-- title:
--   q-series library module Chapter19 (rnote support copy)
-- statement:
--   Support module `Chapter19` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 2 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Chapter19 of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19
import Definitions.hex_1d.hex_7e.Def_RNotesQseries_Basic
import Definitions.hex_82.hex_ec.Def_RNotesQseries_Chapter01
import Definitions.hex_74.hex_2b.Def_RNotesQseries_Chapter05_Franklin
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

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









section EulerProductFormal

open scoped PowerSeries.WithPiTopology







end EulerProductFormal

















/-! ### Ramanujan congruence at the power series level

Goal: prove `(partitionGenFun (ZMod 5)).coeff (5*n + 4) = 0` for all n.

This is the **algebraic** Ramanujan congruence: it says the coefficients of
the partition generating function over ZMod 5 vanish in arithmetic progression
4 mod 5. Equivalently `5 ∣ partitionCount (5n+4)` for all n.

The classical proof (Ramanujan 1919) uses:
1. Frobenius mod 5: `(1 - X^k)^5 = 1 - X^{5k}` in `PowerSeries (ZMod 5)`.
2. `(q;q)∞^4 ≡ (q^5;q^5)∞ · J(q) (mod 5)` where `J = 1/(q;q)∞`.
3. Jacobi's identity for `(q;q)∞^3`.
4. Mod-5 coefficient analysis.

We state the result and verified instances. -/











/-! ### Frobenius endomorphism for power series over `ZMod p`

In `PowerSeries (ZMod p)`, the map `φ ↦ φ^p` is a ring endomorphism (the Frobenius).
In particular `(a + b)^p = a^p + b^p` for all a, b. This gives us:
`(1 + c · X^k)^p = 1 + c^p · X^{kp}`

For `c = -1` (and odd `p`): `(1 - X^k)^p = 1 - X^{kp}`.

This is the algebraic key to Ramanujan's mod-p congruences. -/







/-! ### Finite q-Pochhammer and the Euler product

The finite q-Pochhammer `(q;q)_N = ∏_{k=1}^N (1 - q^k)` is a polynomial-like
power series. Frobenius applied factor-by-factor gives:
`(q;q)_N^p ≡ (q^p; q^p)_N (mod p)` in `PowerSeries (ZMod p)`. -/





theorem qPochFinitePS_zero (R : Type*) [CommRing R] :
    qPochFinitePS R 0 = (1 : PowerSeries R) := by
  simp [qPochFinitePS]







/-! ### The q ↦ q^p substitution on power series

Define a power series operation `subXPow p f` that sends `∑ aₙ Xⁿ` to `∑ aₙ X^{pn}`.
This is the "raise the variable" map, central to Ramanujan's argument:
in `PowerSeries (ZMod p)`, `(q;q)∞^p = (q^p; q^p)∞`. -/











/-! ### Use Mathlib's `PowerSeries.expand` (the variable substitution X ↦ X^p)

Mathlib provides `PowerSeries.expand p hp : PowerSeries R →ₐ[R] PowerSeries R` which sends
`∑ aₙ Xⁿ` to `∑ aₙ X^{p·n}`. This is the same operation as our `subXPow` but
already comes with the full algebra-homomorphism structure.

The key theorem is `MvPowerSeries.map_frobenius_expand`:
`(f.expand p).map (frobenius R p) = f ^ p`

For `R = ZMod p`, the Frobenius map on ZMod p is the identity (Fermat's little
theorem), so we get the clean form:

**`f.expand p hp = f ^ p` in `PowerSeries (ZMod p)`** -/







/-! ### The `(q;q)∞` formal power series

We define `qPochInfPS R := (partitionGenFun R)⁻¹` (as a power series inverse,
which exists since the constant term of `partitionGenFun R` is 1, a unit).

This gives us `partitionGenFun R * qPochInfPS R = 1` algebraically. -/













section FormalEulerBridge

open scoped PowerSeries.WithPiTopology









section CoeffTprodBridge

open Filter Topology



end CoeffTprodBridge

end FormalEulerBridge









section SignedStrictPartition

open scoped PowerSeries.WithPiTopology









end SignedStrictPartition

section BridgeToCh05Pentagonal

open PowerSeries
open scoped PowerSeries.WithPiTopology









end BridgeToCh05Pentagonal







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



-- Sanity: triangular numbers 0, 1, 3, 6, 10, 15, ...
-- Values:                    1, -3, 5, -7, 9, -11, ...





-- **B2 target theorem**: `(qPochInfPS R)^3 = jacobiThetaPS R` in `PowerSeries R`.
-- This is the formal-PS version of Jacobi's identity (Ch04.jacobiIdentity in
-- analytic form). Full proof requires either Sylvester's combinatorial bijection
-- or an analytic ↔ formal Taylor uniqueness bridge.


-- Small case verification: `(qPochInfPS R)^3 . coeff n` for small n is computable
-- via the generic `coeff_n_pow_of_constantCoeff_one` helpers in Ch20 and Euler-pentagonal
-- coefficient values. See Ch20.ramanujanTau_two for the analogous tau computation pattern.



/-- **Truncation agreement**: the truncation of `qPochInfPS R` at degree `N` equals
the truncation of `∏_{i < N}(1 - X^(i+1))` at degree `N`. -/
theorem trunc_qPochInfPS_eq_trunc_finite_product
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (N : Nat) :
    PowerSeries.trunc N (qPochInfPS R) =
      PowerSeries.trunc N
        (∏ i ∈ Finset.range N, ((1 : PowerSeries R) - PowerSeries.X ^ (i + 1))) := by
  ext k
  rcases Nat.lt_or_ge k N with hkN | hkN
  · rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos hkN, if_pos hkN]
    exact coeff_qPochInfPS_eq_coeff_finite_product_of_lt R k N hkN
  · rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc,
        if_neg (not_lt.mpr hkN), if_neg (not_lt.mpr hkN)]





































/-! ### Conditional Ramanujan congruence

If the coefficients of `(q;q)∞^(p-1)` vanish on the arithmetic progression
`pn + r` (mod p), then by the key identity the LHS `J · (q;q)∞.expand p`
also vanishes there.

The actual vanishing of `(q;q)∞^(p-1)` coefficients on the appropriate
progression (for p=5, r=4; p=7, r=5; p=11, r=6) follows from Jacobi's
triple product identity — the next major step to formalize. -/







/-! ### Conditional Ramanujan theorem

If the coefficients of `(q;q)∞^(p-1)` vanish on the arithmetic progression
`p·n + r` (in `PowerSeries (ZMod p)`), then `partitionCount(p·n + r) ≡ 0 (mod p)`. -/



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
- `powerSeries_charP`: CharP instance for PowerSeries (PowerSeries R inherits char from R)
- `PowerSeries.expand_eq_pow_zmod`: Frobenius — `f.expand p = f^p` in PowerSeries (ZMod p)
- `partitionGenFun`: formal partition generating function (via Mathlib's `Nat.Partition.genFun`)
- `coeff_partitionGenFun_int/_rat`: connection to Ch01's `partitionCount`
- `qPochInfPS`: formal `(q;q)∞` via `PowerSeries.invOfUnit`
- `partitionGenFun_mul_qPochInfPS`: `J · (q;q)∞ = 1`
- `ramanujan_key_identity`: in PowerSeries (ZMod p), `J · (q;q)∞.expand p = (q;q)∞^(p-1)`
- `coeff_eq_of_key_identity`: coefficient corollary

**Remaining for full Ramanujan mod 5** (each substantial):

1. **Euler pentagonal** as formal power series:
   `(q;q)∞ = ∑_{n ∈ ℤ} (-1)^n X^{n(3n-1)/2}`
   Reference: Ch04Franklin's `euler_pentagonal_combinatorial` (Franklin involution),
   bridged via `signedStrictPartitionCount n = qPochInfPS.coeff n` (cast).

2. **Jacobi identity** as formal power series:
   `(q;q)∞^3 = ∑_{k ≥ 0} (-1)^k (2k+1) X^{k(k+1)/2}`
   Reference: Ch03's Jacobi triple product, specialized.

3. **Mod-5 vanishing analysis**: show `((q;q)∞^4).coeff (5n+4) = 0` in PowerSeries (ZMod 5)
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


