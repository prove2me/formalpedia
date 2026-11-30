-- Prove2me | solution 1 for TauCeti.card_mul_log_absNorm_le_of_pow_le_of_base_eq
-- status  : ACCEPTED   (prove)
-- author  : @riccardo.brasca
-- created : 2026-09-29T21:26:32.854277+00:00
-- url     : https://prove2.me/submissions/bfd1aeb1-5cba-44f0-9e6a-5294f2b19458

/- Transplanted from https://github.com/TauCetiProject/TauCeti at 948fe4751b1fe528b6d580c522ca5d743d47f185.
Original source copyright/license notices are retained below.
Generated exclusively from compiler declaration, command, and reference facts. -/
import Definitions.hex_3b.hex_21.Def_TauCeti_NumberTheory_ArithmeticDirichletSeries_Counting
import Definitions.hex_8d.hex_f2.Def_TauCeti_NumberTheory_ArithmeticDirichletSeries_Weight
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.IsPrimePow
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Northcott
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.UniformSpace.Real

section
set_option autoImplicit true
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-!
# Counting carriers for ideals and prime ideals

Every estimate in the arithmetic-Dirichlet-series roadmap counts objects whose absolute norm does
not exceed a *real* cutoff `x`, and always inclusively: an object of norm exactly `x` is counted.
This file fixes that convention once.

The common core is Mathlib's `Northcott` property: a function `N : ι → ℕ` is Northcott when each
set `{i | N i ≤ B}` is finite.  For such an `N`:

* `TauCeti.normLE N x` is the finite set of indices with `(N i : ℝ) ≤ x`;
* `TauCeti.summatory N w x` is the inclusive sum of a weight `w` over `TauCeti.normLE N x`.

Two instances of this core carry the arithmetic content, `TauCeti.idealsLE` for the nonzero
integral ideals of `𝓞 K` and `TauCeti.primesLE` for the height-one primes, with
`TauCeti.idealSummatory`, `TauCeti.primeSummatory`, and `TauCeti.primePowerSummatory` the associated
summatory functions.  The
weighted prime counts of the roadmap are the two named specializations
`TauCeti.primeTheta`, the logarithmically weighted count, and `TauCeti.primeCount`, the
unweighted one; both are restricted to a set `S` of height-one primes through `Set.indicator`,
so no decidability hypothesis is needed on `S`.

A prime-power ideal is `𝔭 ^ k` for a unique height-one prime `𝔭` and a unique `k ≥ 1`;
`TauCeti.primePowerBase` and `TauCeti.primePowerExponent` name that pair, and
`TauCeti.idealPrimePower_eq_of_base_eq_of_exponent_eq` records that it determines the ideal.  The
exponent is `1` exactly on the primes themselves, which is `TauCeti.primePowerExponent_eq_one_iff`;
`TauCeti.IdealPrimePower.ofPrime` is the resulting inclusion of the prime carrier into the
prime-power carrier, and `TauCeti.primePowerSummatory_eq_primeSummatory` uses it to read a
prime-power sum concentrated on the exponent-one part as a sum over primes.

`TauCeti.idealsLE_filter_dvd` identifies the ideals below a cutoff divisible by a fixed nonzero
ideal `P` with the multiples of `P`, and `TauCeti.idealSummatory_ite_dvd` reads the corresponding
part of a summatory function at the rescaled cutoff `x / N(P)`.

Two lemmas move a summatory function between the three carriers.
`TauCeti.idealSummatory_eq_primePowerSummatory` reads an ideal weight vanishing off the prime
powers as a prime-power weight, and `TauCeti.idealSummatory_eq_sum_range_normFiber` regroups an
ideal summatory function into the partial sum, over `n ≤ ⌊x⌋₊`, of the total mass on the norm
fibre at `n`; `TauCeti.idealSummatory_eq_sum_Icc_normCoeff` writes the same regrouping as a
partial sum of `TauCeti.normCoeff`.  Together they present a sum over prime powers as a partial
sum of an `ArithmeticFunction`, which is the shape a Tauberian theorem consumes.

For `0 ≤ x`, a real cutoff and its floor select the same indices, so
`TauCeti.normLE_eq_normLE_natFloor` and `TauCeti.summatory_eq_summatory_natFloor` convert between
the real and natural conventions. The small-cutoff cases are degenerate for a reason worth
recording: a nonzero ideal has absolute norm at least `1`, and a height-one prime at least `2`, so
`TauCeti.idealsLE_one` isolates the unit ideal and `TauCeti.primesLE_eq_empty_of_lt_two` empties the
prime carrier below `2`.

Modifying a weight on a finite set, or a prime set on a finite symmetric difference, changes a
summatory function by a quantity that is eventually the *constant* total discrepancy; this is
`TauCeti.eventually_summatory_sub_eq` and its two prime specializations. Layer 7 uses these to
show that finite changes do not affect a density. In the same spirit,
`TauCeti.primeTheta_isLittleO_of_finite` records that a finite set of primes contributes an
eventually constant amount to `ϑ_K`, hence `o(x)`: an exceptional set can be discarded from a
counting argument outright, not merely from a density. Its `ψ` companion is
`TauCeti.primePsi_isLittleO_of_finite`.

## Roadmap role

This is Layer **4** of `TauCetiRoadmap/ArithmeticDirichletSeries/README.md`: the finite cutoff
carriers of 4.1, the generic summatory functions on ideals, primes, and prime powers of 4.2, and the
weighted prime counts `primeTheta` and `primeCount` of 4.3. Layer 5 supplies the actual size
estimates for these counts, and consumes the prime base and exponent of a prime-power ideal to
fibre those estimates over the primes.

## References

* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Chapters I--II.
* H. Davenport, *Multiplicative Number Theory*, Chapters 1 and 7.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII.
-/

 section

namespace TauCeti
end TauCeti
section TauCeti
open TauCeti

open _root_.Filter
open scoped _root_.nonZeroDivisors _root_.NumberField
open _root_.IsDedekindDomain

/-! ### Ideals and height-one primes of bounded absolute norm -/



variable (K : Type*) [Field K] [NumberField K]













variable {K}







/-! ### The prime base and the exponent of a prime-power ideal -/























/-- A prime-power ideal is determined by its prime base and its exponent. -/
theorem TauCeti.idealPrimePower_eq_of_base_eq_of_exponent_eq {A B : _root_.TauCeti.IdealPrimePower K}
    (hbase : _root_.TauCeti.primePowerBase A = _root_.TauCeti.primePowerBase B)
    (hexp : _root_.TauCeti.primePowerExponent A = _root_.TauCeti.primePowerExponent B) : A = B := by
  refine _root_.Subtype.ext (_root_.Subtype.ext ?_)
  rw [← _root_.TauCeti.primePowerBase_pow_primePowerExponent A, ← _root_.TauCeti.primePowerBase_pow_primePowerExponent B,
    hbase, hexp]



































variable (K)

/-! ### Summatory functions over ideals and over primes -/

































variable {K}

namespace TauCeti.MultiplicativeIdealWeight
end TauCeti.MultiplicativeIdealWeight
section MultiplicativeIdealWeight
open TauCeti TauCeti.MultiplicativeIdealWeight

variable (χ : MultiplicativeIdealWeight K)



end MultiplicativeIdealWeight

variable (K)









/-! ### The weighted prime counts -/





variable {K}
variable {S T : Set (HeightOneSpectrum (𝓞 K))} {x : ℝ}















/-- The logarithm of the absolute norm of a height-one prime is positive. -/
theorem TauCeti.log_absNorm_asIdeal_pos (v : _root_.IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    0 < _root_.Real.log (_root_.Ideal.absNorm v.asIdeal : ℝ) :=
  _root_.Real.log_pos (by linarith [_root_.TauCeti.two_le_absNorm_asIdeal_real v])



/-- **A fixed prime base contributes at most `log x`.** For a finset `F` of prime powers all of
base `v` and of absolute norm at most `x`, the total weight `#F · log N(v)` is at most `log x`:
distinct members of `F` have distinct exponents, and every exponent is at most
`log x / log N(v)`.

This is the counting core shared by the two weighted estimates over a prime fibre, which differ
only in which prime powers they collect: `TauCeti.higherPrimePowerTheta_le_card_primesLE_mul_log`
takes the exponents `k ≥ 2`, `TauCeti.primePsi_le_ncard_mul_log` all `k ≥ 1`. Only `1 ≤ x` and a
common base are needed. -/
theorem solution (hx : 1 ≤ x) {v : _root_.IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    {F : _root_.Finset (_root_.TauCeti.IdealPrimePower K)}
    (hF : ∀ A ∈ F, ((_root_.Ideal.absNorm v.asIdeal : ℝ)) ^ _root_.TauCeti.primePowerExponent A ≤ x)
    (hbase : ∀ A ∈ F, _root_.TauCeti.primePowerBase A = v) :
    (F.card : ℝ) * _root_.Real.log (_root_.Ideal.absNorm v.asIdeal) ≤ _root_.Real.log x := by
  classical
  have hLpos : 0 < _root_.Real.log (_root_.Ideal.absNorm v.asIdeal) := _root_.TauCeti.log_absNorm_asIdeal_pos v
  have hexpbound : ∀ A ∈ F,
      _root_.TauCeti.primePowerExponent A ∈ _root_.Finset.Icc 1 ⌊_root_.Real.log x / _root_.Real.log (_root_.Ideal.absNorm v.asIdeal)⌋₊ := by
    intro A hA
    have hlog : (_root_.TauCeti.primePowerExponent A : ℝ) * _root_.Real.log (_root_.Ideal.absNorm v.asIdeal) ≤ _root_.Real.log x :=
      _root_.Real.le_log_of_pow_le (by linarith [_root_.TauCeti.two_le_absNorm_asIdeal_real v]) (hF A hA)
    exact Finset.mem_Icc.mpr
      ⟨_root_.TauCeti.primePowerExponent_pos A, _root_.Nat.le_floor ((_root_.le_div_iff₀ hLpos).mpr hlog)⟩
  have hcard : F.card ≤ ⌊_root_.Real.log x / _root_.Real.log (_root_.Ideal.absNorm v.asIdeal)⌋₊ := by
    refine _root_.le_trans (_root_.Finset.card_le_card_of_injOn _root_.TauCeti.primePowerExponent hexpbound ?_) ?_
    · exact fun A hA B hB h ↦
        _root_.TauCeti.idealPrimePower_eq_of_base_eq_of_exponent_eq ((hbase A hA).trans (hbase B hB).symm) h
    · rw [_root_.Nat.card_Icc]; omega
  calc (F.card : ℝ) * _root_.Real.log (_root_.Ideal.absNorm v.asIdeal)
      ≤ (⌊_root_.Real.log x / _root_.Real.log (_root_.Ideal.absNorm v.asIdeal)⌋₊ : ℝ)
        * _root_.Real.log (_root_.Ideal.absNorm v.asIdeal) :=
        _root_.mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hLpos.le
    _ ≤ _root_.Real.log x := by
        rw [← _root_.le_div_iff₀ hLpos]
        exact _root_.Nat.floor_le (_root_.div_nonneg (_root_.Real.log_nonneg hx) hLpos.le)





































end TauCeti

end
end
