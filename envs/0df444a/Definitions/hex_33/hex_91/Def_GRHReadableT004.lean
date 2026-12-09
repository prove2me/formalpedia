-- Prove2me | Definitions.hex_33.hex_91.Def_GRHReadableT004
-- name    : GRHReadableT004
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:12:19.971138+00:00
-- url     : https://prove2.me/theorems/3391d71e-d466-5e4d-adba-1f34289de71d
-- title:
--   Definitions bundle GRHReadableT004 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 21 declarations of that development: 13 definitions and 8 theorems. The definitions and types are `GRHReadable.New.Selmer.traceIdeal`, `GRHReadable.New.blockFlattenAlgEquiv`, `GRHReadable.New.charMean`, `GRHReadable.New.gaussianMellin`, `GRHReadable.New.gaussianMonomial`, `GRHReadable.New.gaussianTheta`, `GRHReadable.New.headAt`, `GRHReadable.New.mollifier`, `GRHReadable.New.pderiv`, `GRHReadable.New.restrictGenEigenspace`, `GRHReadable.New.thetaSeries`, `GRHReadable.New.thetaTailIntegral`, `GRHReadable.RiemannZetaZerosOnLine`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.TraceFormula.LineCount`, `Lib.Adelic.TraceFormula.LineDeterminant`, `Lib.Analytic.DirichletTheta`, `Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth`, `Lib.Analytic.QuadraticTwist`, `Lib.Cyclotomic.Voronoi`, `Lib.General.Algebra.SeriesCongruences`, `Lib.General.NumberTheory.FrobeniusOrbits`, `New.Congruences.FirstOrder.RibetMethod`, `New.Spanning.MainTerm.SieveSystem`, `Statements`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundle `GRHReadableT012`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.LineCount
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lines and hyperplanes over a field

This file describes the stabilisers in `GL_n` of the line of a basis vector `e_i` and of the
complementary coordinate hyperplane. Over a finite field it counts the linear forms with value `1`
at `e_i`, and those with value `1` both at `e_i` and at a vector off its line. It shows that `0`
is a simple root of the characteristic polynomial of a matrix of block shape `(0 ∗; 0 g')`
with `g'` invertible.

Notions from other files:
* `parabolic lev`: the subgroup of `GL_n` of the matrices `g` with `g a b = 0` whenever
  `lev b < lev a`. The two stabilisers use level functions with values in `Prop`, ordered by
  implication.

## Relation to the literature

Standard linear algebra.
-/

namespace New

open _root_.Matrix _root_.Finset

/-! ### Stabilisers and counts -/

attribute [local instance] Prop.linearOrder

section Field

variable {F n : Type} [Field F] [Fintype n] [DecidableEq n] {i : n} {g h : GL n F}

omit [Fintype n] in
/-- A vector is a multiple of `e_i` exactly when its other coordinates vanish. -/
lemma exists_eq_smul_single_iff {z : n → F} :
    (∃ c : F, z = c • Pi.single i 1) ↔ ∀ j ≠ i, z j = 0 := by
  refine ⟨?_, fun hz ↦ ⟨z i, by ext j; by_cases hj : j = i <;> simp [hj, hz]⟩⟩
  rintro ⟨c, rfl⟩ j hj
  simp [hj]

end Field

/-! ### Matrices that keep a line -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.LineDeterminant
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Traces on the range of an idempotent from traces of a raising operator

Let `T⁺`, `T⁻` be adjoint operators on a finite-dimensional inner product space with
`T⁺ * T⁻ = d • (1 + c • e)`, where `d, c > 0`, `e` is idempotent and `A` commutes with `T⁺` and
`T⁻`. The traces of the `A ^ l * T⁺ ^ i`, `l, i ≥ 1`, determine the trace of `A` on the range of `e`
(`LineRelation.trace_mul_mean_eq`): on the generalised eigenspace of `A` for each non-zero
eigenvalue they give the eigenvalues of `T⁺`, hence the dimension and
`|det T⁺| ^ 2 = d ^ dim * (1 + c) ^ rank e`.

The first section collects what traces determine on generalised eigenspaces; in particular the
traces of all powers of an operator determine its characteristic polynomial
(`charpoly_eq_of_trace_pow_eq`).
-/

open _root_.Module _root_.LinearMap _root_.Polynomial _root_.InnerProductSpace

noncomputable section

namespace New

section GenEigenspace

variable {B B' : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup B'] [Module ℂ B']
  {A T : End ℂ B} {A' T' : End ℂ B'}

/-- For an operator `T` that commutes with `A`, the restriction of `T` to the generalised
eigenspace of `A` for `μ`. -/
abbrev restrictGenEigenspace (h : Commute A T) (μ : ℂ) : End ℂ (A.maxGenEigenspace μ) :=
  T.restrict fun _ hx ↦ End.mapsTo_maxGenEigenspace_of_comm h μ hx

end GenEigenspace

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Analytic.DirichletTheta
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta series of Dirichlet characters, Poisson summation, and `L(s, χ)` as a Mellin transform

For a parity `j ∈ {0, 1}`, the weight `w(z) = z ^ j e^(-π z²)` and coefficients `c(n)`, this file
studies the theta series `θ(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)`. It bounds `θ` and expresses its
Mellin transform through the Dirichlet series of `c`. For a Dirichlet character `χ ≠ 1` of parity
`j`, Poisson summation bounds the series near `0` and so gives the formula for `L(s, χ)` in
`re s > 0` (`hasMellin_thetaSeries_char`); if `χ` is also primitive, it gives the transformation
formula of `|θ|` (`norm_thetaSeries_inv`).

## Relation to the literature

Known result: the transformation formula and the Mellin transform of the theta series of a Dirichlet
character. Sources: Davenport, Multiplicative Number Theory; Montgomery–Vaughan, Multiplicative
Number Theory I, ch. 10. Form here: the transformation is proved in absolute value only, so no root
number appears.
-/

noncomputable section

open _root_.Complex _root_.MeasureTheory _root_.Set _root_.Real _root_.ZMod _root_.HurwitzZeta _root_.Filter _root_.ArithmeticFunction _root_.ArithmeticFunction.Moebius

namespace New

/-- The weight `w(z) = z ^ j e^(-π z²)` of parity `j ∈ {0, 1}`. -/
def gaussianMonomial (j : Fin 2) (z : ℝ) : ℝ := z ^ j.val * rexp (-π * z ^ 2)

/-- The series `∑_{n ≥ 1} c(n) w(n u)`. -/
def gaussianTheta (j : Fin 2) (c : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑' n : ℕ+, c n * gaussianMonomial j (n * u)

/-- The theta series `θ(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)`. -/
def thetaSeries (j : Fin 2) (c : ℕ → ℂ) (u : ℝ) : ℂ := √u * gaussianTheta j c u

/-- The Mellin transform `Γ_j(s) = ∫_0^∞ w(z) z ^ s dz / z` of the weight `w`. -/
def gaussianMellin (j : Fin 2) : ℂ → ℂ := mellin (gaussianMonomial j ·)

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Growth of Dirichlet L-functions near the line `re s = 1`

Let `χ` be a character modulo `N`, and let `𝖿_χ(s)` (`regularL χ s`) be `L(s, χ)`, times
`(s - 1) / s` if `χ` is principal. Partial summation gives `|𝖿_χ(s)| ≤ 1 + 4 N |s|` in
`re s ≥ 1 / 2`, and the three-lines theorem improves this to `|𝖿_χ(s)| ≤ l²` for `re s ≥ 1 - 1 / l`
and `|s| ≤ 3 e^l`, whenever `l ≥ 10¹⁰` and `N ≤ e^l`.

Notions from other files:
* `entireL χ`: the entire function equal to `L(s, χ)` if `χ` is not principal, and to the
  continuation of `(s - 1) L(s, χ)` if it is.

## Relation to the literature

Known result: the bound `L(s, χ) ≪ log (N |s|)` near `re s = 1` and away from the pole. It is proved
here for `𝖿_χ` and with a square in place of the first power. Source: Montgomery and Vaughan,
Multiplicative Number Theory I, 2007, Lemma 10.15.
-/

noncomputable section

open _root_.Complex _root_.Real _root_.Set _root_.Filter _root_.Topology _root_.MeasureTheory _root_.Metric _root_.Asymptotics _root_.DirichletCharacter _root_.Complex.HadamardThreeLines
open scoped _root_.Classical

namespace New

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}

/-- The mean value of a Dirichlet character over the classes modulo `N`. -/
def charMean : ℂ := (∑ a : ZMod N, χ a) / N

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Analytic.QuadraticTwist
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# A prime `d` in a class whose quadratic twists have no zero in a box

Fix a class modulo `N` whose primes are `≡ 7` modulo `8` and prime to `N`, and a box
`re s ≥ β = 1/2 + 9 δ`, `|im s| ≤ H`. A prime `d` of the class is bad (`IsBadPrime`) if some
`L(s, ξ (·/d))`, with `ξ` modulo `N`, has a zero in the box. The main estimate is the count
`zero_density_quadTwist`: there are `O(X ^ (1 - δ / 2))` bad primes up to `X`. Such a count also
follows from the large sieve inequality for real characters; the proof here needs only the
Pólya–Vinogradov inequality, because theta series keep all sums short.

1. For a primitive character `χ ≠ 1` of conductor `q ≤ T²` let `J(χ, T)` be the integral over
   `u ≥ 1 / T` of `|θ_χ(u)| + |θ_{μχ}(u)|` against `du / u` (`thetaTailIntegral`). If `χ` has parity
   `j`, the Mellin transform of `θ_χ` at `s - 1/2` is `Γ_j L`, and by the functional equation the
   integral of `|θ_χ(u)| du / u` over `u < q ^ (-1/2)` equals that over `u > q ^ (-1/2)`. The
   truncated transform `𝓜` of `θ_{μχ}` (`mollifier`) approximates `Γ_j / L` on `re s = 2`.
2. For large `T` a zero in the box forces `J(χ, T) > T ^ (2 δ)`
   (`eventually_rpow_lt_thetaTailIntegral`). Otherwise `Γ_j L 𝓜 - Γ_j²` is `≪ T ^ (4 δ)` on
   `re s = 1/2` and `≪ 1 / T` on `re s = 2`, so it is small at the zero by the three-lines theorem,
   while it equals `-Γ_j²` there.
3. In the mean over `v ≤ T²` the theta series with coefficients `αₙ (-v/n°)`, where `n°` is the odd
   part of `n`, are small (`sum_sq_thetaSeries_jacobiSym_le`): expand the square, bound the pairs
   with `(n n')°` a square trivially and the others by Pólya–Vinogradov. So the sum of the `J` is
   `≪ T ^ (2 + δ)`.
4. By reciprocity `(n/d) = (-d/n°)`, so 2 and 3 give the count, with `T² = N X`, after passing from
   `ξ` to the primitive character that induces it.
5. If all primes of an invertible class were bad, the sum of `log p / p` over the class would
   converge; it diverges, so some prime of the class is not bad
   (`exists_entireL_quadTwist_ne_zero`).

Notions from other files:
* `gaussianMonomial j` is the weight `w(z) = z ^ j e^(-π z²)` of parity `j`, and `gaussianMellin j`
  is its Mellin transform `Γ_j(s) = ∫_0^∞ w(z) z ^ s dz / z`.
* `thetaSeries j c u` is `θ_c(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)`.
* `quadTwist χ d` is the character `χ (·/d)` modulo `N d`, for `χ` modulo `N` and a prime `d`.

## Relation to the literature

Known result: zero density for quadratic twists by mean values over real characters. Sources:
Jutila, On mean values of Dirichlet polynomials with real characters, Acta Arith. 27 (1975);
Heath-Brown, A mean value estimate for real character sums, Acta Arith. 72 (1995). Form here: a weak
density bound for the twists of the characters of a fixed modulus, by a smoothed mean square of
Jacobi symbol sums.
-/

open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.ArithmeticFunction.Moebius _root_.Finset _root_.Real _root_.ZMod _root_.ArithmeticFunction.vonMangoldt _root_.LSeries _root_.DirichletCharacter.LSeries _root_.Filter _root_.jacobiSym _root_.legendreSym _root_.jacobiSym.legendreSym _root_.MeasureTheory _root_.Nat _root_.Finset.Nat _root_.Filter.Nat _root_.NumberTheorySymbols

namespace New

variable {N : ℕ} [NeZero N] (j : Fin 2) {δ : ℝ}

section ThreeLines

open _root_.Set _root_.Complex.HadamardThreeLines

/-- The measure of cancellation `J(c, T) = ∫_{1/T}^∞ (|θ_c(u)| + |θ_{μc}(u)|) du / u` of a sequence
`c`, where `θ_c` is its theta series of parity `j`. -/
noncomputable def thetaTailIntegral (c : ℕ → ℂ) (T : ℝ) : ℝ :=
  ∫ u : ℝ in Ioi T⁻¹, (‖thetaSeries j c u‖ + ‖thetaSeries j (fun n : ℕ ↦ c n * μ n) u‖) / u

/-- The mollifier `𝓜(s) = ∫_{1/T}^∞ θ_{μc}(u) u ^ (s - 1/2) du / u`, where `θ_{μc}` is the theta
series with the coefficients `c(n) μ(n)`. For a character `c = χ` it is the truncated integral for
`Γ_j / L`. -/
noncomputable def mollifier (c : ℕ → ℂ) (T : ℝ) (s : ℂ) : ℂ :=
  ∫ u : ℝ in Ioi T⁻¹, (u : ℂ) ^ (s - 2⁻¹ - 1) • thetaSeries j (fun n : ℕ ↦ c n * μ n) u

end ThreeLines

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cyclotomic.Voronoi
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# A small nonzero integer in all Stickelberger ideals via Voronoi's congruence

The analytic input to the bound for the odd part of Ш: one nonzero integer X of controlled size
that, times c ^ (e + 1) - 1, lies in all the Stickelberger ideals for N and e.

* `New.OddPart.IsStickelbergerBound`: the two properties required of X, as a structure.
* `New.OddPart.exists_isStickelbergerBound`: such an X exists with X ≤ 2 ^ (N + e + 3) ^ 6, for
  e ≥ 1.

The idea: the generalised Bernoulli numbers of all characters mod N, corrected where they vanish for
reasons of parity, are the eigenvalues of one integer matrix. Its determinant is nonzero
(`New.OddPart.sum_mul_bernoulli_ne_zero`), is divisible by each eigenvalue, and is bounded by
the Fourier series of the Bernoulli polynomial. Voronoi's congruence
(`New.OddPart.voronoi_congruence_bernoulli`) links the Bernoulli numbers to the Stickelberger sums;
it rests on a congruence for power sums along an arithmetic progression
(`New.OddPart.exists_sq_dvd_factorial_mul_sum_pow_sub`).

## Relation to the literature

Known result: Voronoi's congruence for twisted power sums and the trivial zeros of Dirichlet
L-functions. Here the congruence is twisted by a possibly imprimitive character and stated for power
sums. One non-zero integer with an explicit size bound has the following property. For c ≡ 1 mod N,
(c ^ (e + 1) - 1) X is congruent, modulo every m prime to c, to 2 w times the twisted Stickelberger
sum, where w does not depend on m. This holds for every character ψ with ψ(-1) = -(-1) ^ e and
values in a domain of characteristic 0. In addition, for every prime l, some c ≡ 1 mod N prime to l
has (c ^ e - 1) (c ^ (e + 1) - 1) ∣ X. Source: K. Ireland, M. Rosen, A Classical Introduction to
Modern Number Theory, 2nd ed. 1990; for the untwisted statement also M. Eberl, Kummer's congruence,
Archive of Formal Proofs 2024.
-/

open _root_.Finset _root_.DirichletCharacter _root_.Matrix _root_.Nat _root_.Finset.Nat _root_.Polynomial _root_.Complex _root_.NeZero _root_.ZMod _root_.Real

namespace New.OddPart

variable (N e : ℕ) [NeZero N]

/-- For every `i`, the number `(i + 1)! Bᵢ` is an integer. -/
lemma exists_intCast_eq_factorial_mul_bernoulli (i : ℕ) :
    ∃ c : ℤ, (c : ℚ) = (i + 1)! * _root_.bernoulli i := by
  -- Strong induction through `(i + 1) Bᵢ = -∑ k < i, (i + 1).choose k * Bₖ`, multiplied by `i !`.
  induction i using Nat.strong_induction_on with
  | _ i ih => ?_
  obtain rfl | hi_pos : i = 0 ∨ 0 < i := i.eq_zero_or_pos
  · exact ⟨1, by simp⟩
  choose! c hc using ih
  have h_rec : (i + 1 : ℚ) * _root_.bernoulli i =
      -∑ k ∈ range i, ((i + 1).choose k : ℚ) * _root_.bernoulli k := by
    have h_sum := _root_.sum_bernoulli (i + 1)
    rw [if_neg (by omega), sum_range_succ, choose_succ_self_right, cast_succ] at h_sum
    linear_combination h_sum
  refine ⟨-∑ k ∈ range i, (i ! / (k + 1)! : ℕ) * (i + 1).choose k * c k, ?_⟩
  rw [factorial_succ, Nat.cast_mul, cast_succ, mul_comm (i + 1 : ℚ), mul_assoc, h_rec, mul_neg,
    mul_sum, Int.cast_neg, Int.cast_sum]
  refine congr_arg Neg.neg (sum_congr rfl fun k hk ↦ ?_)
  have h_fact : ((i ! / (k + 1)! : ℕ) : ℚ) * (k + 1)! = i ! :=
    mod_cast Nat.div_mul_cancel (factorial_dvd_factorial (mem_range.mp hk))
  rw [← h_fact, Int.cast_mul, Int.cast_mul, hc k (mem_range.mp hk), Int.cast_natCast,
    Int.cast_natCast]
  ring

/-- The polynomial `(e + 1)! N ^ (e + 2) (B_{e+2}(X / N) - B_{e+2}(0))` has integer coefficients. -/
lemma exists_map_eq_bernoulli_sub_comp :
    ∃ p : ℤ[X], p.map (Int.castRingHom ℚ) = C (((e + 1)! : ℚ) * N ^ (e + 2)) *
      (Polynomial.bernoulli (e + 2) - C (_root_.bernoulli (e + 2))).comp (C (N : ℚ)⁻¹ * X) := by
  -- The coefficient of `X ^ (k + 1)` is `(e + 1)! (e + 2).choose (k + 1) N ^ j Bⱼ` with
  -- `j + k = e + 1`, and `(j + 1)!` divides `(e + 1)! (e + 2).choose (k + 1)`.
  refine (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr fun n ↦ ?_)
  rw [coeff_C_mul, comp_C_mul_X_coeff, coeff_sub, coeff_bernoulli]
  obtain _ | k := n
  · exact ⟨0, by simp⟩
  split_ifs with hk
  swap
  · exact ⟨0, by simp⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, e + 1 = j + k := ⟨e + 1 - k, by omega⟩
  obtain ⟨c, hc⟩ := exists_intCast_eq_factorial_mul_bernoulli j
  obtain ⟨d, hd⟩ : (j + 1)! ∣ (e + 1)! * (e + 2).choose (k + 1) := by
    obtain rfl | hk_pos : k = 0 ∨ 0 < k := k.eq_zero_or_pos
    · rw [zero_add, choose_one_right, mul_comm, ← factorial_succ, hj]
    · exact (factorial_dvd_factorial (by omega)).mul_right _
  have hd_cast : ((e + 1)! : ℚ) * (e + 2).choose (k + 1) = (j + 1)! * d := mod_cast hd
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne N)
  have h_pow : (N : ℚ) ^ (e + 2) * (N : ℚ)⁻¹ ^ (k + 1) = N ^ j := by
    simp [show e + 2 = j + (k + 1) by omega, pow_add, field]
  refine ⟨c * d * N ^ j, ?_⟩
  rw [show e + 2 - (k + 1) = j by omega, coeff_C_succ, eq_intCast]
  push_cast
  linear_combination (d * N ^ j : ℚ) * hc - (_root_.bernoulli j * N ^ j) * hd_cast -
    ((e + 1)! * (e + 2).choose (k + 1) * _root_.bernoulli j : ℚ) * h_pow

/-- Power sums along an arithmetic progression. For a natural number `a`, the number
`β = (e + 2)! N ^ (e + 1) B_{e+1}(a / N)` is an integer, and for every `u`,
`(e + 2)! ∑_{i<u} (a + i N) ^ (e + 1) ≡ β u` modulo `u²`. -/
theorem exists_sq_dvd_factorial_mul_sum_pow_sub (a : ℕ) :
    ∃ β : ℤ,
      (β : ℚ) = (e + 2)! * N ^ (e + 1) * (Polynomial.bernoulli (e + 1)).eval ((a : ℚ) / N) ∧
      ∀ u : ℕ, (u : ℤ) ^ 2 ∣ (e + 2)! * ∑ i ∈ range u, ((a : ℤ) + i * N) ^ (e + 1) - β * u := by
  -- Let `p = (e + 1)! N ^ (e + 2) (B_{e+2}(X / N) - B_{e+2}(0))`, so that `β = p'(a)`. Then
  -- `p(a + u N) - p(a)` is `N (e + 2)!` times the power sum, and it is `β u N` modulo `(u N)²`.
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne N)
  obtain ⟨p, hp⟩ := exists_map_eq_bernoulli_sub_comp N e
  have h_eval (q : ℤ[X]) (t : ℤ) : ((q.eval t : ℤ) : ℚ) = (q.map (Int.castRingHom ℚ)).eval ↑t := by
    simp
  have hp_eval (t : ℤ) : ((p.eval t : ℤ) : ℚ) = (e + 1)! * N ^ (e + 2) *
      ((Polynomial.bernoulli (e + 2)).eval ((t : ℚ) / N) - _root_.bernoulli (e + 2)) := by
    simp [h_eval, hp, div_eq_inv_mul]
  -- The difference equation of the Bernoulli polynomial.
  have h_step (t : ℤ) : p.eval (t + N) = p.eval t + N * ((e + 2)! * t ^ (e + 1)) := by
    have h_arg : ((t + N : ℤ) : ℚ) / N = 1 + t / N := by simp [field, add_comm]
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add, hp_eval, hp_eval, h_arg, bernoulli_eval_one_add, factorial_succ (e + 1),
      show e + 2 - 1 = e + 1 from rfl, div_pow]
    push_cast
    field
  have h_sum (u : ℕ) : p.eval (a + u * N : ℤ) =
      p.eval (a : ℤ) + N * ((e + 2)! * ∑ i ∈ range u, ((a : ℤ) + i * N) ^ (e + 1)) := by
    induction u with
    | zero => simp
    | succ u ih =>
      simp [_root_.add_one_mul, ← add_assoc, h_step, ih, sum_range_succ, mul_add]
  refine ⟨p.derivative.eval (a : ℤ), ?_, fun u ↦ ?_⟩
  · rw [h_eval, ← derivative_map, hp, derivative_C_mul]
    simp [derivative_comp, derivative_bernoulli_add_one, factorial_succ (e + 1), div_eq_inv_mul]
    field
  · obtain ⟨k, hk⟩ := p.exists_mul_sq_add_linear_part_eq_eval_add a (u * N)
    refine ⟨k * N, mul_left_cancel₀ (Nat.cast_ne_zero.mpr (ne N) : (N : ℤ) ≠ 0) ?_⟩
    linear_combination -h_sum u - hk

/-- Hurwitz's formula for the twisted Bernoulli sums. Let `χ` be a complex Dirichlet character
mod `N`, let `e ≥ 1`, and let `β a` be the integer `(e + 2)! N ^ (e + 1) B_{e+1}(a / N)`. Then
`∑ χ(a) β a = -(e + 2)! (e + 1) N L(χ, -e)`, the sum over `0 ≤ a < N`. -/
theorem sum_mul_bernoulli_eq_neg_mul_LFunction (χ : DirichletCharacter ℂ N) (he : e ≠ 0)
    (β : ℕ → ℤ) (hβ : ∀ a : ℕ,
      (β a : ℚ) = (e + 2)! * N ^ (e + 1) * (Polynomial.bernoulli (e + 1)).eval ((a : ℚ) / N)) :
    ∑ a : ZMod N, χ a * β a.val = -((e + 2)! * (e + 1) * N * χ.LFunction (-e)) := by
  -- `L(χ, -e) = N ^ e ∑ χ(a) ζ(a / N, -e)`, and `ζ(x, -e) = -B_{e+1}(x) / (e + 1)`.
  have h_term (a : ZMod N) : (β a.val : ℂ) =
      -((e + 2)! * (e + 1) * N ^ (e + 1) * HurwitzZeta.hurwitzZeta (toAddCircle a) (-e)) := by
    have h_mem : ((a.val : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (mod_cast a.val_le) (by positivity)⟩
    have h_cast : (β a.val : ℂ) =
        (e + 2)! * N ^ (e + 1) * aeval ((a.val : ℂ) / N) (Polynomial.bernoulli (e + 1)) := by
      simpa only [map_mul, ← aeval_algebraMap_apply_eq_algebraMap_eval, map_intCast, map_natCast,
        map_pow, map_div₀] using congr_arg (algebraMap ℚ ℂ) (hβ a.val)
    have h_succ : (e + 1 : ℂ) ≠ 0 := cast_add_one_ne_zero e
    rw [h_cast, toAddCircle_apply, HurwitzZeta.hurwitzZeta_neg_nat he h_mem, eval_map_algebraMap]
    push_cast
    field
  have h_LFunction : χ.LFunction (-e) =
      N ^ e * ∑ a : ZMod N, χ a * HurwitzZeta.hurwitzZeta (toAddCircle a) (-e) := by
    simp [DirichletCharacter.LFunction, ZMod.LFunction]
  rw [h_LFunction, mul_sum, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [h_term]
  ring

omit [NeZero N] in
/-- For a prime `l`, one of `c = 1 + N` and `c = 1 + 2 N` is prime to `l`. This `c` is `≡ 1 mod N`,
and `(c ^ e - 1) (c ^ (e + 1) - 1)` divides, for every `Y`,
`((1 + N) ^ e - 1) ((1 + N) ^ (e + 1) - 1) ((1 + 2 N) ^ e - 1) ((1 + 2 N) ^ (e + 1) - 1) Y`. -/
lemma exists_modEq_one_coprime_dvd_of_prime {l : ℕ} (hl : l.Prime) (Y : ℕ) :
    ∃ c : ℕ, c ≡ 1 [MOD N] ∧ l.Coprime c ∧ (c ^ e - 1) * (c ^ (e + 1) - 1) ∣
      ((1 + N) ^ e - 1) * ((1 + N) ^ (e + 1) - 1) *
        (((1 + N + N) ^ e - 1) * ((1 + N + N) ^ (e + 1) - 1) * Y) := by
  -- `l` does not divide both `1 + N` and `1 + 2 N`.
  obtain hl_cop | hl_dvd := coprime_or_dvd_of_prime hl (1 + N)
  · exact ⟨1 + N, add_modEq_right, hl_cop, dvd_mul_right _ _⟩
  · have h_cop : l.Coprime (1 + N + N) := .of_dvd_left hl_dvd (by simp)
    exact ⟨1 + N + N, by simp, h_cop, .mul_left (dvd_mul_right _ _) _⟩

omit [NeZero N] in
/-- The size bound for `X`. If `d ≤ (φ N)! (64 M) ^ φ N`, where
`M = (e + 2)! Nᵉ⁺¹ (e + 1)!`, then
`((1 + N)ᵉ - 1) ((1 + N)ᵉ⁺¹ - 1) ((1 + 2 N)ᵉ - 1) ((1 + 2 N)ᵉ⁺¹ - 1) d ≤ 2 ^ (N + e + 3) ^ 6`. -/
lemma mul_sub_one_mul_le_two_pow_of_le {d : ℕ}
    (hd : d ≤ (φ N)! * ((e + 2)! * N ^ (e + 1) * (e + 1)! * 2 ^ 6) ^ φ N) :
    ((1 + N) ^ e - 1) * ((1 + N) ^ (e + 1) - 1) *
      (((1 + N + N) ^ e - 1) * ((1 + N + N) ^ (e + 1) - 1) * d) ≤ 2 ^ (N + e + 3) ^ 6 := by
  grw [hd]
  -- Bound every base `a` by `2 ^ a` and `a !` by `a ^ a`, then compare the exponents.
  trans
  · apply_rules only [(sub_le ..).trans, (factorial_le_pow _).trans, pow_le_pow_left',
      mul_le_mul', Nat.lt_two_pow_self.le]
  · simp only [← pow_mul, ← pow_add]
    refine Nat.pow_le_pow_right two_pos ?_
    grw [totient_le]
    lia

end New.OddPart
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.SeriesCongruences
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-- Port shim: newer Mathlib takes the coefficient ring of `MvPowerSeries.pderiv` implicitly. -/
noncomputable abbrev New.pderiv_p0 {σ R : Type*} [CommRing R] (i : σ) :
    Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) :=
  MvPowerSeries.pderiv R i

/-!
# Power series with prime power exponents, congruences and convergent sums

This file studies power series of the form `∑_{i ∈ I} z ^ p ^ i` and congruences between power
series modulo a constant `π`, with the facts on continuity and convergent sums that are needed to
work with such congruences.

## Main definitions and results

* `New.primePowerSeries`: the series `∑_{i ∈ I} z ^ p ^ i`.
* `New.primePowerSeries_even_pow`: in characteristic `p` the `p`-th power of `∑_{i even} z ^ p ^ i`
  is `∑_{i odd} z ^ p ^ i`.
* `New.exists_eq_pow_add_pow_of_coeff_mul_ne_zero`: a product of two series `∑_{i ∈ I} z ^ p ^ i`
  has only terms of the degrees `p ^ i + p ^ j`.
* `New.dvd_sum_pow_sub_sum`: for a prime `p` the `p ^ j`-th powers are additive modulo a divisor of
  `p`.
* `New.continuous_subst_of_constantCoeff_eq_zero`, `New.continuous_pderiv`: substitution of finitely
  many series without constant term and differentiation are continuous.
* `New.C_dvd_of_hasSum`: over the valuation ring of `ℂ_[p]` a convergent sum of power series
  divisible by `π` is divisible by `π`.

Power series carry the topology of coefficientwise convergence.

## Relation to the literature

Known result: elementary facts on power series in characteristic `p`.

Known result: elementary facts on formal power series with the topology of coefficientwise
convergence. Source: Bourbaki, Algebra II, Chapter IV.
-/

/-! ## Series with prime power exponents -/

/-! ## Congruences and infinite sums of power series -/

/-! ## Congruences in one variable -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.FrobeniusOrbits
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Frobenius orbits of roots over finite fields and residue fields at self-conjugate places

This file collects arithmetic lemmas on finite fields and on finite places of a CM field `E`. For
`P` irreducible over a finite field with `q` elements and a root `x` of `P` in an extension `K`, the
roots of `P` in `K` are the Frobenius conjugates `x^(q^i)`, `i < deg P`. For a CM field `E` with a
primitive root of unity of order `5040`, a place fixed by conjugation has a norm that is a square,
so places of prime norm are split. The file also contains two summation lemmas.

* `New.FinPlace E`: the finite places `w` of `E`, that is, the nonzero primes of `𝓞 E`; `star w` is
  the complex conjugate of `w`.
* `w.q`: the norm of `w`, that is, the number of elements of its residue field.
* `w.IsSplit`: the statement `star w ≠ w`.

## Main definitions and results

* `New.card_selfAdjoint`: the size of a finite field with an involution that moves `√-1`.
* `New.two_notMem_of_star_eq`: if `E` contains an integer of trace `1` and even norm over its
  maximal real subfield, a place with `star w = w` does not lie above `2`;
  `New.HasPrimitiveRoot5040.isSplit_of_two_mem` is the case of the hypothesis
  `New.HasPrimitiveRoot5040 E`.
* `New.exists_sq_eq_q_of_star_eq`: if moreover `E` contains `√-1`, such a place has norm
  `w.q = r ^ 2` with `r % 4 = 3`; `New.HasPrimitiveRoot5040.exists_sq_eq_q_of_inert` is the case
  of the hypothesis `New.HasPrimitiveRoot5040 E`.
* `New.finite_prime_q_star_eq`, `New.isSplit_of_q_prime`: all but finitely many places of prime norm
  are moved by the conjugation, and all of them under the hypothesis `New.HasPrimitiveRoot5040 E`.
* `New.root_pow_card_pow_eq_self_iff`, `New.root_pow_card_pow_eq_iff_modEq`: `x^(q^n) = x` iff
  `deg P ∣ n`, and `x^(q^a) = x^(q^b)` iff `a ≡ b` modulo `deg P`.
* `New.aroots_eq_frobenius_orbit`, `New.aroots_pow_eq_frobenius_orbit`: with multiplicity, the roots
  of `P` in `K` are the `x^(q^i)` for `i < deg P`, and the roots of `P^j` are the `x^(q^i)` for
  `i < deg (P^j)`.

## Relation to the literature

Known: standard facts on finite fields and on residue fields of CM fields.
-/

/-! ## Integer powers with a sum as exponent -/

/-!
## Residue fields at self-conjugate places of a CM field

A count of the fixed points of an involution of a finite field, applied to the residue fields at
the finite places of a CM field `E` fixed by complex conjugation. If `E` has a primitive root of
unity of order `5040`, its integers contain a square root `i` of `-1` with `star i = -i`, and an `ω`
with `ω + star ω = 1` and `ω * star ω` even.
-/

/-! ## Frobenius on the roots of polynomials over a finite field -/

namespace New

open _root_.Polynomial _root_.FiniteField _root_.Nat _root_.Multiset

attribute [local instance low] Fintype.ofFinite

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

@[simp]
lemma pow_pred_eq_one_iff {x : K} {Q : ℕ} (hQ : 2 ≤ Q) : x ^ (Q - 1) = 1 ↔ x ≠ 0 ∧ x ^ Q = x := by
  grind [pow_sub₀, zero_pow]

end New

/-! ## Sums over `ℤ/N` for `N` prime -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.RibetMethod
attribute [-simp] _root_.GRHReadable.New.pow_pred_eq_one_iff
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Amitsur's formula and Ribet's method for matrices over an algebra

This file proves Amitsur's formula for block matrices and derives Ribet's method from the
Cayley–Hamilton theorem. Here `u x` (`x : Y`) is a family of matrix representations of `G`. The
coefficients of their characteristic polynomials, as functions of `x`, lie in an algebra `S` of
functions `Y → L`. 'In the image of `R`' is written `∈ (algebraMap R L).range`. The file ends with
Ribet's element for a square matrix of tied rows, a matrix whose rows give relations modulo a left
ideal whose traces are controlled.

## Main definitions and results

* `New.Selmer.exists_ribet_polynomial`: Ribet's method. Let `ρ` represent an `R`-algebra `Λ` with
  characteristic polynomials over `R`, let `𝔞` be a two-sided ideal containing its kernel, and let
  `I` be the left ideal spanned by a vector `y`. If `B y` has entries in `𝔞 + I ρ₀`, then some
  polynomial `P` has constant term `det B`, read through `ρ`, and `I P(ρ₀) ⊆ 𝔞`.
* `New.amitsur_charpoly_comp_coeff_mem_range`: Amitsur's formula for block matrices. If all
  characteristic polynomials of the `ρ w` have their coefficients in the image of `R`, the same
  holds for every square matrix `P` over `Λ`, read as the block matrix with blocks `ρ (P i j)`.
* `New.Selmer.exists_ribet_element_of_tied_rows`: Ribet's element for a matrix of tied rows, for
  representations `u x` (`x : Y`) of `O[G]` and an algebra `S` of functions `Y → L` that contains
  the constants from `O` and, as functions of `x`, the coefficients of the characteristic
  polynomials of the group elements.
-/

namespace New

open _root_.Matrix _root_.Algebra _root_.Submodule _root_.Polynomial _root_.MonoidAlgebra _root_.Finset

variable {O Y σ G L R N Λ : Type*} [CommRing O] [Fintype σ] [DecidableEq σ] [Group G] [CommRing L]
  [Algebra O L] [CommRing R] [Algebra R L]
  {S : Subalgebra R (Y → L)} [Fintype N] [DecidableEq N] [Ring Λ] [Algebra R Λ]

/-- The `R`-algebra isomorphism from `N × N` matrices whose entries are `σ × σ` matrices over `L`
onto `(N × σ) × (N × σ)` matrices over `L`, flattening blocks. -/
@[simps!]
def blockFlattenAlgEquiv (N : Type*) [Fintype N] [DecidableEq N] :
    Matrix N N (Matrix σ σ L) ≃ₐ[R] Matrix (N × σ) (N × σ) L :=
  { compRingEquiv N σ L with
    commutes' _ := comp_diagonal_diagonal _ }

/-- The elements of `Λ` whose traces against every element of `Λ`, through `ρ`, lie in `𝒥`. They
form a two-sided ideal, as traces are cyclic. -/
def Selmer.traceIdeal (ρ : Λ →ₐ[R] Matrix σ σ L) (𝒥 : Submodule R L) : TwoSidedIdeal Λ :=
  .mk' {w | ∀ s : Λ, (ρ (w * s)).trace ∈ 𝒥}
    (fun s ↦ by simp)
    (fun hw hw' s ↦ by simpa [add_mul] using add_mem (hw s) (hw' s))
    (fun hw s ↦ by simpa [neg_mul] using neg_mem (hw s))
    (fun {w w'} hw' s ↦ by simpa [mul_assoc, trace_mul_comm (ρ w)] using hw' (s * w))
    (fun {w w'} hw s ↦ by simpa [mul_assoc] using hw (w' * s))

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.MainTerm.SieveSystem
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sieve systems over places: products, positivity and lower semicontinuity

An abstract sieve. A system `New.SieveSystem` over a ring `C` with a measure (a place, or a product
of places) consists of forms `J i p q`, `i ≤ n + 1`, on pairs of sequences ("heads"), each but the
last the integral of the next one over a common entry, with bounds `B₀`, `Λ`, `β`.

* `New.SieveSystem.pi`: a product of finitely many systems on `ℂ` (one for each real
  place in the application) and one more system is a system.
* `New.SieveSystem.integrable_sum_update`, `New.SieveSystem.integral_sum_update`,
  `New.SieveSystem.norm_integral_mul_sum_update_le`: sum the forms `J (i + 1)` over all pairs of
  heads from one finite family, with a common entry at position `i ≤ n`. The sum is integrable in
  the common entry, its integral is the sum of the `J i`, and its twisted integrals are bounded by
  `β` and `Λ`. `New.SieveSystem.integrable_and_integral_sum_update` collects the three.
* `New.SieveSystem.sum_nonneg`, `New.SieveSystem.lowerSemicontinuousAt_sum`: such a sum is
  nonnegative, and its real part is lower semicontinuous in a parameter `x : C` at each point where
  every head is continuous. `New.SieveSystem.sum_nonneg_and_lowerSemicontinuousAt` collects the two.
* `New.dampedPower`, `New.headWeight`: the decay in the frequency and the weights `Λ` of the heads
  at the real places.

## Relation to the literature

See `New.Spanning.MainTerm.GlobalSieve` for related work.
-/

noncomputable section

open _root_.MeasureTheory _root_.Finset _root_.Function _root_.Matrix _root_.ComplexOrder

namespace New

variable {C U τ : Type} [CommRing C] [MeasureSpace C] [TopologicalSpace U] [Fintype τ]

variable {u : C → U} {ι : U → C} {n : ℕ} {J : ℕ → (ℕ → U) → (ℕ → U) → ℂ} {ψ : C → ℂ} {B₀ : ℝ}
  {Λ : ℕ → (ℕ → U) → ℝ} {β : C → ℝ}

/-- The component at the complex factor `v` of a head `p` with entries in `(τ → ℂˣ) × U`: the
sequence `k ↦ (p k).1 v`. -/
def headAt (v : τ) (p : ℕ → (τ → ℂˣ) × U) : ℕ → ℂˣ := (fun y : (τ → ℂˣ) × U ↦ y.1 v) ∘ p

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Statements
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2
end GRHReadable
end


