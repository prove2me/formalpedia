-- Prove2me | Definitions.hex_2a.hex_51.Def_GRHReadableT160
-- name    : GRHReadableT160
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:47:45.539773+00:00
-- url     : https://prove2.me/theorems/2a51b1b2-b0cc-539f-9ae8-41c321c3c9b9
-- title:
--   Definitions bundle GRHReadableT160 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 106 declarations of that development: 31 definitions, 4 inductive types or structures, 2 instances and 69 theorems. The definitions and types are `GRHReadable.New.Data.IsChainDatum`, `GRHReadable.New.Data.IsCollision`, `GRHReadable.New.Data.IsFullMark`, `GRHReadable.New.Data.IsWeakChainDatum`, `GRHReadable.New.Data.Translations`, `GRHReadable.New.Data.admissibleTranslations`, `GRHReadable.New.Data.chainCombination`, `GRHReadable.New.Data.chainOfTensor`, `GRHReadable.New.Data.collisionExponent`, `GRHReadable.New.Data.collisionSum`, `GRHReadable.New.Data.divisibilityBound`, `GRHReadable.New.Data.gain`, `GRHReadable.New.Data.gluedDoubleLiftDatum`, `GRHReadable.New.Data.gluedTensor`, `GRHReadable.New.Data.gluedVacuum`, `GRHReadable.New.Data.gridLevelGen`, `GRHReadable.New.Data.liftTargetRep`, `GRHReadable.New.Data.localPrimeSum`, `GRHReadable.New.Data.localPrimeSumTotal`, `GRHReadable.New.Data.longRow`, `GRHReadable.New.Data.loss`, `GRHReadable.New.Data.lowBoxes`, `GRHReadable.New.Data.lowColumns`, `GRHReadable.New.Data.partnerTerm`, `GRHReadable.New.Data.placesInducing`, `GRHReadable.New.Data.placesInducingConj`, `GRHReadable.New.Data.plainTensor`, `GRHReadable.New.Data.supportedTranslations`, `GRHReadable.New.Data.transferExponent`, `GRHReadable.New.Data.translateDatum`, `GRHReadable.New.Data.ungluedVacuum`, `GRHReadable.New.Rows.DividedSplitting.IsBlockNormalised`, `GRHReadable.New.Rows.DividedSplitting.IsGlued`, `GRHReadable.New.Rows.DividedSplitting.congruenceGroup`, `GRHReadable.New.Rows.DividedSplitting.glueMatrix`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `New.Derivatives.Sharpness.NearPairs`, `New.Derivatives.Vacuum.Divisibility`, `New.Derivatives.Vacuum.JetIntegrality`, `New.Derivatives.Vacuum.Scale`, `New.Derivatives.Vacuum.StandardDataProducts`, `New.Determinant.AuxiliaryForms.PathData`, `New.OneLift.ComparisonOperator.GluedLattices`, `New.Reduction.Data.LevelAndTwists`, `New.Reduction.Data.Magnitudes`, `New.Reduction.Data.Sizes`, `New.UpperBound.Divisibility.ChainDatumExpansion`, `New.UpperBound.Divisibility.ChainValuation`, `New.UpperBound.Divisibility.JetExponent`, `New.UpperBound.Divisibility.LocalDivisibility`, `New.UpperBound.Divisibility.MarkedPrimes`, `New.UpperBound.Divisibility.ValuationAtNonSplitPrimes`, `New.UpperBound.Objects.Columns`, `New.UpperBound.Seesaw.AdmissibleCombinations`, `New.UpperBound.Size.ShortColumns`.
--
--   **Imports.** It imports the bundles `GRHReadableT144`, `GRHReadableT145`, `GRHReadableT146` and `GRHReadableT147` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT169`, `GRHReadableT170`, `GRHReadableT171`, `GRHReadableT172`, `GRHReadableT173`, `GRHReadableT175`, `GRHReadableT195`, `GRHReadableT196`, `GRHReadableT197` and `GRHReadableT198`; the statements `GRHReadable.New.Data.exists_isTestForm_le_norm_inner_trivialLift`, `GRHReadable.New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`, `GRHReadable.New.Data.leastValLE_twelve_of_lt` and `GRHReadable.New.Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero`; the proofs of `GRHReadable.New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`, `GRHReadable.New.Data.leastValLE_six_of_isNearPair` and `GRHReadable.New.Data.leastValLE_twelve_of_lt`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_5c.hex_e6.Def_GRHReadableT144
import Definitions.hex_1e.hex_3b.Def_GRHReadableT145
import Definitions.hex_b6.hex_51.Def_GRHReadableT146
import Definitions.hex_7b.hex_2a.Def_GRHReadableT147

section
-- module Solutions.GRHReadable.New.Reduction.Data.Magnitudes
attribute [-instance] _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Logarithmic bounds for the sizes of the data

The class `New.Data.HasLogBound D u F l` says `|F| ≤ exp l` for `u = true` (`New.Data.HasLogUpper`)
and `exp l ≤ F` for `u = false` (`New.Data.HasLogLower`). Instance search computes the exponent `l`
from the shape of `F`, and comparing exponents then proves inequalities between the numbers attached
to the data `D`. A table of the sizes is in `New.Reduction.Data.Sizes`.

## Main definitions and results

* `New.Data.HasLogBound.of_mem_Icc`: a quantity between two others inherits their exponents,
  weakened to a given one. `New.Data.HasLogBound.of_lower_of_upper` weakens the exponents of one
  quantity.
* `New.Data.lt_of_hasLogBound`, `New.Data.le_of_hasLogBound`, `New.Data.nat_lt_of_hasLogBound`,
  `New.Data.nat_le_of_hasLogBound`: an upper exponent of `F` below a lower exponent of `G` gives
  `F < G`, and so also `F ≤ G`. The comparison of exponents is a default argument, a linear problem
  in `log x`, `log x₁`, `log b`, `log log b`, `log log x₁` and `New.Parameters.constantBound` that
  `grind` decides from `New.Data.scale_inequalities`. So `D.le_of_hasLogBound` or
  `D.nat_le_of_hasLogBound` alone proves such an inequality.
* `New.Data.k_add_t_add_one_le_halfGap`: at the end, inequalities and parities of the ranks `m`,
  `k`, `r`, `t`, `n j` and of `halfGap`.

Notions from other files:
* `New.Data P`: the data for the parameters `P = (q₀, d)`, with `q₀` a modulus and `d` a prime,
  among them the scales `x`, `x₁`, `b` (`D.natX`, `D.natX₁`, `D.natB` as natural numbers) with their
  logarithms `logX`, `logX₁`, `logB`, the ranks `m`, `r`, the exponent `s = D.towerExp` with
  `2 ^ s = m ^ 22` and the primes `p₀`, `p₁` (`D.levelPrime`).
* `D.q₁ = q₀ * towerDeg s`: the order of the root of unity that generates the number field
  `E = P.E s` over `K = ℚ(√-d)`; `P.q₂ s = (q₀ d) ^ (s + 6)` is a multiple of `q₁ d`.
* `D.weight`: the weight at the places `D.Φ`; it is `b` on the set `D.bPlaces` of `b`-places and
  `offWeight = a / x₁` elsewhere, where `a = x b`.
-/

noncomputable section

open _root_.Real _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.Finset.Nat _root_.NeZero

namespace New.Data

variable {P : Parameters} (D : Data P) {F G l l' c : ℝ} {A B : ℕ} {u : Bool}

/-! ### Upper and lower bounds, and the rules for arithmetic operations -/

/-! ### Comparing two quantities by their exponents -/

/-! ### Sizes of the derived parameters -/

/-- An upper exponent of the number `f` of infinite places of `E` is one of `#S` for every set `S`
of such places. -/
instance instHasLogUpperCastRealCardΦOfF {S : Finset D.Φ} [D.HasLogUpper D.f l] : D.HasLogUpper #S l :=
  D.hasLogUpper_of_le (card_le_univ S)

/-! ### Inequalities and parities of the ranks -/

attribute [grind] t gap

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.AdmissibleCombinations
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Graded lattices, integrality away from q and admissible combinations of translates

This file provides tools for the computations at the finite places of the seesaw. A grading
(`New.Grading`) presents a hermitian space `V` as `X` plus a string of `s` basis vectors, and
`New.gradedLatticeBasis` is an explicit basis of a lattice in it, unimodular when `N = π π̄`.
Integrality lemmas handle numbers integral away from `q` and `l`-adic units.
`New.Seesaw.IsAdmissibleCombination v A n d p B z` says that `z = ∑ r(x) v(x)` with `r` finitely
supported in `A`, denominator `d` away from `n`, and size `B` when `p` holds. Moved vacua
(translates of the vacuum vector of the Weil representation, moved by a finite unitary element) and
the values of the operators `V.schrodingerOp` attached to functions modulo `𝔪` are such
combinations of translates.

## Main definitions and results

* `New.Seesaw.integralAway`, `New.Seesaw.IsAdmissibleCoeffs`: complex numbers integral away from
  `n`, and finite families of coefficients with bounded denominator and, on demand, bounded size.
* `New.Seesaw.weightedTranslations`, `New.Seesaw.translations`: finite adelic vectors with given
  denominators away from `q`. They index the translates that may occur in a combination.
* `New.Seesaw.isUnimodular_gradedLatticeBasis_gram`: if `N = π π̄`, the Gram matrix of
  `New.gradedLatticeBasis` is hermitian and invertible over every subring.
* `New.Seesaw.exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix`: for `N > 0` the form is
  congruent over `ℂ` to a diagonal of signs, `(s + 1) / 2` of them negative.
* `New.Seesaw.IsAdmissibleCombination.bind`: substitution; denominators and sizes multiply. The
  rules for scalars, bilinear maps and pure tensors follow from it.
* `New.Seesaw.isAdmissibleCombination_weil_vacElem`,
  `New.Seesaw.isAdmissibleCombination_schrodingerOp`: moved vacua and the values of
  `V.schrodingerOp` are admissible combinations of translates.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with
  xᴴJx equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.gradedGram e N`: the Gram matrix of X plus a string of length s: the identity on X; string
  vectors a, b with a + b = s − 1 pair to 1, or to −N if a = b.
* `New.finMultiplier`: for g in the finite adelic unitary group `New.Gf`,
  Δ_f(g) = υ(det u)|det u|^(−1/2), with υ the splitting character of the Weil data and u a chosen
  invertible matrix with uÔⁿ = Ôⁿ ∩ g⁻¹Ôⁿ.
* `New.AutChar.HasWeight`: μ has weight e and tame part ψ: almost all residue characters ψ_w are
  trivial, and μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work. See
`Lib.ClassField.Global.CMSplittingCharacters` for sources.
-/

noncomputable section

/-!
## Lattices of graded spaces and admissible coefficients

* `New.Seesaw.IsSplitSquarefree`: `N = π π̄`, where `π` is a uniformiser at the places of `P` and a
  unit elsewhere, and no place of `P` has its conjugate in `P`.

Valuations `v` are multiplicative: `v x ≤ 1` means integral, and `exp (-1)` is the value at a
uniformiser.
-/

/-!
## A unimodular lattice basis and the signature of the graded Gram matrix

`New.gradedGram e N` is the Gram matrix of `X ⊕ Unit` (identity) plus a string of length `s`
(antidiagonal, with `-N` in the middle if `s` is odd), and `New.gradedLatticeBasis` is a basis of
a lattice in this space.
-/

/-! ## Integrality away from q and above a prime l -/

/-!
## Admissible combinations of vectors and their calculus

* `New.Seesaw.IsAdmissibleCombination.normUnit_smul`: clearing the denominator by rescaling.
-/

section AdmissibleComb

open _root_.Finsupp _root_.GRHReadable.Function _root_.Function

variable {α α' Z Z' : Type*} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z']
  (v : α → Z)

namespace New.Seesaw.IsAdmissibleCombination

variable {v} {A : Set α} {A' : Set α'} {n d : ℕ} {p : Prop} {B : ℝ} {z : Z}

/-- Let `z` be an admissible combination of the `v x`, `x ∈ A`, with denominator `d` away from `n`,
and let `l` be a prime coprime to `n`. Then `d z` lies in every module `M` that contains these `v x`
over `New.embValRing`, the ring of complex numbers whose image under the chosen homomorphism
`ιₚ : ℂ → ℂ_l` is integral. -/
lemma smul_mem (hz : IsAdmissibleCombination v A n d p B z) {l : ℕ} [Fact l.Prime] [PadicPlace l]
    (hl : l.Coprime n) {M : Submodule embValRing Z} (hv : ∀ x ∈ A, v x ∈ M) : (d : ℂ) • z ∈ M := by
  obtain ⟨r, hr, rfl⟩ := hz
  simp only [smul_sum, smul_smul]
  exact sum_mem fun x hx ↦
    M.smul_mem ⟨d * r x, hr.integral x l hl ιₚ⟩ (hv x (hr.support_subset x hx))

end New.Seesaw.IsAdmissibleCombination

end AdmissibleComb

/-!
## Moved vacua as admissible combinations

A translate of the vacuum moved by a finite unitary element is a multiple of a sum, over lattice
classes, of translates of the vacuum times roots of unity.
-/

/-!
## Values of `schrodingerOp` as admissible combinations

By finite Fourier inversion, the operator attached to a function modulo `𝔪` sends a vector to an
admissible combination of translates.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.LevelAndTwists
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weight bounds, the level N, and twists and m-fold twists for chains of lifts

The data `D` (`New.Data`) fix a CM field `E = D.E`, scales `x ≤ x₁ ≤ b`, a number `m` of lifts,
weights `κ` and `κ_j = D.liftWeight j` at the infinite places and a level `N`. The file bounds the
weight `κ` (`New.Data.weight`) and the numbers `κ_s` (`New.Data.shiftedWeight`,
`New.Data.liftWeight`). For a chain of lifts one takes powers `ϑ ^ j` of an m-fold twist `ϑ`, whose
powers of exponent `1, …, m` are all twists.

## Main definitions and results

* `New.Data.targetParameter`: the row parameter, a sequence of integers at each infinite place.
  `New.Data.targetParameter_eq` writes its later entries as `Δ / 2 - κ_j`.
* `New.Data.logLevelTarget`: the logarithm of the lower end of the range for the level, between
  `m log b` and `24 m log b`. `New.Data.log_N_mem_Icc_logLevelTarget` puts `log N` within `√(log b)`
  above it, so `log N` lies between `m log b` and `30 m log b`. `New.Data.N_modEq_one` gives `N ≡ 1`
  modulo `New.Data.cyclotomicConductor`.
* `New.Data.TameChar`, `New.Data.Twist`: characters of `U(1)(𝔸)` of weight `0` with tame part
  `tamePart` supported on a finite set `Q` of places; a twist has `tamePart w ≠ 1` on `Q`.
* `New.Data.untwistedLiftChar`, `New.Data.liftChar`: the characters `μ_j⁰` and `μ_j⁰ ϑ` of weight
  `-κ_j`.
* `New.Data.MFoldTwist`: twists whose powers of exponent `1, …, m` are twists
  (`New.Data.MFoldTwist.powTwist`).
* `New.Data.chainChar`: the character `μ_j⁰ ϑ ^ j` of lift `j` of a chain. It is given by
  `New.Data.liftChar` applied to `ϑ ^ j` and `j`.

Notions from other files:
* `New.Data.weight`: the weight `κ` of an infinite place of `E`. It is `b = a / x` at the
  `b`-places, which form a chosen finite set `D.bPlaces`, and `a / x₁` at the others; `a = x b`.
* `New.Data.shiftedWeight`, `New.Data.liftWeight`: `D.shiftedWeight i σ` is `κ_s = κ + (s + 1/2) Δ`
  at `s = i / 2`, and `D.liftWeight j σ` is `κ_j`; the gap is `Δ = D.gap = 2 * D.halfGap`.
* `New.Data.HasLogBound`: `D.HasLogBound u F l` is `|F| ≤ exp l` if `u` is true (`D.HasLogUpper`)
  and `exp l ≤ F` if `u` is false (`D.HasLogLower`).
* `New.AutChar`: the group of automorphic characters of `U(1)(𝔸)`.
* `New.AutChar.HasWeight`: `μ.HasWeight e ψ` says that the character `μ` has weight `e` and tame
  part `ψ`, that is, almost all residue characters `ψ_w` are trivial and
  `μ(u) = ∏_v u_v ^ e(v) * ∏_w ψ_w(u mod w)` whenever `u` has integral finite part.
-/

noncomputable section

/-! ## Bounds for the weights κ and κ_j -/

section Weights

open _root_.Real _root_.GRHReadable.Set _root_.Set

namespace New.Data

variable {P : Parameters} (D : Data P) {j : ℕ} (σ : D.Φ)

/-- For `i ≤ 4 m` the shifted weight `D.shiftedWeight i σ = κ + (i + 1) Δ / 2` lies between `κ` and
`κ + x⁴²`, where `κ = D.weight σ` and `Δ / 2 = D.halfGap` is half the gap. -/
lemma shiftedWeight_mem_Icc {i : ℕ} (hi : i ≤ 4 * D.m) (σ : D.Φ) :
    (D.shiftedWeight i σ : ℝ) ∈ Icc (D.weight σ : ℝ) (D.weight σ + D.x ^ 42) := by
  have h_gap : ((4 * D.m + 1) * D.halfGap : ℝ) ≤ D.x ^ 42 := D.le_of_hasLogBound
  have hi_real : (i : ℝ) ≤ 4 * D.m := mod_cast hi
  rw [shiftedWeight]
  push_cast
  exact ⟨le_add_of_nonneg_right (by positivity), by grw [hi_real, h_gap]⟩

/-- For `j ≤ 2 m` the shifted weight `κ_j = D.liftWeight j σ` is at most `κ + x⁴²`, with
`κ = D.weight σ`. -/
lemma liftWeight_le_weight_add {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ) :
    (D.liftWeight j σ : ℝ) ≤ D.weight σ + D.x ^ 42 :=
  (D.shiftedWeight_mem_Icc (by omega) σ).2

end New.Data

end Weights

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.Sizes
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sizes of the data

This file proves size estimates for admissible data `D : Data P`: for the scales, the ranks, the
field and the primes. The table recalls the main sizes, including those proved in the imported
files. Each quantity has bounds `exp l ≤ F` and `|F| ≤ exp l'` that instance search finds and
carries through sums, products and powers; `le_of_hasLogBound` proves `F ≤ G` by comparing the upper
exponent of `F` with the lower exponent of `G`, using the inequalities between the scales.

| quantity | size proved | degree in `x` |
|---|---|---|
| `s`, `l₀` | `s ≤ 32 log x`, `27 s < l₀ ≤ 81 s` | `0` |
| `log x₁`, `log b` | `(log x₁)⁶ ≤ log b`, `(log b)¹⁰⁰ ≤ x` | `≤ 1 / 100` |
| `m` | `[√x, 2 √x]` | `1 / 2` |
| `k`, `r`, `t` | `r` in `[x⁵, 3 x⁵]`, `k ≤ r ≤ 2 k`, `t = 5 r` | `5` |
| `n_m` | `k + m (t + 1)` | `11 / 2` |
| `2 ^ s`, `f`, `q₁` | `x¹¹ ≤ m ^ 22 = 2 ^ s ≤ f ≤ q₁ ≤ x¹²` | `11`; the upper bound is rounded up |
| `rootDisc`, `1 / Ω` | `[x¹⁰, x¹²]`, `[1, x¹³]` | `11`; the bounds are rounded |
| the gap `Δ = D.gap` | `2 r⁸` | `40` |
| `x₁` | `x ^ 10⁶ ≤ x₁` | at least `10⁶` |
| `b`, `a = x b`, the weights `κ` | `x₁ ^ 10⁶ ≤ b`, `a / x₁ ≤ κ ≤ b` | |
| `M = p₀ p₁` | `[b²⁰, b²²]` | |
| `N` | `log N` in `[m log b, 30 m log b]` | |

Notions from other files:
* `Data P`: admissible data over the parameters `P`; among its fields are the logarithms `logX`,
  `logX₁`, `logB` of the scales `x`, `x₁`, `b`, the numbers `m`, `r`, `towerExp` (the `s` of the
  table), the primes `levelPrime 0`, `levelPrime 1` and the level `N`.
* `D.E`: the CM field `K(ζ_{q₁})` over `K = ℚ(√-d)`, with `D.f` infinite places and root
  discriminant `rd_E = D.rootDisc`.
* `P.bigOmega s`: the real number `Ω = exp (γ - Re L'/L(1, χ_K)) · 2π / rd_E`.
-/

namespace New.Data

open _root_.Real _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Parameters

variable {P : Parameters} (D : Data P)

/-! ### Scales and the exponent of the tower -/

/-! ### Ranks and invariants of the field

The numbers `m`, `k` are even and `r`, `t` are odd by the imported lemmas `m_even`, `k_even`,
`r_odd`, `t_odd`; hence every `n_j = k + j (t + 1)` is even (`New.Data.n_even`). -/

/-! ### Weights

The bounds `a / x₁ ≤ κ ≤ b` and `κ + x⁴² ≤ 2 b` for the weight `κ = D.weight σ` are the imported
lemmas `weight_mem_Icc`, `weight_le_b` and `weight_add_x_pow_le_two_mul_b`; those for the sequence
`D.shiftedWeight` are `shiftedWeight_mem_Icc` and `log_shiftedWeight_le`. -/

/-! ### Primes, levels and the number `Ω`

The bound `b²⁰ ≤ M ≤ b²²` is `M_mem_Icc`; the range for the level is `logLevelTarget_mem_Icc`,
`log_N_mem_Icc_logLevelTarget` and `log_N_mem_Icc`. How the three primes split in `E` is in
`New.Parameters.star_mem_iff_notMem`, `New.Parameters.intValuation_eq_of_mul_star` and
`New.Data.q_eq_levelPrime`. -/

/-- Each of the two prime factors `p₀ = D.levelPrime 0`, `p₁ = D.levelPrime 1` of the number
`M = p₀ p₁` of admissible data exceeds `b²` and is smaller than the prime `N` (the level). -/
lemma levelPrime_mem_Ioo (i : Fin 2) : (D.levelPrime i : ℝ) ∈ Ioo (D.b ^ 2) D.N :=
  ⟨D.lt_of_hasLogBound, D.lt_of_hasLogBound⟩

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Columns
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Levels of the chain, chain data, and the composite lift

The map `New.Data.compositeLift` on source forms is built from chains of `m` theta lifts
`X_0 → X_1 → ⋯ → X_m` between definite unitary groups, followed by restriction to the block `Y_m` of
one rank less. Here `X_j` is an index set of `𝗇_j = k + j(t + 1)` elements. The weight at stage `j`
is given by the column numbers `New.Data.columnCount` and the determinant exponents
`New.Data.lastEntry`. This file defines the levels and spaces of forms of the stages, the
restriction from `X_m` to `Y_m`, the kernels of the lifts, the glued datum at `N` in the
Schrödinger model, and chain data.

## Main definitions and results

* `New.Data.restrictedChain`: ∑_x Ψ(x) · (chain with the data of x), then `New.Data.restrictToY`.
* `New.Data.IsChainDatum`, `New.Data.compositeLift`: chain data, and the same map for the data glued
  above `N` in each double lift.

Notions from other files:
* `New.classAut`: `classAut Γ K g` is Γ ∩ gKg⁻¹, the stabiliser in Γ of the coset gK; here
  Γ = `stdRatPoints` is the rational unitary group of the standard definite space `New.stdSpace`,
  inside the finite adelic group.
* `New.Data.n`: The rank 𝗇_j = k + j(t + 1) of X_j.
* `New.Data.columnCount`: The number of columns of height h < 𝗇_j at the infinite place τ in the
  weight on X_j; it does not depend on j. For h = 1 it is `D.a` at the places in `New.Data.aPlaces`
  and 0 elsewhere; for h = k ≠ 1 it is κ_1(τ) − ⌊𝗇_1 / 2⌋, with κ_j = `D.liftWeight j`; for h > k
  with h ≡ k mod t + 1 it is `D.gap` − (t + 1); otherwise it is 0.
* `New.chain` (in `New.UpperBound.Objects.LiftChains`): the composite of the first `j` theta lifts.
* `New.Data.chosenLevel` (in `New.UpperBound.Objects.LiftChains`): the integral elements that
  reduce to `1` at every chosen place, that is, at every prime divisor of `D.piM`.

## Relation to the literature

This file sets up the objects of the upper bound. Related work is listed with the results on them,
in `New.UpperBound.Divisibility.LocalDivisibility`, `New.UpperBound.Seesaw.SeesawIdentity` and
`New.UpperBound.Divisibility.ValuationAtLevel`.
-/

noncomputable section

/-!
## The glued datum at `N` in the Schrödinger model

For a set `P` with one place of each conjugate pair above `N`, functions of matrices at `P` define
operators on finite data (`IsSplitLevel.schrodingerOpAt`). For a double lift, the seesaw produces
the sum of translates `doubleLiftGluing`; read in the model at any such `P`, this sum is the glued
datum, with no constant.
-/

/-!
## Levels, spaces of forms and branching along the chain

* `New.Data.IsBranchingMap`: the properties of an integral branching matrix from `X_m` to `Y_m`.
  It intertwines the actions up to the character with exponents `New.Data.branchExponent`. Its
  operator norm is bounded, and over `ℂ` it spans the equivariant maps.

A weight is a pair `(κ, e)`: `κ τ h` counts the columns of height `h` of the diagram at `τ`, and
`e τ` is the power of the determinant (`New.weylRep`).
-/

section ColumnDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Ideal _root_.Ideal _root_.Fintype

namespace New.Data

variable {P : Parameters} (D : Data P) (j : ℕ) {w : FinPlace D.E}

/-! ### The primes dividing `π` -/

/-- The number of primes of E dividing π = `D.piN` (the set `D.piNPlaces`) equals `D.f`, the number
of infinite places of E. -/
lemma card_piNPlaces : #D.piNPlaces = D.f := by
  -- The infinite places are in bijection with the finite places containing both `π` and `N`.
  obtain ⟨e⟩ : Nonempty (D.Φ ≃ {w : FinPlace D.E // D.piN ∈ w.asIdeal ∧ ↑D.N ∈ w.asIdeal}) :=
    P.nonempty_infinitePlace_equiv_finPlace D.N_modEq_one D.piN_mul_star_eq_N_mul_one
      D.N.coprime_one_right
  simpa [and_iff_left_of_imp (D.isSplitLevel_piNPlaces.natCast_level_mem _), ← mem_piNPlaces] using
    e.cardinal_eq.symm

/-! ### The level of stage `j` -/

/-! ### Source forms and smooth forms -/

/-! ### Restriction of forms from `X_m` to `Y_m` -/

end New.Data

end ColumnDefs

namespace New.Data

/-!
## Kernels of the lifts of source forms, translated data and combinations of chains

* `New.Data.liftKernel`: the kernel of lift j + 1, built from `New.thetaKernel`.
* `New.Data.Translations`, `New.Data.translateDatum`: tuples of translations, and the translated
  vacua they define.
* `New.Data.restrictedChain`: a combination of chains with such data, restricted to `Y_m`.
-/

section LiftKernelDefs

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (j : ℕ)

/-- Tuples (x_j) of finite adelic matrices with rows X_{j+1} and columns X_j, the translations
that define the data of a chain. -/
abbrev Translations : Type := ∀ j : ℕ, D.X (j + 1) × D.X j → 𝔸f D.E

/-- The j-th datum of the tuple x: the normalised vacuum `New.Parameters.intVacuum` of Hom(X_j,
X_{j+1}) translated by the finite Heisenberg operator of x_j. -/
def translateDatum (x : D.Translations) (j : ℕ) : (D.homX j).finitePart :=
  (D.homX j).heisenbergFinPart (x j) ⟨P.intVacuum (homX j), SMulMemClass.smul_mem _ (by simp)⟩

/-- The linear map ∑_x Ψ(x)·C_x from algebraic forms of stage 0 to stage j, where C_x is the chain
(`New.chain`) of j theta lifts with data Φ x. -/
abbrev chainCombination (Ψ : D.Translations →₀ ℂ)
    (Φ : D.Translations → ∀ i : ℕ, (D.homX i).finitePart) (j : ℕ) : D.FormX 0 →ₗ[ℂ] D.FormX j :=
  Ψ.sum fun x c ↦ c • chain (D.liftKernel ϑ) (Φ x) j

end LiftKernelDefs

/-!
## Chain data

A chain datum is a finitely supported function `Ψ` on tuples of translations, with conditions on
denominators, integrality and size, whose glued tensor `Glue φ♭` is jointly invariant. Here `φ♭` is
the combination `Ψ` of translates of the integral vacuum, and `Glue` applies to each double lift a
sum of translates with simple poles above `N` (`gluedDoubleLiftDatum`).
-/

section GoodDatumDefs

open _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.Space
open scoped _root_.GRHReadable.TensorProduct _root_.TensorProduct

variable {P : Parameters} {D : Data P} (ϑ : D.Twist)

/-- The gluing for the double lift `X_{2i} → X_{2i+1} → X_{2i+2}`: the sum `doubleLiftGluing` of the
translates of `v (2 i) ⊗ v (2 i + 1)`, with simple poles at the places `w ∣ π` in the first factor
and at their conjugates in the second. -/
noncomputable def gluedDoubleLiftDatum (v : ∀ j : ℕ, (D.homX j).finitePart) (i : ℕ) :
    (D.homX (2 * i)).finitePart ⊗[ℂ] (D.homX (2 * i + 1)).finitePart :=
  doubleLiftGluing (D.InitIndex (2 * i)) (D.X (2 * i + 1)) D.piNPlaces D.N
    (D.InitIndex (2 * i + 1 + 1))
    (v (2 * i) ⊗ₜ v (2 * i + 1))

/-- The tuples of translations that become integral at all places prime to `q` after multiplication
by the conjugate of `D.piM`. -/
def admissibleTranslations (q : ℕ) : Set D.Translations :=
  {t : D.Translations | ∀ j : ℕ, t j ∈ translations (D.X (j + 1) × D.X j) q (star ↑D.piM)}

variable (D) in
/-- The tensor of the translates of the integral vacuum by `t`, glued in each double lift. -/
noncomputable def gluedVacuum (t : D.Translations) : D.ChainTensor :=
  TensorChain.pure (D.gluedDoubleLiftDatum (D.translateDatum t)) (D.ϱ + 1)

/-- The tensor `φ♭ = ∑ x, Ψ x • ⊗ⱼ translateDatum x j`. -/
noncomputable def plainTensor (Ψ : D.Translations →₀ ℂ) : D.ChainTensor :=
  Ψ.sum fun (x : D.Translations) (c : ℂ) ↦ c • TensorChain.pure
    (fun i : ℕ ↦ D.translateDatum x (2 * i) ⊗ₜ D.translateDatum x (2 * i + 1)) (D.ϱ + 1)

/-- The glued tensor `φ^ch = Glue φ♭`, with `Glue` applied to each term of `φ♭`. -/
noncomputable def gluedTensor (Ψ : D.Translations →₀ ℂ) : D.ChainTensor :=
  Ψ.sum fun (x : D.Translations) (c : ℂ) ↦ c • D.gluedVacuum x

/-- The tuples of translations that vanish at all places prime to `q`. -/
def supportedTranslations (q : ℕ) : Set D.Translations :=
  {t | ∀ (j : ℕ) (i : D.X (j + 1) × D.X j) (w : FinPlace D.E), ↑q ∉ w.asIdeal → t j i w = 0}

/-- `Ψ` is a chain datum for the twist `ϑ`, a character of weight 0 whose tame part is non-trivial
exactly at the places of the finite set `ϑ.Q`. Let `q` be the product of their norms and `M` the
principal level `D.M`. The translations in the support of `Ψ` vanish at the places prime to `M q`
and lie in `admissibleTranslations q`; the values of `Ψ` are integral away from `q`, with
denominator `1`; if `ϑ.Q` is empty, then `∑ x, |σ (Ψ x)| ≤ M ^ (3 f m n_m²)` for every automorphism
`σ` of `ℂ`; and the glued tensor is jointly invariant. -/
structure IsChainDatum (Ψ : D.Translations →₀ ℂ) : Prop extends IsAdmissibleCoeffs
    (D.admissibleTranslations ϑ.normQ ∩ D.supportedTranslations (D.M * ϑ.normQ))
    ϑ.normQ 1 (ϑ.Q = ∅) (D.M ^ (3 * D.f * D.m * D.n D.m ^ 2)) Ψ where
  /-- The glued tensor is jointly invariant. -/
  isInvariant : (gluedTensor Ψ).IsInvariant ϑ

/-- The chain of double lifts of a form on `X_0`, as a linear function of the tensor of data. -/
noncomputable abbrev chainOfTensor (ϑ : D.TameChar) (φ : D.FormX 0) :
    D.ChainTensor →ₗ[ℂ] D.FormX (2 * D.ϱ + 2) :=
  TensorChain.lift (TensorChain.liftInPairs fun j : ℕ ↦ (D.liftKernel ϑ j).lift) φ (D.ϱ + 1)

/-- A weak chain datum: the coefficients `Ψ` of a jointly invariant sum of translates of the
integral vacuum. The conditions are those of a chain datum, but there is no gluing, the translations
need not vanish anywhere and may have denominators above `N`, and the size is at most
`exp (D.x ^ 60)` if `ϑ.Q` is empty. For a chain datum, both `φ♭` and the expansion of `Glue φ♭` have
this form. -/
structure IsWeakChainDatum (Ψ : D.Translations →₀ ℂ) : Prop extends
    IsAdmissibleCoeffs (D.admissibleTranslations (ϑ.normQ * D.N)) ϑ.normQ 1 (ϑ.Q = ∅)
      (Real.exp (D.x ^ 60)) Ψ where
  /-- The tensor `∑ x, Ψ x • ⊗ⱼ translateDatum x j` is jointly invariant. -/
  isJointlyInvariant : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
    (fun x : D.Translations ↦ Ψ x • .id) D.translateDatum

end GoodDatumDefs

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Size.ShortColumns
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Prime-by-prime divisibility measures; short forms span the ramified source forms

This file defines numbers that measure, prime by prime, how divisible the chain of theta lifts on
source forms must be, and shows that short algebraic forms span. `New.AlgForm` is the space of
algebraic forms of weight (κ, e) on the definite unitary group of `New.stdSpace`, with right
translation `New.algFormRep`. The source forms `New.Data.SourceForm` form its subspace fixed by
`New.Data.levelX` 0. `New.Data.piNPlaces` is the set of the f primes dividing π, where ππ̄ = N and f
is the number of infinite places of E. Short forms span at a free level.

## Main definitions and results

* `New.Data.localPrimeSum`: the exponent asked at p for a height y at an infinite place σ.
* `New.Data.localPrimeSumTotal`, `New.Data.gain`: the sum of these exponents over all infinite
  places, and the total exponent asked of the m lifts.
* `New.IsShort`: the values of a form are p-adically integral, and their conjugates under Aut(ℂ)
  have squared norm at most B.
* `New.span_isShort_eq_top`: at a free level K ≤ `New.stdLevel` the short forms span, for an
  explicit B.
* `New.Data.scalingGenerator`: for w ∣ π a scaling z_w at w (`New.Data.IsScalingAt`) of order N − 1
  modulo w.
* `New.Data.ramifiedSourceForms`: the source forms whose translates by the powers of each z_w have
  mean 0; `New.Data.ramifiedSourceForms_eq_range`: they are the image of ∏_{w∣π} (1 − z_w).
* `New.Data.span_isShort_ramifiedSourceForms_eq_top`: the short ramified source forms span the
  ramified source forms.

Notions from other files:
* `New.Parameters`: The fixed parameters: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a
  prime `d` with `d ≡ q₀/2 - 1 mod q₀`.
* `New.weylGauge`: The gauge of ξ at g: the largest p-adic absolute value of a coordinate of
  g⁻¹·ι(ξ), with g⁻¹ acting in weight (κ, e).
* `New.weylNormSq`: The squared norm ξ* G ξ for the integer Gram matrix G = `New.weylGram`.
* `New.Data.chosenLevel`: The principal congruence subgroup of level `New.Data.piM`, whose prime
  divisors are the chosen places.

## Role in the proof

The exponents are used in `New.UpperBound.Divisibility.LocalDivisibility`, the short forms in
`New.Reduction.ShortAndEnough` and `New.Determinant.AuxiliaryForms.SpanningForms`.
-/

noncomputable section

/-!
## Prime-by-prime measures of the divisibility asked of the lifted map

The infinite places of E form the group (ℤ/q₁)^×, where q₁ = `New.Data.q₁` is a multiple of q₀. The
a-places (`New.Data.aPlaces`) are the places whose class is 1 modulo q₀; the b-places
(`New.Data.bPlaces`) are a set of places of class −1 modulo q₀, part of the data. The numbers m (of
lifts), k, x, x₁, b and the long order a = xb (`New.Data.a`) are those of `New.Data`.

* `New.Data.IsSmallNonsplit`, `New.Data.IsPlusMinusOneModLifts`, `New.Data.IsExceptional`: the
  classes of primes in the local proof; `New.Data.ceilLogLifts`: the base-p logarithm of m, rounded
  up.
-/

namespace New.Data

variable {P : Parameters} (D : Data P) (p : ℕ)

/-- The prime sum s_p(y, σ) = v(π_p) ∑_{e ∈ I_p} (y/p^e − w(u(−p^e) σ))⁺. Here v(π_p) is
`New.piPrimeValuation` (1/2 if p = d, and 1 otherwise), I_p is `New.positivePartnerExponents` (the
odd numbers if p is inert, all e ≥ 1 if p = d, none if p splits), and w is `New.Data.weight` (b on
the set `New.Data.bPlaces`, a/x₁ elsewhere). The infinite places form the group (ℤ/q₁)^×, with
q₁ = `New.Data.q₁`; u(ν) = `New.Data.placeOfInt` ν is the place given by the class of ν if ν is
prime to q₁, and the identity place otherwise. -/
def localPrimeSum (y : ℝ) (σ : D.Φ) : ℝ := piPrimeValuation P.d p *
  ∑' e : ℕ, if e ∈ positivePartnerExponents P.d p then
    (y / p ^ e - D.weight (D.placeOfInt (-p ^ e) * σ))⁺ else 0

/-- The total F(p) = ∑_σ s_p(w(σ), σ) of the prime sums s_p = `New.Data.localPrimeSum` p over the
infinite places σ, with w = `New.Data.weight`. -/
def localPrimeSumTotal : ℝ := ∑ σ : D.Φ, D.localPrimeSum p (D.weight σ) σ

/-- The divisibility asked of the chain of m lifts at p: gain(p) = m(∑_τ s_p(a, τ) + k F(p)). The
sum runs over the a-places τ (`New.Data.aPlaces`, the infinite places of class 1 modulo q₀), s_p is
`New.Data.localPrimeSum` p and F(p) is `New.Data.localPrimeSumTotal` p. -/
def gain : ℝ := D.m * (∑ τ ∈ D.aPlaces, D.localPrimeSum p D.a τ + D.k * D.localPrimeSumTotal p)

open scoped _root_.Classical in
/-- The unit of the allowed losses at a non-split p < x₁: f a (log b)²/p, times m if p ≡ ±1 modulo
m. -/
def loss : ℝ := D.f * D.logB ^ 2 * (D.a / p * (if D.IsPlusMinusOneModLifts p then D.m else 1))

/-- The natural number ν_p = 𝔯f(n_m + 𝔯), with 𝔯 = `New.Data.ceilLogLifts` p and f the number of
infinite places of E. Here n_j = k + j(t + 1) (`New.Data.n`) is the rank of the space X_j of stage
j, and m is the number of lifts. -/
def transferExponent : ℕ := D.ceilLogLifts p * D.f * (D.n D.m + D.ceilLogLifts p)

/-- The natural number j_p = ⌈2mfa/p⌉, with f the number of infinite places of E. -/
def collisionExponent : ℕ := ⌈(D.m * (2 * D.f * D.a / p) : ℝ)⌉₊

/-- A collision outside ev: e lies in I_p = `New.positivePartnerExponents`, and both τ and its
product with the place named by −p^e are a-places not in ev. -/
def IsCollision (ev : Finset D.Φ) (τ : D.Φ) (e : ℕ) : Prop :=
  e ∈ positivePartnerExponents P.d p ∧ τ ∈ D.aPlaces \ ev ∧
    D.placeOfInt (-p ^ e) * τ ∈ D.aPlaces \ ev

open scoped _root_.Classical in
/-- The sum of a/p^e over all pairs (τ, e) that are collisions outside ev
(`New.Data.IsCollision`). -/
def collisionSum (ev : Finset D.Φ) : ℝ :=
  ∑ τ : D.Φ, ∑' e : ℕ, if D.IsCollision p ev τ e then (D.a / p ^ e : ℝ) else 0

end New.Data

/-!
## Short forms and the ramified source forms

* `New.Data.finrank_ker_ramifyingOp_le`: the kernel of ∏_{w∈s} (1 − z_w) has dimension at most
  #s/(N − 1) times the dimension of the source forms.
* `New.Data.isShort_ramifyingOp`: ∏_{w∈s} (1 − z_w) keeps integrality and at most multiplies the
  squared-norm bound by 4^#s.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Submodule _root_.GRHReadable.New.Space _root_.GRHReadable.New.Rows _root_.Matrix.Norms.L2Operator _root_.MvPolynomial

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

/-! ### Short forms -/

namespace Data

open _root_.Representation _root_.Module _root_.Matrix.Module _root_.Valued _root_.GRHReadable.Subgroup _root_.Subgroup

/-! ### The levels and the scaling generators at the primes dividing `D.piN` -/

/-- Neither a place `w` above the prime `D.N` nor its conjugate is a chosen place
(`New.Data.IsChosen`), as the chosen places lie above the smaller primes `D.levelPrime i`. -/
lemma not_isChosen_of_N_mem {P : Parameters} (D : Data P) {w : FinPlace D.E}
    (hw : ↑D.N ∈ w.asIdeal) :
    ¬D.IsChosen w ∧ ¬D.IsChosen (star w) := by
  -- A chosen place has norm a prime `D.levelPrime i < D.N`; `w` and `star w` have norm `D.N`.
  have h_norm : w.q = D.N := P.q_eq_of_modEq_one D.N_modEq_one hw
  have h_not_chosen (u : FinPlace D.E) (hu : u.q = D.N) (h_chosen : D.IsChosen u) : False := by
    obtain ⟨i, -, h_above⟩ := D.isChosen_iff.1 h_chosen
    have h_lt : D.levelPrime i < D.N := Nat.cast_lt.1 (D.levelPrime_mem_Ioo i).2
    have h_eq : D.levelPrime i = D.N := by rw [← D.q_eq_levelPrime h_above, hu]
    exact h_lt.ne h_eq
  exact ⟨h_not_chosen w h_norm, h_not_chosen (star w) (by rw [q_star, h_norm])⟩

/-! ### Ramified source forms -/

end Data

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Sharpness.NearPairs
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Near pairs of `b`-places and the losses in the sharpness bound

This file studies places at a prime `p` that does not split in `K = ℚ(√-d)`, their partners, and the
`b`-places among them. A near pair is a `b`-place whose partner at an exponent `e < l₀ / 2` in `I_p`
is a `b`-place; `I_p` is the set of odd numbers, or of all `e ≥ 1` if `p = d`. For non-split `p ≤ k`
the `b`-places are sparse along the powers `(-p) ^ j` with `j < l₀`. For `p = d` there are no near
pairs. Writing `v` for the `p`-adic valuation, the file then bounds the losses in the sharpness
bound: for `p ≤ k` the terms of the sums `R_τ = D.partnerMinSum p τ` not coming from a near pair are
covered by `v(B)` for a product `B` of consecutive integers.

Notions from other files:
* `New.Data P`: the data over the parameters `P = (q₀, d)`, with the size parameters `b`, `x`, `x₁`,
  `k`, the exponent `s` and the group `D.Φ` of infinite places of the field `E`.
* `l₀ = New.l₀ D.towerExp`: the least power of `3` above `27 s`, where `2 ^ s = m ^ 22`.
* `D.bPlaces`, `D.weight`: the set of `b`-places and the weight `κ` of a place, equal to `b` at the
  `b`-places and to `a / x₁` elsewhere, where `a = x b`.
* `D.placeOfInt ν`: the place named by the integer `ν`; the partner of `τ` at the exponent `e` is
  `P.partner D.towerExp p e τ = D.placeOfInt (-p ^ e) * τ`.
* `P.placeClass`: the class of a place modulo a divisor of `q₁ = towerDeg s * q₀`.
* `chiK d`: the character `χ_K = (· / d)`; `p` does not split in `K` if `χ_K(p) ≠ 1`.
* `positivePartnerExponents d p`, `piPrimeValuation d p`, `gammaPrime d p`: the set `I_p`, which is
  empty if `p` splits, and the numbers `v(π_p)` and `γ_p = v(π_p) ∑_{e ∈ I_p} p⁻ᵉ`.

## Main definitions and results

* `New.Data.summable_posPart_sub_weight`: the series in the predicted valuation `S_p` converges.
* `New.Data.notMem_bPlaces_of_two_partners`: sparseness of the `b`-places along the powers of `-p`.
* `New.Data.IsNearPair.exponent_unique`, `New.Data.IsNearPair.eq_and_eq_of_partner_eq`,
  `New.Data.IsNearPair.end_ne_start`: for non-split `p ≤ k` no place occurs twice among the starts
  and ends of near pairs; two pairs that share a place contradict sparseness.
* `New.Data.lossProduct`: a product `B` of `n♯ = ⌈6 b / k⌉` consecutive integers, the last ones up
  to `l` if `n♯ ≤ l`, with `v(n♯!) ≤ v(B)` and `v(l!) ≤ v((l - n♯)₊!) + v(B)`.
* `New.Data.mul_sum_weight_sub_localPrimeSumTotal`: `γ_p |κ| - S_p = v(π_p) ∑ R_τ`, where `|κ|` is
  the sum of the weights.
* `New.Data.partnerMinSum_le`, `New.Data.error_le_padicValNat_lossProduct`: for `p ≤ k` the terms of
  `R_τ` other than that of a near pair are covered by `v(B)`.

## Relation to the literature

Legendre's formula for `v(n!)` is classical.
-/

open _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.New.Parameters

namespace New.Data

variable {P : Parameters}

/-! ## Partners of places at a non-split prime

For `p = d` a place and its partner lie in different classes modulo `q₀`. For a non-split `p ≤ k`
the `b`-places are sparse along the powers of `-p`.
-/

/-- If the place `-p ^ e σ` has the same class modulo `q₀` as the place `σ`, then `p` is not the
prime `d` with `K = ℚ(√-d)`. The infinite places of `E` form the group `(ℤ/q₁)ˣ`. -/
lemma ne_d_of_placeClass_eq (D : Data P) {p e : ℕ} {σ : D.Φ}
    (h_class :
      P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) (D.placeOfInt (-p ^ e) * σ) =
        P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) σ) :
    p ≠ P.d := by
  -- For `p = d` the hypothesis says `-d ^ e = 1` modulo `q₀`, which `d_pow_ne_neg_one` excludes.
  rintro rfl
  have h_coprime_d_q₀ : IsCoprime (P.d : ℤ) P.q₀ :=
    (P.coprime_q₁_d 0).coprime_mul_right.symm.cast
  have h_eq_one : ((-(P.d : ℤ) ^ e : ℤ) : ZMod P.q₀) = 1 := by
    simpa [Units.ext_iff, placeClass_placeOfInt h_coprime_d_q₀.pow_left.neg_left] using h_class
  exact d_pow_ne_neg_one e (by simpa [neg_eq_iff_eq_neg] using h_eq_one)

/-- The series of `(y / p ^ e - κ(-p ^ e σ))⁺` over `e ∈ I_p = positivePartnerExponents P.d p` (the
odd numbers if `p` is inert, all `e ≥ 1` if `p = d`, none if `p` splits) converges; `κ = D.weight`
is the weight of a place. -/
lemma summable_posPart_sub_weight (D : Data P) (p : ℕ) [Fact p.Prime] (y : ℝ) (σ : D.Φ) :
    Summable fun e : ℕ ↦ if e ∈ positivePartnerExponents P.d p then
      (y / p ^ e - D.weight (D.placeOfInt (-p ^ e) * σ))⁺ else 0 := by
  -- Compare with the series of the norms of `y / p ^ e` over the same `e`.
  refine (hasSum_div_pow_positivePartnerExponents P.d p y).summable.norm.of_norm_bounded
    fun e ↦ ?_
  -- The bound at each `e` is `(y / p ^ e - κ)⁺ ≤ |y / p ^ e|`, as `κ ≥ 0`.
  split_ifs
  · rw [Real.norm_of_nonneg (posPart_nonneg _), posPart_def]
    exact sup_le ((sub_le_self _ (cast_nonneg _)).trans (le_norm_self _)) (norm_nonneg _)
  · simp

/-! ## Near pairs -/

end New.Data

/-! ## The losses allowed in the sharpness bound -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Vacuum.Scale
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.hasLogBound_add _root_.GRHReadable.New.Data.hasLogBound_mul _root_.GRHReadable.New.Data.hasLogBound_natCast _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundCastRealAHAddLogBLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealHAddNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHMulNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHPowNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHalfGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundCastRealLevelPrimeHMulIteEqBoolTrueOfNatLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealNMHAddHMulOfScientificTrueLogXIteEqBoolOfNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTowerDegTowerExpHAddHMulOfNatLogXIteEqBoolTrueHDivLogLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundExp _root_.GRHReadable.New.Data.instHasLogBoundHDivRealHAddOfInv _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatHMulCast _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatOfNatTowerExp _root_.GRHReadable.New.Data.instHasLogBoundLogBLog _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundLogX₁Log _root_.GRHReadable.New.Data.instHasLogBoundOfNatReal _root_.GRHReadable.New.Data.instHasLogBoundOfNatRealIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundPiIteRealEqBoolTrueOfNat _root_.GRHReadable.New.Data.instHasLogBoundSqrtHDivRealOfNat _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instHasLogLowerInvRealNegOfHasLogUpper _root_.GRHReadable.New.Data.instHasLogUpperAbsReal _root_.GRHReadable.New.Data.instHasLogUpperCastRealCardΦOfF _root_.GRHReadable.New.Data.instHasLogUpperCastRealTowerExpLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperConstantBoundLogLogB _root_.GRHReadable.New.Data.instHasLogUpperInvRealNegOfHasLogLower _root_.GRHReadable.New.Data.instHasLogUpperLogHMulRealOfHAddAbs _root_.GRHReadable.New.Data.instHasLogUpperLogHPowRealNatOfHMulCast _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The scale of the Taylor series of a vector

* `New.Space.jet_jetSeries_of_isHomogeneous`: the derivative of the Taylor series along a
  homogeneous polynomial is a theta value times a power of the scale.
* `New.Parameters.norm_periodFactor_mul_daggerForms_le_one`: the scaled linear form of a vector `y`
  is integral at `p` if `α⁻¹ y` is integral above `p`.
* `New.Parameters.norm_jetScale_sq`: the modulus of `jetScale`, from the area of the CM lattice and
  the formula of Chowla and Selberg.

The period scale is `jetScale` times an integer `π_M` of `K` of norm `M`. The statements with this
factor are `New.Data.norm_conj_piMBar_mul_jetScale_sq` and
`New.Data.norm_taylorScale_eq_one_of_not_dvd`.

The statements use these notions:
* `jetSeries a f`: the Taylor series of the theta function of `f`, with variables scaled by `a`;
  `jet R Q F` is the derivative at zero of the series `F` along the polynomial `Q`.
* `daggerForms u j`: the coefficients in `ℂ_p` of the linear form `z ↦ y† z` of the vector
  `y = u j`; at a pair `(v, i)` of an infinite place and a coordinate the coefficient is the image
  in `ℂ_p` of the complex conjugate of `Φ_v (y i)`, with `Φ_v` the embedding chosen at `v`.
* `periodFactor`: the complex number `vacuumRoot / chowlaSelbergUnit`, where `vacuumRoot` is a root
  of the inverse of the value `chiFin α` of a character at the idele `α` and the denominator is a
  unit at every `p`-adic place; `jetScale` is `periodFactor * √(2π / √d) / cmPeriod`, where
  `cmPeriod * 𝓞_K` is the lattice of the CM curve of the field `K = ℚ(i√d)`.

## Relation to the literature

The modulus of `jetScale` is computed from the formula of Chowla and Selberg,
`New.CMLattice.chowla_selberg`.
-/

open _root_.NumberField _root_.ComplexConjugate _root_.MvPolynomial

namespace New

namespace Parameters

/-- Let `y = u j` be a vector over the field `E = P.E s` of the parameters at the index `s`, a
cyclotomic extension of `K = P.K = ℚ(i√d)`, and `α = P.α s` their idele. Let `ιₚ : ℂ → ℂ_p` be the
ring homomorphism chosen by `PadicPlace p`. For a pair `x = (v, i)` of an infinite place of `E` and
a coordinate, `daggerForms u j x` is the image under `ιₚ` of the complex conjugate of `Φ_v (y i)`,
with `Φ_v : E → ℂ` the embedding that the CM type chooses at `v`. If the finite adelic vector
`α⁻¹ y` (`finiteImage (u j)`) is integral at all places above `p` (`integralAfter 1`), then the
product of `ιₚ periodFactor` and this coefficient has norm at most one. -/
lemma norm_periodFactor_mul_daggerForms_le_one {P : Parameters} {s : ℕ} {n : Type} {p : ℕ}
    [Fact p.Prime] [PadicPlace p] {J : Type} {u : J → n → P.E s} {j : J}
    (h_integral :
      finiteImage (u j) ∈ integralAfter (1 : 𝓞 P.K) fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal)
    (x : InfinitePlace (P.E s) × n) :
    ‖ιₚ (P.periodFactor s) * daggerForms u j x‖ ≤ 1 := by
  -- The norm in question is that of the coordinate `x.2` of `α⁻¹ y` at the place given by `x.1`.
  let σ : P.E s →+* ℂ_[p] := weightEmbedding ιₚ x.1
  have h_int : ‖adeleExtension σ (finiteImage (u j) x.2)‖ ≤ 1 := by
    have h_val : Valued.v (evalAt (placeOfEmb σ)
        (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.K (P.E s) ((1 : 𝓞 P.K) : P.K)) *
          finiteImage (u j) x.2)) ≤ 1 := h_integral x.2 _ (natCast_mem_placeOfEmb σ)
    rw [RingOfIntegers.coe_eq_algebraMap, map_one, map_one, map_one, one_mul] at h_val
    exact (norm_adeleExtension_le_one_iff σ).2 h_val
  have h_image : finiteImage (u j) x.2 =
      ((P.α s)⁻¹).val * algebraMap (P.E s) (𝔸f (P.E s)) (u j x.2) := rfl
  have h_form : daggerForms u j x = σ (u j x.2) := by
    rw [daggerForms, dagger, RingHom.comp_apply, RingHom.comp_apply, starRingEnd_apply,
      starRingEnd_apply, map_star_complex]
  rw [h_image, map_mul, norm_mul, map_units_inv, norm_inv, adeleExtension_algebraMap] at h_int
  rwa [norm_mul, norm_iota_periodFactor x.1, h_form]

end Parameters

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Vacuum.JetIntegrality
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.hasLogBound_add _root_.GRHReadable.New.Data.hasLogBound_mul _root_.GRHReadable.New.Data.hasLogBound_natCast _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundCastRealAHAddLogBLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealHAddNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHMulNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHPowNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHalfGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundCastRealLevelPrimeHMulIteEqBoolTrueOfNatLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealNMHAddHMulOfScientificTrueLogXIteEqBoolOfNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTowerDegTowerExpHAddHMulOfNatLogXIteEqBoolTrueHDivLogLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundExp _root_.GRHReadable.New.Data.instHasLogBoundHDivRealHAddOfInv _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatHMulCast _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatOfNatTowerExp _root_.GRHReadable.New.Data.instHasLogBoundLogBLog _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundLogX₁Log _root_.GRHReadable.New.Data.instHasLogBoundOfNatReal _root_.GRHReadable.New.Data.instHasLogBoundOfNatRealIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundPiIteRealEqBoolTrueOfNat _root_.GRHReadable.New.Data.instHasLogBoundSqrtHDivRealOfNat _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instHasLogLowerInvRealNegOfHasLogUpper _root_.GRHReadable.New.Data.instHasLogUpperAbsReal _root_.GRHReadable.New.Data.instHasLogUpperCastRealCardΦOfF _root_.GRHReadable.New.Data.instHasLogUpperCastRealTowerExpLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperConstantBoundLogLogB _root_.GRHReadable.New.Data.instHasLogUpperInvRealNegOfHasLogLower _root_.GRHReadable.New.Data.instHasLogUpperLogHMulRealOfHAddAbs _root_.GRHReadable.New.Data.instHasLogUpperLogHPowRealNatOfHMulCast _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.k_pos _root_.GRHReadable.New.Data.piMBar_ne_zero _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrality of jets of theta products and stability of standard data

This file proves two facts. Let `μ_i` be linear forms that are `d` times integral forms, and let `y`
be the parameter described below. Then the derivatives at `0` of a product of series `θ(μ_i z)`,
times an integral series in the `y(μ_i z)`, are integral.
Standard data of level `δ` are stable under the Heisenberg operators of finite points that `δ`
makes integral above `p`, and under the Weil operators of finite points that are integral above
`p`. An element of `ℂ_[p]` is integral if its norm is at most `1`.

* `New.jet`: the pairing `(Q(∂) F)(0)` of a polynomial `Q` with a power series `F`.
* `New.taylorVia ιₚ C.θ`: the Taylor series at `0` of the function `θ` of the CM lattice `C`, with
  coefficients sent to `ℂ_[p]` by `ιₚ`; and `New.linearSeries c`, the linear form `∑ c_x z_x`.
* `New.CMLattice.multiSeriesRing`: the integral power series in the `y(μ_i z)`, where the parameter
  `y` is the Taylor series of `C.translatedY`.
* `New.Parameters.integralAfter δ S`: the finite adelic vectors `x` with `δ x` integral at the
  places in `S`.
* `New.Parameters.standardData V δ`: the module over `New.embValRing` spanned by the translates of
  the integral vacuum by the points that `δ` makes integral above `p`.

## Main definitions and results

* `New.CMLattice.jetRing`: the ring generated by the integral series in the `y(μ_i z)` and by the
  `θ(μ_i z)` and `(-log θ)'(μ_i z)`.
* `New.Parameters.finHeisenbergOp_mem_standardData`: standard data of level `δ` are stable under the
  Heisenberg operators of finite points that `δ` makes integral above `p`.
* `New.Parameters.omega_mem_standardData`: they are stable under the Weil operators of finite
  points integral above `p`.
-/

/-!
## Integrality of the derivatives of products of copies of `θ`

The series of `New.CMLattice.norm_jet_thetaProd_pow_mul_le_one` lies in the ring
`New.CMLattice.jetRing`.
-/

/-! ## Stability of standard data -/

namespace New.Parameters

open _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.Submodule _root_.NumberField

variable {P : Parameters} {s : ℕ} {n : Type} {δ : 𝓞 P.K}

variable [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {V : Space (P.E s) n ε} {p : ℕ} [Fact p.Prime]
  [PadicPlace p] {f : 𝒮 V}

omit [Fact p.Prime] [PadicPlace p] in
/-- Let `g` be a finite unitary point in `integralAbove n p`, that is, integral at the places above
`p`. If `δ x` is integral above `p`, then so is `δ g x`. -/
lemma mulVec_mem_integralAfter {g : Gf (P.E s) n} (hg : g ∈ integralAbove n p)
    {x : n → 𝔸f (P.E s)} (hx : x ∈ integralAfter δ fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal) :
    (g : Matrix n n (𝔸f (P.E s))) *ᵥ x ∈
      integralAfter δ fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal := by
  intro i w hw
  -- At the place `w`, the vector `δ g x` is the integral matrix `g` applied to `δ x`.
  let a : 𝔸f (P.E s) := algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.K (P.E s) δ)
  have h_eq : evalAt w (a * ((g : Matrix n n (𝔸f (P.E s))) *ᵥ x) i) =
      ((Gf.atPlace w g).val *ᵥ fun j : n ↦ evalAt w (a * x j)) i := by
    have h_entry (j : n) :
        (Gf.atPlace w g).val i j = evalAt w ((g : Matrix n n (𝔸f (P.E s))) i j) := rfl
    simp [mulVec, dotProduct, mul_sum, mul_left_comm a, h_entry]
  rw [h_eq]
  exact (mulVec_mem_intVectors_iff (hg w hw)).2 (fun j ↦ hx j w hw) i

/-- The Weil operator `ω(1, g)` takes the translate by `x` of the integral vacuum `intVacuum V` to
`(finMultiplier g⁻¹)⁻¹` times the translate by `g x` of the sum of the translates of the integral
vacuum by the `g y`, where `y` runs over integral vectors modulo those that `g` keeps integral. Here
`finMultiplier` is the finite part of the scalar factor `weilMultiplier` in the definition of the
Weil operators. -/
lemma omega_finHeisenbergOp_intVacuum (g : Gf (P.E s) n) (x : n → 𝔸f (P.E s)) :
    let L : AddSubgroup (n → 𝔸f (P.E s)) := stdLattice (P.E s) n
    let M : Matrix n n (𝔸f (P.E s)) := g
    V.ω (1, g) (V.finHeisenbergOp x (intVacuum V)) =
      (finMultiplier g⁻¹)⁻¹ • V.finHeisenbergOp (M *ᵥ x)
        (∑ᶠ y : L ⧸ (L.comap M.mulVecLin).addSubgroupOf L,
          V.finHeisenbergOp (M *ᵥ y.out.val) (intVacuum V)) := by
  have h_coeff : finMultiplier g / (‖finMultiplier g‖ : ℂ) ^ 2 = (finMultiplier g⁻¹)⁻¹ := by
    rw [finMultiplier_inv, ← mul_conj', div_mul_cancel_left₀ (finMultiplier_ne_zero g)]
  simp [← h_coeff, intVacuum, omega_vacElem_sum, ← smul_finsum,
    smul_comm (P.vacuumScale s ^ Fintype.card n)]

end New.Parameters
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Vacuum.StandardDataProducts
attribute [-instance] _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coeff_subst_linearSeries _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_subst_linearSeries _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.CMLattice end GRHReadable.New.CMLattice
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Standard data as products of theta functions of the curve

* `New.IsTightFrame.isResolution`: a tight frame of length `b²` gives a resolution of the identity
  on `Eⁿ`.
* `New.CMLattice.exists_prod_twistedTranslate_eq_thetaProd_mul`: a product of translates of `θ` by
  `δ`-division points, taken at `δ̄ z`, is a power of a product of copies of `θ` times an integral
  series.
* `New.Parameters.exists_isVacuumExpansion`: the integral vacuum is an integral combination of
  translates of a vector whose theta function is a product of copies of `θ` along a tight frame;
  `New.Parameters.IsVacuumExpansion` collects the properties of this expansion.
* `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`: the theta function of standard data of
  level `δ ≠ 0`, taken at `δ̄ (√(2π / √d) / Ω₀) z` with `d` and `Ω₀` as below, is the power `δ δ̄`
  of the product of `θ` along a resolution of the identity times an integral series in the
  parameters of these copies.

Standard data are integral combinations of translates of the integral vacuum. The proof has three
steps. Fourier inversion writes the integral vacuum through the translates of one product of copies
of `θ`, with a denominator prime to `p`. A translate of this product is a product of translates.
Each translated factor falls under the integrality principle on one curve.

Notions from other files:
* `finiteImage x` is the finite adelic vector `α⁻¹ x` of a rational vector `x`, where `α` is the
  idele of the Weil data of `E`; its coordinates lie in `Ô E` exactly when those of `x` lie in the
  lattice `𝔞₀ = E ∩ α Ô`.
* `V.ϱ (finVec x)` is the Heisenberg translation of `𝒮 V` by the finite adelic vector `α x`, called
  the translation by `x` below, and `V.finHeisenbergOp x` is this translation times a root of unity.
* `intVacuum V`, the integral vacuum, is the vacuum `V.vacElem` (a Gaussian times the signed
  indicator of the standard lattice) times a fixed power of the vacuum scale of the parameters.
* `daggerForms u` are the linear forms `u_j† z` read in `ℂ_p`, and `C.thetaProd μ m` is the product
  `∏ θ(μ_j z) ^ m j` of copies of the theta function of the curve `C`.
* `V.jetSeries c f` is the Taylor series of the theta function of `f` in Fock's coordinates, taken
  at `c z`. Here `P.areaScale` is the number `√(2π / √d)`, where `K = ℚ(√-d)`, and `P.cmPeriod` is
  the fixed period `Ω₀` of `K`: the lattice of the curve `P.cmCurve` is `Ω₀ 𝓞_K`. The factor
  `P.areaScale / P.cmPeriod` passes from Fock's coordinates to those of the curve
  `ℂ / cmPeriod 𝓞_K`.
* `finiteImage id a ∈ Ô E` says that the element `a` of `E` lies in `𝔞₀`; `Φ τ` is the complex
  embedding of the infinite place `τ` in the CM type.
* `IsTightFrame w m M` says that the `w i` lie in `𝔞₀` and that the matrix
  `(∑ m i τ(w i) conj σ(w i))`, indexed by infinite places `τ` and `σ`, is `M` times the identity.
  The number `M` is called the length of the frame.
* `V : Space E n ε` is a hermitian space of rank `n` with signs `ε` at the infinite places, together
  with an adelic point, `𝒮 V` is its Weil model, `V.θ` the theta functional on it, and
  `V.finitePart` the span of the images of the vacuum under the operators `V.finHeisenbergOp x`.
* `taylorVia ιₚ f` is the Taylor series of `f` at `0` read in `ℂ_p`, and `linearSeries μ` the linear
  form `μ` as a power series. `C.twistedTranslate k a f` is the translate of `f`, of weight `k`, by
  `a` times the factor that keeps it a theta function.
-/

open _root_.NumberField _root_.ComplexConjugate

namespace New

namespace Parameters
open _root_.GRHReadable.New.Space _root_.Fintype _root_.GRHReadable.New.QuadField _root_.GRHReadable.New.CMLattice

variable {P : Parameters} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime] [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} {V : Space (E P s) n ε} [V.IsStd] [PadicPlace p]

omit [V.IsStd] in
/-- Let `δ ≠ 0` have norm `N`. Suppose the theta function of `g` at `c z` is a product of the
translates `twistedTranslate 1 (t i)` of `θ` along the forms `δ̄ u† z`. Here `u` runs over the
vectors `resolutionVectors w b i`, which for `i = (i', c')` have `w i' / b` in coordinate `c'` and
`0` elsewhere. If `k ≠ 0` and `k δ` takes the `t i` to periods, then `g` lies in `thetaMultiples`:
this product, read in `ℂ_p`, is `θ_u ^ N` times an integral series. Here `θ_u` is the product of the
`θ(u† z) ^ k²` over `u` in `resolutionVectors w (b k)`. -/
lemma mem_thetaMultiples_of_jetSeries_eq_prod {δ : 𝓞 P.K} {N : ℕ} (hδ_ne : δ ≠ 0)
    (hN : δ * conj (δ : ℂ) = N) {I : Type} [Fintype I] {w : I → P.E s} {b k : ℕ} (hk : k ≠ 0)
    {t : I × n → ℂ} (ht : ∀ i : I × n, (k * δ : ℂ) * t i ∈ P.cmCurve.Λ) {c : ℂ} {g : 𝒮 V}
    (hg : V.jetSeries c g =
      ∏ i : I × n, (taylorAtZero (P.cmCurve.twistedTranslate 1 (t i) P.cmCurve.θ)).subst
        (linearSeries (conj (δ : ℂ) • dagger (resolutionVectors w b i)))) :
    g ∈ thetaMultiples V (daggerForms (resolutionVectors w (b * k))) c
      (P.cmCurve.thetaProd (daggerForms (resolutionVectors w (b * k))) (fun _ : I × n ↦ k * k) ^
        N) := by
  set μ : I × n → InfinitePlace (P.E s) × n → ℂ_[p] := daggerForms (resolutionVectors w (b * k))
  have h_norm : (k * δ : ℂ) * conj (k * δ : ℂ) = (k * k * N : ℕ) := by
    simp [← hN, mul_mul_mul_comm]
  obtain ⟨H, hH, h_prod⟩ : ∃ H ∈ P.cmCurve.multiSeriesRing μ,
      ∏ i : I × n, (taylorVia ιₚ (P.cmCurve.twistedTranslate 1 (t i) P.cmCurve.θ)).subst
        (linearSeries (ιₚ (conj (k * δ : ℂ)) • μ i)) =
        P.cmCurve.thetaProd μ (fun _ ↦ k * k * N) * H :=
    P.cmCurve.exists_prod_twistedTranslate_eq_thetaProd_mul μ ⟨k * δ, by simp⟩ (by simp [hk, hδ_ne])
      h_norm ht
  have h_power : P.cmCurve.thetaProd μ (fun _ ↦ k * k) ^ N =
      P.cmCurve.thetaProd μ fun _ ↦ k * k * N := by simp [thetaProd, ← Finset.prod_pow, pow_mul]
  refine ⟨H, hH, ?_⟩
  rw [hg, h_power, ← h_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.map_subst (hasSubst_linearSeries _),
    map_linearSeries_smul_dagger_resolutionVectors w b hk]

end Parameters

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Vacuum.Divisibility
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrality and divisibility of the derivatives of standard data

This file bounds the valuations of the derivatives of the Taylor series of standard data along
homogeneous integral polynomials.

* Standard data of level `δ` at `p` (`standardData`): the span over the `p`-integral complex numbers
  (`embValRing`) of the translates of the integral vacuum by the points `x` for which `δ * x` is
  integral above `p`.
* `V.jetSeries a f`: the Taylor series at `0` of the theta function of `f`, with the variables
  scaled by `a`; the scale `P.jetScale s` is `periodFactor * areaScale / cmPeriod`.
* `jet R Q F`: the derivative `Q(∂) F` at `0`.
* The normal form (`HasNormalForm`): after scaling the variables by `ϖ`, an integral series times
  the exponential of a multiple of the coupling series of the pairs of partner places.
* `ιₚ`: the embedding of `ℂ` into `ℂ_[p]` that comes with `PadicPlace p`.

## Main definitions and results

* `New.Parameters.norm_jet_jetSeries_le_pow`: a lower bound for the valuations of the derivatives of
  the Taylor series of standard data along homogeneous integral polynomials.
* `New.Parameters.exists_hasNormalForm_jetSeries`: at a non-split prime the Taylor series of
  standard data of level one has the normal form.
* `New.Parameters.norm_jet_minorProd_jetSeries_le`: so its derivatives along products of minors have
  the predicted divisibility up to a loss of `card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max (boxes κ
  N) 1))`, where `N = card n'`.
* `New.Parameters.norm_schurJet_jetSeries_le_of_charges`: the bound with removed columns and charges
  for the derivatives along the entries of the Schur matrices.
-/

/-!
## Integrality of the derivatives of standard data at all primes

The theta function of standard data of level `δ`, taken at `conj δ * (areaScale / cmPeriod) * z`, is
a power of the product of copies of `θ` along a resolution of the identity times an integral series
in copies of the parameter.
-/

/-!
## The normal form and the divisibility of standard data

At a non-split prime, which is automatically prime to `q₁`, the Taylor series of standard data of
level one is a product of copies of `θ` along a resolution of the identity that is integral above
the prime, times an integral series, so it has the normal form. Scaling by an integral number keeps
the normal form, and the count of the divisibility of series in normal form applies to it.
-/

section StandardDataNormalForm

open _root_.NumberField _root_.ComplexConjugate _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New.Parameters
variable {P : Parameters} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime]

/-- Let `α = P.α s` be the finite idele of `E = P.E s` that makes the integral adeles self-dual in
the construction of the Weil representation; the product of `α` and the integer `P.q₁ s` is integral
at every place. Let `p` be a prime that does not divide `P.q₁ s`, and `y` a vector over `E`. If all
coordinates of the adelic vector `finiteImage y = α⁻¹ y` are integral at the places above `p`, then
so are all coordinates of `y`. -/
lemma isIntegralAbove_of_finiteImage_mem (hp_not_dvd : ¬p ∣ P.q₁ s) {y : n → P.E s}
    (hy : finiteImage y ∈ integralAfter (1 : 𝓞 P.K) fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal)
    (i : n) : IsIntegralAbove p (y i) := by
  intro w hw
  have h_unit : Valued.v (P.q₁ s : LocField w) = 1 := by
    simpa using v_algebraMap_eq_one (w.2.notMem_of_isCoprime_of_mem
      ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hp_not_dvd).cast hw)
  have hα : Valued.v ((P.α s).1 w) ≤ 1 := by
    have h_int : Valued.v ((P.q₁ s : LocField w) * (P.α s).1 w) ≤ 1 := mem_Ô.1 q₁_mul_alpha_mem w
    rwa [map_mul, h_unit, one_mul] at h_int
  have h_global : algebraMap (P.E s) (𝔸f (P.E s)) (y i) = (P.α s).1 * finiteImage y i := by
    simp [finiteImage, WeilData.α]
  calc w.valuation (P.E s) (y i) = Valued.v ((P.α s).1 w) * Valued.v (finiteImage y i w) := by
        simpa using congrArg (fun x : 𝔸f (P.E s) ↦ Valued.v (x w)) h_global
    _ ≤ 1 := mul_le_one' hα (by simpa using hy i w hw)

end New.Parameters

end StandardDataNormalForm
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.PathData
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Ideal end GRHReadable.Ideal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Moduli, spaces, moves, path data and periods on the two grids

This file sets up the two grids of hermitian spaces attached to admissible data `D` and an `m`-fold
twist `ϑ`. A node is a triple `(z, a, b)`: the space `Y^a_b` for `z = false` and `Ỹ^b_a` for
`z = true`. The element `ϖ = π_M = New.Data.piM`, of norm `M`, generates the product of the chosen
places, and Q is the product of the places of `ϑ`. This file defines the moduli of the grids, the
spaces, characters, levels and moves at the nodes and edges, then functions on tuples of matrices
and the periods formed with them.

## Main definitions and results

* `New.Data.gridModulus`: the modulus `𝔪 = 𝔟 Q` with `𝔟 = ϖ ^ D.natB`. For the twist `1` it is `𝔟`
  (`New.Data.gridModulus_one_ideal`).
* `New.Data.liftMove`, `New.Data.transposedMove`: the theta lift `(a, b) → (a + 1, b)` and the
  transposed lift `(a, b + 1) → (a, b)` with a single matrix as finite datum.
* `New.Data.IsPathDatum`: functions of a matrix per edge of a path that are equivariant at the inner
  nodes and under the level `𝔟` at `Ỹ^m_0`, vanish unless the vertical edges (those whose character
  carries the twist) carry split injective matrices, and take sums of few roots of unity as values.
* `New.Data.gridPeriod`, `New.Data.IsProportional`: the period of path data, and the relation
  `Ψ ∝ Ξ`.

Notions from other files:
* `New.Modulus`: a nonzero ideal of O_E prime to its complex conjugate.
* `New.Data.MFoldTwist`: a twist ϑ whose tame part has ψ_wⁿ non-trivial for all w in Q and
  1 ≤ n ≤ m.
* `New.Data.GridIndex`, `New.Data.gridSigns`, `New.Data.gridParam`: the index set of a basis, the
  signs of the hermitian form and twice the parameter of the type at a node with an offset o; the
  grids have o = 0.
* `New.Exchange.IsEdgeFamily`: a family of characters over two pairs of conjugate cuspidal types
  which, with a polynomial, form an edge for the real Weil representation.
-/

noncomputable section

namespace New.Data

/-!
## The moduli and levels of the grids

* `New.Data.triangleModulus`: the modulus of the transposed lifts between the nodes `(0, b)`, whose
  datum is the indicator of an inclusion matrix: `𝔪₀ = ϖ Q` in grid `Y` and `𝔟 = ϖ ^ D.natB` in
  grid `Ỹ`. It divides the grid modulus (`New.Data.gridModulus_ideal_le_triangleModulus_ideal`).
-/

section GridModuli

open _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Ideal.Quotient

variable {P : Parameters}
  {D : Data P}

/-- The element `ϖ ^ D.natB` of the ring of integers of `E`, with `ϖ = D.piM` the generator of
the product of the chosen places. -/
abbrev gridLevelGen : NumberField.RingOfIntegers D.E := D.piM ^ D.natB

end GridModuli

/-!
## Spaces, characters, levels and moves of the two grids

The node `(false, a, b)` is `Y^a_b`, the node `(true, a, b)` is `Ỹ^b_a`, and `Y^0_j` is the space
`Y_j`. Throughout, `ϖ` generates the product of the chosen places, `𝔟 = ϖ ^ D.natB`, and Q is the
product of the places of the twist ϑ.
-/

end New.Data

/-!
## Path data and periods on the two grids

Tuples of matrices modulo `𝔪` on the edges of a path, path data, the maps on forms along a path,
and periods with the relation `Ψ ∝ Ξ`. The groups of integral points act through their quotients,
the invertible matrices modulo `𝔪`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.GluedLattices
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Gluing: residue rings, divided lattices, the congruence group and glued lattices

This file sets up the change of lattice at the chosen places for a divided splitting
`V : New.Rows.DividedSplitting N m a O z` of `V = V″ ⊕ V°`. It introduces the residue rings
modulo `ϖ²` and `ϖ²Q`, the conjugate kernel vector and the kernel summed over classes. It then
defines divided lattices, the congruence group of matrices that are `1` modulo `ϖ`, and product
forms. It constructs, for every matrix `s` modulo `ϖ²`, a lattice glued for `s`, and writes the
datum of the lift at `γ⁻¹ x` as a sum over the congruence group.

Here `O` is a descent pair with the space `W = O.W` of rank `r`. `N` indexes `V″`, `m` indexes
`V°`, `z : r ↪ m` marks `r` basis vectors of `V°`, and `a` indexes the rows of a matrix `s` modulo
`ϖ²`, the linear forms on `V″` on which a finer congruence is imposed. The idele `ϖ = O.genIdele`
generates the product of the chosen places `O.chosenPlace i`, and `Q` is the product of the places
`O.twistPlace i`. We write `(1; 0)` for an inclusion matrix `New.inclMatrix` with `r` columns.
The datum of the theta lift from `W` to `V` asks for `x ≡ (1; 0)` modulo `ϖ`. A product datum asks
for conditions modulo `ϖ²` on the two blocks of `x`. The lattice that connects them is spanned by
the columns of the matrix that is `(1; 0)` on both summands, by `L″_s = {u | s u ≡ 0 modulo ϖ}` in
`V″` and by `ϖ` times the standard lattice of `V°`. The matrix of a basis is called `γ`, and it is
handled through the integral matrix `ϖ γ⁻¹`.

## Main definitions and results

* `New.Rows.DividedLattice`, `New.Rows.DividedLattice.reducedInverse`: a point `γ` of G_f supported
  at the chosen places such that `ϖ γ⁻¹` is integral, and the reduction of `ϖ γ⁻¹` modulo `ϖ²`.
* `New.Rows.DividedSplitting.congruenceGroup`: the invertible `r × r` matrices modulo `ϖ²` that are
  `1` modulo `ϖ`.
* `New.Rows.DividedSplitting.productForm`: the form supported on the class of `(h, h°) γ` with the
  product of two vectors as its value. The product of vectors is `New.Rows.cartanProduct`.
* The datum. `New.Rows.DividedSplitting.exists_isGlued`: for every `s` there is a lattice glued for
  `s`. `New.Rows.DividedSplitting.IsGlued.indicator_eq_sum`: the datum of the lift at `γ⁻¹ x` is the
  sum of the translates of the product datum under the congruence group.

Notions from other files:
* `New.DescentPair`: A descent pair: chosen places and twist places, a space W of rank r with
  numbered basis vectors, an embedding of indices into n > r, two diagrams given by their numbers of
  columns of each height, and a character μ whose tame part, a character `O.tamePart w` of the
  residue field at each place w, is trivial off these places.
* `New.LevelPlaces.levelModulus`: `levelModulus c` is the modulus ϖ^c·Q, and `levelModulus c false`
  is ϖ^c.
* `New.inclMatrix`: For a map u: m → n of index sets, the n×m matrix whose j-th column is the
  standard basis vector e_{u(j)}.
* `New.Rows.liftMod`: A chosen lift of an invertible matrix modulo an ideal to an integral point of
  G_f that is 1 outside the places dividing the ideal and their conjugates.
-/

noncomputable section

namespace New.Rows

/-!
## Residue rings modulo ϖ² and ϖ²Q and the divided splitting

* `New.Rows.DividedSplitting.genResidue_smul_eq_inclMatrix_iff`: a matrix agrees with an inclusion
  matrix modulo `ϖ²` after multiplication by `ϖ` exactly when they agree at every chosen place.
-/

/-!
## The conjugate kernel vector and the kernel summed over classes

The theta kernels (`New.modKernelStdSpace`) of the space `O.W` of a descent pair `O`
(`New.DescentPair`) with the standard definite space `I_m` on the indices `m` are packaged in two
ways.

* `New.Rows.kernelVector`: the vector of conjugate kernels for a basis of polynomials in the columns
  of sign `-1`. It is used for `V°`.
* `New.Rows.kernelClassSum`: the kernel with the polynomial of a vector `y h` in the columns of sign
  `1`, summed over the classes `h` of level `New.Rows.rowFixingLevel`. It is used for `V″`.

`New.fockLetters` and `New.letterPoly` substitute for each variable the sum of the variables at the
basis vectors of `O.W` of a given sign and number.
-/

/-! ## Divided lattice points, the congruence group and product forms -/

section GluedForms

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Sum _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.GRHReadable.New.Gf _root_.Units _root_.GRHReadable.New.Modulus

variable {E r n N m a : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype a]
  {O : DescentPair E r n} {z : r ↪ m}

section

/-- If integral matrices C and G satisfy `C * G = ϖ • 1`, where `ϖ = O.genIntAdele` generates the
product of the chosen places, then some divided lattice (a point γ of G_f at the chosen places with
`ϖ γ⁻¹` integral) has `ϖ γ⁻¹ ≡ G` modulo `ϖ²`. -/
lemma DividedLattice.exists_reducedInverse_eq (C G : Matrix n n (Ô E))
    (hCG : C * G = O.genIntAdele • 1) :
    ∃ L : DividedLattice O, L.reducedInverse = G.map O.chosenModulusSq.reduction := by
  classical
  have hC : C.map (Ô E).subtype * O.genIdele⁻¹.1 • G.map (Ô E).subtype = 1 := by
    ext
    simp [← Matrix.map_mul, hCG, apply_ite, -Subring.coe_subtype, Matrix.one_apply]
  let c : GL n (𝔸f E) :=
    cutGL (idem_mul_self O.chosenModulusSq.places) ⟨_, _, hC, mul_eq_one_comm.1 hC⟩
  set e := idem O.chosenModulusSq.places with he
  -- No chosen place is conjugate to a chosen place, so `c` and `cᴴ` commute and `γ` is unitary.
  have h_disj : e * star e = 0 := idem_mul_star O.chosenModulusSq.isConjDisjoint_places
  have h_comm : Commute (star c) c := Units.ext <| by
    -- Since `e * star e = 0`, both products are the same combination of `C`, `Cᴴ` and `1`.
    simp [c, cutGL, mul_add, add_mul, smul_smul, h_disj, mul_comm, ← he]
    ac_rfl
  let γ : Gf E n := ⟨star c⁻¹ * c, val_inj.2 <|
    show star (star c⁻¹ * c) * 1 * (star c⁻¹ * c) = 1 by simp [h_comm.inv_right.eq]⟩
  -- `ϖ γ⁻¹` is `G` at the chosen places, `ϖ Cᴴ` at their conjugates and `ϖ` elsewhere.
  have h_entry (a b : n) : O.genIdele * γ⁻¹.1.1 a b =
      e * G a b + star e * (O.genIdele * star (C b a).1) +
        if a = b then (1 - e - star e) * O.genIdele else 0 := by
    simp [γ, c, cutGL, mul_add, add_mul, h_disj, mul_left_comm O.genIdele.1, ← mul_assoc (star _),
      mul_comm (star _), ← he, Matrix.one_apply]
    -- The remaining identity follows from `e * star e = 0`.
    grind
  have h_support : γ ∈ supportedOn n (Set.range O.chosenPlace) := by
    simp +contextual [atPlace, γ, c, map_evalAt_cutGL, Units.ext_iff, evalAt_star_GL (star_star _),
      places_levelModulus_false]
  refine ⟨⟨γ, h_support, fun a b ↦ ?_⟩, ext fun a b ↦ reduction_congr _ fun w hw ↦ ?_⟩
  · rw [h_entry]
    simp (maxDischargeDepth := 5) [e, star_mem_Ô, O.genIntAdele.2, add_mem, mul_mem, sub_mem,
      ite_mem]
  -- At a chosen place `e` is `1` and its conjugate is `0`.
  have h_star : star e w = 0 := by
    simpa [e, idem_apply, hw] using congrArg (fun x : 𝔸f E ↦ x w) h_disj
  change (O.genIdele * γ⁻¹.1.1 a b) w = (G a b).1 w
  rw [h_entry]
  split_ifs <;> simp [h_star, e, hw, -finAdele_star_apply]

end

namespace DividedSplitting

/-- The subgroup Γ of GL_r(`O.chosenModulusSq.ResidueRing`) of matrices that are 1 modulo ϖ. It is
defined as the stabiliser of the scalar matrix `V.genResidue • 1` under multiplication. -/
def congruenceGroup (V : DividedSplitting N m a O z) :
    Subgroup (GL r O.chosenModulusSq.ResidueRing) :=
  MulAction.stabilizer (GL r O.chosenModulusSq.ResidueRing)
    (V.genResidue • 1 : Matrix r r O.chosenModulusSq.ResidueRing)

omit [DecidableEq n] [DecidableEq N] [DecidableEq m] [Fintype a] in
/-- An invertible matrix `A` lies in `V.congruenceGroup` exactly when
`V.genResidue • A = V.genResidue • 1`. Here `V.genResidue` is the class of `ϖ = O.genIdele` modulo
`ϖ²`, so this says that `A` is `1` modulo `ϖ`. -/
lemma mem_congruenceGroup_iff (V : DividedSplitting N m a O z)
    (A : GL r O.chosenModulusSq.ResidueRing) :
    A ∈ V.congruenceGroup ↔ V.genResidue • A.val = V.genResidue • 1 := by
  simp [congruenceGroup, MulAction.mem_stabilizer_iff, Units.smul_def]

/-- The two conditions on the blocks of a matrix `x`: its block on `V°` is `(1; 0)` modulo `ϖ²`, and
its block on `V″` lies in `(1; 0) + ϖ L″_s`, where `L″_s` consists of the `u` with `s u ≡ 0` modulo
`ϖ`. Here the `1` of `(1; 0)` stands in the rows `z` of `V°` and in the rows `V.fixedEmb` of `V″`,
which are the rows `O.incl` of `V`. -/
def IsBlockNormalised (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing)
    (x : Matrix n r O.chosenModulusSq.ResidueRing) : Prop :=
  x.submatrix (V.ε ∘ inr) id = inclMatrix O.chosenModulusSq.ResidueRing z ∧
    V.stackOverGenScalar s * x.submatrix (V.ε ∘ inl) id =
      V.stackOverGenScalar s * inclMatrix O.chosenModulusSq.ResidueRing V.fixedEmb

/-- `L` is glued for `s`. With `γ = L.point`, the congruence `γ⁻¹ x ≡ (1; 0)` modulo `ϖ`, written as
`(ϖ γ⁻¹) x ≡ ϖ (1; 0)` modulo `ϖ²`, holds exactly when `x Y` satisfies the conditions on the two
blocks (`IsBlockNormalised`) for some `Y` in the congruence group, and this `Y` is then unique.
Moreover `γ⁻¹` is integral at the chosen places on all vectors of a suitable basis of `V″`, apart
from those indexed by `V.dividedEmb`, the chosen copy of the index set `a` of the rows of `s` in the
index set `N` of `V″`. -/
structure IsGlued (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) (L : DividedLattice O) : Prop where
  /-- If `γ⁻¹ x ≡ (1; 0)` modulo `ϖ`, then for exactly one `Y` that is `1` modulo `ϖ` the translate
  `x Y` satisfies the conditions on the two blocks. -/
  existsUnique (x : Matrix n r O.chosenModulusSq.ResidueRing)
    (hx : L.reducedInverse * x = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl) :
    ∃! Y : V.congruenceGroup, V.IsBlockNormalised s
      (x * ((Y : GL r O.chosenModulusSq.ResidueRing) : Matrix r r O.chosenModulusSq.ResidueRing))
  /-- Conversely, a matrix with such a translate satisfies the congruence. -/
  mul_eq_of_isBlockNormalised (x : Matrix n r O.chosenModulusSq.ResidueRing) (Y : V.congruenceGroup)
    (hY : V.IsBlockNormalised s
      (x * ((Y : GL r O.chosenModulusSq.ResidueRing) : Matrix r r O.chosenModulusSq.ResidueRing))) :
    L.reducedInverse * x = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl
  /-- After a column operation, the columns of `ϖ γ⁻¹` in `V″` vanish modulo `ϖ` outside
  `V.dividedEmb`. -/
  exists_cols_eq_zero : ∃ K : GL N O.chosenModulusSq.ResidueRing, ∀ x : n,
    ∀ y : N, y ∉ univ.map V.dividedEmb →
    V.genResidue * (L.reducedInverse.submatrix id (V.ε ∘ inl) * K.val) x y = 0

/-! ### Product forms and the construction of glued lattices -/

omit [DecidableEq n] [DecidableEq N] [DecidableEq m] [Fintype a] in
/-- Let `ϖ` generate the product of the chosen places of `O`, with class `V.genResidue` in the
residue ring modulo `ϖ²`. If an `r × r` matrix `Y` has `ϖ Y = 0` modulo `ϖ²`, then `1 - Y` is the
inverse of an element of `V.congruenceGroup`, the invertible matrices modulo `ϖ²` that are `1`
modulo `ϖ`. -/
lemma exists_congruenceGroup_inv_eq_one_sub (V : DividedSplitting N m a O z)
    {Y : Matrix r r O.chosenModulusSq.ResidueRing} (hY : V.genResidue • Y = 0) :
    ∃ A : V.congruenceGroup, A⁻¹.val.val = 1 - Y := by
  -- `ϖ Y = 0` modulo `ϖ²` says that every entry of `Y` is divisible by `ϖ`. So `Y² = 0`, and
  -- `1 - Y` is a unit that fixes `ϖ • 1`.
  have h_sq : Y ^ 2 = 0 := by
    choose X hX using fun i j ↦ reduction_surjective O.chosenModulusSq (Y i j)
    have h_div (i j : r) : O.genIdele⁻¹.val * (X i j).val ∈ Ô E := by
      have h_zero : O.chosenModulusSq.reduction (O.genIntAdele * X i j) = 0 := by
        simpa [hX] using congrFun₂ hY i j
      simpa [sq, mul_assoc] using reduction_levelModulus_eq_zero_iff.1 h_zero
    have h_mul (i j k : r) : O.chosenModulusSq.reduction (X i j * X j k) = 0 :=
      reduction_levelModulus_eq_zero_iff.2
        (by simpa [sq, mul_mul_mul_comm] using mul_mem (h_div i j) (h_div j k))
    ext i k
    simp [sq, mul_apply, ← hX, ← map_mul, h_mul]
  obtain ⟨A, hA⟩ : IsUnit (1 - Y) := IsNilpotent.isUnit_one_sub ⟨2, h_sq⟩
  exact ⟨⟨A, by simp [V.mem_congruenceGroup_iff, hA, hY, smul_sub]⟩⁻¹, by simp [hA]⟩

variable (O z) in
/-- The matrix with the blocks `D`, `-D ι_e ι_zᵀ`, `0` and the diagonal matrix that is `ϖ` on the
range of `z` and `1` elsewhere, where `ι_e` and `ι_z` are the inclusion matrices (`inclMatrix`) of
`e` and `z`. For suitable `D` and `e` it is `ϖ γ⁻¹` at the chosen places, up to the order of the
rows, for the lattice of `exists_isGlued`. -/
def glueMatrix (e : r ↪ N) (D : Matrix N N (Ô E)) : Matrix (N ⊕ m) (N ⊕ m) (Ô E) :=
  fromBlocks D (-D.submatrix id e * (inclMatrix (Ô E) z)ᵀ) 0
    (.diagonal fun i ↦ if i ∈ range z then O.genIntAdele else 1)

omit [DecidableEq n] [Fintype a] in
/-- Let `V.ε : N ⊕ m ≃ n` split the indices, let `ϖ` generate the product of the chosen places, with
class `V.genResidue` modulo `ϖ²`, and let `w = V.stackOverGenScalar s` be `s` stacked above `ϖ • 1`.
Write `ι_e` for the inclusion matrix of `e`, whose `j`-th column is the basis vector `e j`. A matrix
`x` modulo `ϖ²` is block normalised if its rows in `m` form `ι_z` and its rows `u` in `N` satisfy
`w u = w ι_e`, for `e = V.fixedEmb : r ↪ N`. Let the integral matrix `D` impose the same equations
as `w` modulo `ϖ²`, and let `glueMatrix` have the blocks `D`, `-D ι_e ι_zᵀ`, `0` and the diagonal
matrix that is `ϖ` on the range of `z` and `1` elsewhere. Then `x` is block normalised if and only
if its rows `z` in `m` form the identity matrix and `glueMatrix` takes `x` to `ϖ ι_{inr ∘ z}`. -/
lemma isBlockNormalised_iff (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) {D : Matrix N N (Ô E)}
    (h_rows : ∀ X Y : Matrix N r O.chosenModulusSq.ResidueRing,
      V.stackOverGenScalar s * X = V.stackOverGenScalar s * Y ↔
        D.map O.chosenModulusSq.reduction * X = D.map O.chosenModulusSq.reduction * Y)
    (x : Matrix n r O.chosenModulusSq.ResidueRing) :
    V.IsBlockNormalised s x ↔ x.submatrix (V.ε ∘ inr ∘ z) id = 1 ∧
      (glueMatrix O z V.fixedEmb D).map O.chosenModulusSq.reduction * x.submatrix V.ε id =
        V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing (inr ∘ z) := by
  -- Read the last equation by blocks: the rows of `V″` give the condition with `D`, and the rows
  -- of `V°` say that the block on `V°` is the inclusion of `z`.
  let X : Matrix N r O.chosenModulusSq.ResidueRing := x.submatrix (V.ε ∘ inl) id
  let X' : Matrix m r O.chosenModulusSq.ResidueRing := x.submatrix (V.ε ∘ inr) id
  let D' : Matrix N N O.chosenModulusSq.ResidueRing := D.map O.chosenModulusSq.reduction
  let Δ : Matrix m m O.chosenModulusSq.ResidueRing :=
    .diagonal fun i ↦ if i ∈ range z then V.genResidue else 1
  have h_split :
      (glueMatrix O z V.fixedEmb D).map O.chosenModulusSq.reduction * x.submatrix V.ε id =
          V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing (inr ∘ z) ↔
        D' * X = D'.submatrix id V.fixedEmb * X'.submatrix z id ∧
          Δ * X' = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing z := by
    simp [glueMatrix, D', X, X', Δ, inclMatrix, apply_ite O.chosenModulusSq.reduction,
      diagonal_apply, sum_mul, sum_comm (γ := m), add_neg_eq_zero,
      ← ext_iff, Matrix.mul_apply, Matrix.one_apply]
  have h_diag_mul_eq_iff (h_top : X'.submatrix z id = 1) :
      Δ * X' = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing z ↔
        X' = inclMatrix O.chosenModulusSq.ResidueRing z := by
    simp only [← ext_iff, Δ, X', diagonal_mul, inclMatrix, Matrix.smul_apply, submatrix_apply,
      id_eq, Function.comp_apply, _root_.smul_eq_mul, mul_ite, mul_one, mul_zero,
      Matrix.one_apply] at h_top ⊢
    grind
  rw [IsBlockNormalised, h_rows, mul_inclMatrix, h_split]
  constructor
  · rintro ⟨h_m : X' = inclMatrix O.chosenModulusSq.ResidueRing z, h_N⟩
    have h_top : X'.submatrix z id = 1 := by
      simp [h_m, inclMatrix]
    exact ⟨h_top, by rwa [h_top, Matrix.mul_one], (h_diag_mul_eq_iff h_top).2 h_m⟩
  · rintro ⟨h_top : X'.submatrix z id = 1, h_N, h_m⟩
    exact ⟨(h_diag_mul_eq_iff h_top).1 h_m, by rwa [h_top, Matrix.mul_one] at h_N⟩

omit [Fintype a] in
/-- Let `ϖ` generate the product of the chosen places, with class `V.genResidue` modulo `ϖ²`, and
let `L.reducedInverse` be `ϖ γ⁻¹` modulo `ϖ²` for the point `γ` of the lattice `L`. Suppose that it
is the reduction of an integral matrix `G` whose rows are ordered by `ε'` and whose columns are
ordered by the splitting `V.ε : N ⊕ m ≃ n`, where `ε'` takes the indices `z : r ↪ m` to the indices
`O.incl : r ↪ n`. Then `(ϖ γ⁻¹) x` is `ϖ` times the inclusion matrix of `O.incl` if and only if `G`
takes `x`, with its rows ordered by `V.ε`, to `ϖ` times the inclusion matrix of `inr ∘ z`. -/
lemma reducedInverse_mul_eq_iff (V : DividedSplitting N m a O z) {L : DividedLattice O}
    {G : Matrix (N ⊕ m) (N ⊕ m) (Ô E)} {ε' : N ⊕ m ≃ n}
    (hε' : ∀ i : r, ε' (inr (z i)) = O.incl i)
    (hL : L.reducedInverse = (reindex ε' V.ε G).map O.chosenModulusSq.reduction)
    (x : Matrix n r O.chosenModulusSq.ResidueRing) :
    L.reducedInverse * x = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl ↔
      G.map O.chosenModulusSq.reduction * x.submatrix V.ε id =
        V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing (inr ∘ z) := by
  rw [hL, ← (reindex ε'.symm (.refl r)).injective.eq_iff]
  have h_reindex_mul :
      reindex ε'.symm (.refl r) ((reindex ε' V.ε G).map O.chosenModulusSq.reduction * x) =
      G.map O.chosenModulusSq.reduction * x.submatrix V.ε id := by
    ext i j
    simp [mul_apply, ← V.ε.sum_comp]
  have h_reindex_incl : reindex ε'.symm (.refl r)
      (V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl) =
        V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing (inr ∘ z) := by
    ext i j
    simp [inclMatrix, ← hε', Matrix.one_apply]
  rw [h_reindex_mul, h_reindex_incl]

omit [DecidableEq n] [DecidableEq N] [DecidableEq m] [Fintype a] in
/-- Right multiplication by an element of the congruence group, whose elements fix `ϖ • 1`, does not
change whether a matrix equals `ϖ B` modulo `ϖ²`. -/
lemma mul_congruenceGroup_eq_smul_iff (V : DividedSplitting N m a O z)
    (A B : Matrix n r O.chosenModulusSq.ResidueRing) (Y : V.congruenceGroup) :
    A * Y.val.val = V.genResidue • B ↔ A = V.genResidue • B := by
  have hY : V.genResidue • Y.val.val = V.genResidue • 1 := (V.mem_congruenceGroup_iff _).1 Y.2
  have h_fix : V.genResidue • B * Y.val.val = V.genResidue • B := by
    rw [smul_mul, ← Matrix.mul_smul, hY, Matrix.mul_smul, Matrix.mul_one]
  nth_rw 1 [← h_fix]
  exact Matrix.mul_left_inj_of_invertible (m := n) Y.val.val

omit [Fintype a] in
/-- Let `V.ε : N ⊕ m ≃ n` split the indices, let `ϖ` generate the product of the chosen places, and
let the integral matrix `D` impose modulo `ϖ²` the same equations as `w = V.stackOverGenScalar s`,
which is `s` stacked above `ϖ • 1`. Write `ι_e` for the inclusion matrix of `e`. Suppose that
`L.reducedInverse`, the matrix `ϖ γ⁻¹` modulo `ϖ²` for the point `γ` of `L`, is `glueMatrix`, with
rows ordered by an `ε'` taking `z` to `O.incl`. Let `Y` be invertible and `1` modulo `ϖ`. Then `x Y`
is block normalised if and only if the rows `z` of `x` in `m` form `Y⁻¹` and
`(ϖ γ⁻¹) x ≡ ϖ ι_{O.incl}` modulo `ϖ²`. -/
lemma isBlockNormalised_mul_iff (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) {L : DividedLattice O} {D : Matrix N N (Ô E)}
    {ε' : N ⊕ m ≃ n} (hε' : ∀ i : r, ε' (inr (z i)) = O.incl i)
    (hL : L.reducedInverse =
      (reindex ε' V.ε (glueMatrix O z V.fixedEmb D)).map O.chosenModulusSq.reduction)
    (h_rows : ∀ X Y : Matrix N r O.chosenModulusSq.ResidueRing,
      V.stackOverGenScalar s * X = V.stackOverGenScalar s * Y ↔
        D.map O.chosenModulusSq.reduction * X = D.map O.chosenModulusSq.reduction * Y)
    (x : Matrix n r O.chosenModulusSq.ResidueRing) (Y : V.congruenceGroup) :
    V.IsBlockNormalised s (x * Y.val.val) ↔
      x.submatrix (V.ε ∘ inr ∘ z) id = Y⁻¹.val.val ∧
        L.reducedInverse * x = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl := by
  -- The rows `z` of `x` form `Y⁻¹` exactly when those of `x Y` form `1`, and right multiplication
  -- by `Y` does not change the congruence.
  have h_top : x.submatrix (V.ε ∘ inr ∘ z) id = Y⁻¹.val.val ↔
      (x * Y.val.val).submatrix (V.ε ∘ inr ∘ z) id = 1 := Y.val.mul_eq_one_iff_eq_inv.symm
  rw [h_top, V.isBlockNormalised_iff s h_rows, ← V.reducedInverse_mul_eq_iff hε' hL,
    ← Matrix.mul_assoc, V.mul_congruenceGroup_eq_smul_iff]

omit [DecidableEq n] [DecidableEq m] in
/-- Let `ϖ = O.genIntAdele` be the integral finite adele (element of `Ô E`) that generates the
product of the chosen places of `O`, and let `s` be an `a × N` matrix over the residue ring modulo
`ϖ²`. There are integral `N × N` matrices `B` and `D` with `B D = ϖ • 1` such that, modulo `ϖ²`,
each of `D` and `V.stackOverGenScalar s` is a left multiple of the other. -/
lemma exists_divisor_assoc_stackOverGenScalar (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) :
    ∃ (B D : Matrix N N (Ô E)) (P : Matrix (a ⊕ N) N O.chosenModulusSq.ResidueRing)
      (Q : Matrix N (a ⊕ N) O.chosenModulusSq.ResidueRing),
      B * D = O.genIntAdele • 1 ∧
      V.stackOverGenScalar s = P * D.map O.chosenModulusSq.reduction ∧
      D.map O.chosenModulusSq.reduction = Q * V.stackOverGenScalar s := by
  classical
  -- Lift `s` to a matrix `t` over `Ô E`, take a Hermite form of `t` stacked over `ϖ`, and reduce.
  obtain ⟨t, rfl⟩ : ∃ t : Matrix a N (Ô E), t.map O.chosenModulusSq.reduction = s := by
    choose t ht using fun i j ↦ reduction_surjective O.chosenModulusSq (s i j)
    exact ⟨of t, ext ht⟩
  obtain ⟨U, -, D, -, hP, hQ⟩ :=
    isValuationPair_Ô.top.hermite .inr (fromRows t (O.genIntAdele • 1 : Matrix N N (Ô E)))
  -- Reduction takes `t` stacked over `ϖ` to the matrix `V.stackOverGenScalar s`.
  have h_stack : (fromRows t (O.genIntAdele • 1 : Matrix N N (Ô E))).map
      O.chosenModulusSq.reduction = V.stackOverGenScalar (t.map O.chosenModulusSq.reduction) := by
    simp [stackOverGenScalar, map_smul', fromRows_map]
  refine ⟨U.val.toBlocks₂₂, D, (U.val.submatrix id inr).map O.chosenModulusSq.reduction,
    (U⁻¹.val.submatrix inr id).map O.chosenModulusSq.reduction, (congrArg toRows₂ hP).symm, ?_, ?_⟩
  · rw [← h_stack, ← Matrix.map_mul]
    exact congrArg (fun X ↦ X.map O.chosenModulusSq.reduction) hP
  · rw [← h_stack, ← Matrix.map_mul]
    exact (congrArg (fun X ↦ X.map O.chosenModulusSq.reduction) hQ).symm

omit [DecidableEq n] [DecidableEq m] in
/-- There is an invertible `K` such that the columns of `V.stackOverGenScalar s * K` outside
`V.dividedEmb` vanish modulo `ϖ`, that is, are killed by `V.genResidue` modulo `ϖ²`. -/
lemma exists_genResidue_mul_stackOverGenScalar_eq_zero (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) :
    ∃ K : GL N O.chosenModulusSq.ResidueRing, ∀ i : a ⊕ N, ∀ y ∉ range V.dividedEmb,
      V.genResidue * (V.stackOverGenScalar s * K.val) i y = 0 := by
  -- `K` clears the columns of `s` outside `V.dividedEmb`, and `ϖ` kills the rows `ϖ K`.
  obtain ⟨K, -, hK⟩ := (isValuationPair_residueRing _).exists_mul_clear_cols s V.dividedEmb
  have h_sq : V.genResidue * V.genResidue = 0 := by
    simp [← map_mul, reduction_levelModulus_eq_zero_iff, sq, mul_assoc]
  refine ⟨K, fun i y hy ↦ ?_⟩
  cases i with
  | inl i => simp [stackOverGenScalar, hK i y hy]
  | inr i => simp [stackOverGenScalar, ← mul_assoc, h_sq]

omit [DecidableEq n] [Fintype a] in
/-- Let `ϖ = O.genIntAdele` be the integral finite adele that generates the product of the chosen
places, and let `e = V.fixedEmb : r ↪ N` and `z : r ↪ m` be the
embeddings. If `B D = ϖ • 1` for integral `B` and `D`, then some integral matrix `C` satisfies
`C * glueMatrix O z e D = ϖ • 1`. -/
lemma exists_mul_glueMatrix_eq (V : DividedSplitting N m a O z) {B D : Matrix N N (Ô E)}
    (hBD : B * D = O.genIntAdele • 1) :
    ∃ C : Matrix (N ⊕ m) (N ⊕ m) (Ô E),
      C * glueMatrix O z V.fixedEmb D = O.genIntAdele • 1 := by
  classical
  -- `C` has the blocks `B`, `ι_e ι_zᵀ`, `0` and the diagonal matrix with `ϖ` off the range of `z`.
  refine ⟨fromBlocks B (inclMatrix (Ô E) V.fixedEmb * (inclMatrix (Ô E) z)ᵀ) 0
    (.diagonal fun i ↦ if i ∈ range z then 1 else O.genIntAdele), ?_⟩
  -- Only the top right block needs an argument: the rows `z` of the diagonal block of
  -- `glueMatrix` are `ϖ` times those of `1`.
  have h_diag :
      inclMatrix (Ô E) V.fixedEmb *
          (Matrix.diagonal fun i : m ↦ if ∃ y : r, z y = i then O.genIntAdele else 1).submatrix
            z id =
        O.genIntAdele • (inclMatrix (Ô E) V.fixedEmb * (inclMatrix (Ô E) z)ᵀ) := by
    rw [← Matrix.mul_smul]
    congr 1
    ext i j
    simp [inclMatrix, diagonal_apply, Matrix.one_apply, eq_comm]
  rw [glueMatrix, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_inj]
  refine ⟨by simp [hBD], ?_, by simp, ?_⟩
  · rw [Matrix.mul_assoc _ _ᵀ, inclMatrix_transpose_mul]
    simp [← mul_inclMatrix, ← B.mul_assoc, hBD, h_diag]
  · ext i j
    by_cases i ∈ Set.range z <;> simp_all [diagonal_apply, Matrix.one_apply]

/-- Let `V.ε : N ⊕ m ≃ n` split the indices, let `ϖ` generate the product of the chosen places of
`O`, and write `ι_e` for the inclusion matrix of `e`. For every `a × N` matrix `s` modulo `ϖ²` there
is a divided lattice `L` (a unitary point `γ` at the chosen places with `ϖ γ⁻¹` integral) that is
glued for `s`. This means two things. First, an `n × r` matrix `x` modulo `ϖ²` satisfies
`(ϖ γ⁻¹) x ≡ ϖ ι_{O.incl}` if and only if `x Y` is block normalised for some invertible `Y ≡ 1`
modulo `ϖ`, and this `Y` is unique. Block normalised means that the rows in `m` form `ι_z` and the
rows `u` in `N` have `s u ≡ s ι_e` modulo `ϖ²` and `u ≡ ι_e` modulo `ϖ`, for `e = V.fixedEmb`.
Second, for some invertible `N × N` matrix `K`, the columns of `ϖ γ⁻¹` in `N`, multiplied by `K` on
the right, vanish modulo `ϖ` outside the range of `V.dividedEmb : a ↪ N`. -/
lemma exists_isGlued (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) :
    ∃ L : DividedLattice O, V.IsGlued s L := by
  classical
  -- Take a Hermite form `D` of `V.stackOverGenScalar s`. At the chosen places `ϖ γ⁻¹` will be
  -- `glueMatrix` for `D`, up to the order of the rows, and `γ` the matrix `C` below, up to the
  -- order of the columns.
  obtain ⟨B, D, P, Q, hBD, hP, hQ⟩ := V.exists_divisor_assoc_stackOverGenScalar s
  have h_rows (X Y : Matrix N r O.chosenModulusSq.ResidueRing) :
      V.stackOverGenScalar s * X = V.stackOverGenScalar s * Y ↔
        D.map O.chosenModulusSq.reduction * X = D.map O.chosenModulusSq.reduction * Y :=
    ⟨fun h ↦ by rw [hQ, Matrix.mul_assoc, h, Matrix.mul_assoc],
      fun h ↦ by rw [hP, Matrix.mul_assoc, h, Matrix.mul_assoc]⟩
  let G : Matrix (N ⊕ m) (N ⊕ m) (Ô E) := glueMatrix O z V.fixedEmb D
  obtain ⟨C, hCG⟩ : ∃ C : Matrix (N ⊕ m) (N ⊕ m) (Ô E), C * G = O.genIntAdele • 1 :=
    V.exists_mul_glueMatrix_eq hBD
  -- Reorder the basis of the lattice so that the indices `z` of `V°` go to the indices `O.incl`.
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (f := V.ε ∘ inr ∘ z) (g := O.incl)
    (V.ε.injective.comp (inr_injective.comp z.injective)) O.incl.injective
  let ε' : N ⊕ m ≃ n := V.ε.trans σ
  have hε' : ∀ i : r, ε' (inr (z i)) = O.incl i := hσ

  obtain ⟨L, hL⟩ : ∃ L : DividedLattice O,
      L.reducedInverse = (reindex ε' V.ε G).map O.chosenModulusSq.reduction :=
    DividedLattice.exists_reducedInverse_eq (reindex V.ε ε' C) _ (by simp [hCG, submatrix_smul])
  have h_blockNormalised_iff (x : Matrix n r O.chosenModulusSq.ResidueRing)
      (Y : V.congruenceGroup) :
      V.IsBlockNormalised s (x * Y.val.val) ↔
        x.submatrix (V.ε ∘ inr ∘ z) id = Y⁻¹.val.val ∧
          L.reducedInverse * x = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl :=
    V.isBlockNormalised_mul_iff s hε' hL h_rows x Y
  refine ⟨L,
    { existsUnique := fun x hx ↦ ?_
      mul_eq_of_isBlockNormalised := fun x Y hY ↦ ((h_blockNormalised_iff x Y).1 hY).2
      exists_cols_eq_zero := ?_ }⟩
  · -- The rows `z` show that the top block of `x` on `V°` is `1` modulo `ϖ`; `Y` is its inverse,
    -- and this determines it.
    have h_one : V.genResidue • (1 - x.submatrix (V.ε ∘ inr ∘ z) id) = 0 := by
      ext i j
      simpa [G, glueMatrix, apply_ite, mul_apply, inclMatrix, diagonal_apply, mul_sub,
        Matrix.one_apply, sub_eq_zero] using
        congrFun₂ ((V.reducedInverse_mul_eq_iff hε' hL x).1 hx).symm (inr (z i)) j
    obtain ⟨Y, hY⟩ : ∃ Y : V.congruenceGroup,
        Y⁻¹.val.val = x.submatrix (V.ε ∘ inr ∘ z) id := by
      simpa only [sub_sub_cancel] using V.exists_congruenceGroup_inv_eq_one_sub h_one
    refine ⟨Y, (h_blockNormalised_iff x Y).2 ⟨hY.symm, hx⟩,
      fun Y' hY' ↦ inv_injective (Subtype.ext (Units.ext ?_))⟩
    rw [hY, ((h_blockNormalised_iff x Y').1 hY').1]
  · -- The columns of `glueMatrix` in `V″` are `(D; 0)`, and `D` is a left multiple of the stacked
    -- rows.
    obtain ⟨K, hK⟩ := V.exists_genResidue_mul_stackOverGenScalar_eq_zero s
    have h_cols (x y : N) (hy : y ∉ range V.dividedEmb) :
        V.genResidue * (D.map O.chosenModulusSq.reduction * K.val) x y = 0 := by
      rw [hQ, Matrix.mul_assoc, mul_apply]
      simp [mul_add, mul_sum, mul_left_comm V.genResidue, hK _ y hy]
    refine ⟨K, ?_⟩
    simpa [hL, G, glueMatrix, ← submatrix_map, ε'.surjective.forall, mul_apply, -map_apply,
      fromBlocks_map] using h_cols

end DividedSplitting

end GluedForms

end New.Rows

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.JetExponent
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# A lower bound for the divisibility bound by the gain

Fix a prime `p`. The divisibility bound of stage `j` at `p` measures the `p`-divisibility of a lift;
it depends on a set `S` (also written `ev`) of places whose long rows are removed.

This file defines it and bounds it from below by the gain at `p` when `p < x₁` is non-split. Apart
from an error term, only collisions lose; a collision is a pair `(τ, e)` with `e ∈ I_p` (`e` odd, or
`p = d`) such that `τ` and `(-p ^ e) τ` are `a`-places outside `ev`. In `lowColumns` and `lowBoxes`
a column is a column of a diagram; they count the columns of height below `n_{j+1}` and different
from `1`, and the boxes in them.

## Main definitions and results

* `New.Data.divisibilityBound`: the divisibility bound at `p` of stage `j`, for a set `S` of places.
* `New.Data.le_divisibilityBound`: the lower bound for the divisibility bound by the gain at `p`.

Notions from other files:
* `New.Data.aPlaces`: The `a`-places: the infinite places of `E` whose class in `(ℤ/q₁)ˣ` is `1`
  modulo `q₀`.
* `New.Data.IsExceptional`, `New.Data.ceilLogLifts`: A condition on `p` alone: `(p/d) = -1`,
  `p ≢ ±1` modulo `m`, and the order `o₀` of `-p` modulo `q₀` is odd and at most `𝔯`, the least
  natural number with `m ≤ p^𝔯`.
* `New.Data.placeOfInt`: The infinite place of E named by the class of the integer ν modulo q₁ if ν
  is prime to q₁, and the identity place otherwise.
-/

noncomputable section

namespace New.Data

section DivisibilityBound

open _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

variable {P : Parameters} {D : Data P}

/-- The number of columns at τ of height below n_{j+1} and different from 1: the sum of
`columnCount τ h` over h < n_{j+1}, h ≠ 1. -/
def lowColumns (j : ℕ) (τ : D.Φ) : ℕ := ∑ h ∈ range (D.n (j + 1)),
  if h = 1 then 0 else D.columnCount τ h

/-- The number of boxes in the columns counted by `New.Data.lowColumns` j τ: the sum of
h·`columnCount τ h` over h < n_{j+1}, h ≠ 1. -/
def lowBoxes (j : ℕ) (τ : D.Φ) : ℕ := ∑ h ∈ range (D.n (j + 1)),
  h * if h = 1 then 0 else D.columnCount τ h

/-- The divisibility bound at `p` of stage `j`, for a set `ev` of places. Remove the columns of
height one at the places of `ev` from the diagrams `D.columnCount`, read at heights below
`n = D.n (j + 1)`. The bound is the predicted divisibility of what remains, plus the full gain
`γ_p = gammaPrime P.d p` for each removed box, less `f n ^ 3 (1 + log_p (max B 1))`. Here `B` is the
number of boxes before the removal. -/
noncomputable def divisibilityBound (p j : ℕ) (ev : Finset D.Φ) : ℝ :=
  predictedDivisibility P.d p (P.partner D.towerExp p) (eraseHeightOne D.columnCount ev)
    (D.n (j + 1)) +
    gammaPrime P.d p * (boxes D.columnCount (D.n (j + 1)) - boxes (eraseHeightOne D.columnCount ev)
      (D.n (j + 1))) -
    D.f * D.n (j + 1) ^ 3 * (1 + logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ))

/-- The length of the long row at `τ` (the `a` columns of height one at an `a`-place) after removing
the long rows at the places of `ev`. -/
noncomputable def longRow (ev : Finset D.Φ) (τ : D.Φ) : ℝ := if τ ∈ D.aPlaces \ ev then D.a else 0

/-- The term of the place `τ` and the exponent `e` in the predicted divisibility of stage `j`, after
removing the long rows at the places of `ev` and without the factor `v(π_p)`. It is zero unless
`e ∈ I_p = positivePartnerExponents P.d p`, and `P.partner D.towerExp p e τ` is the place
`(-p ^ e) τ`. -/
noncomputable def partnerTerm (p j : ℕ) (ev : Finset D.Φ) (τ : D.Φ) (e : ℕ) : ℝ :=
  if e ∈ positivePartnerExponents P.d p then
    (longRow ev τ / p ^ e - longRow ev (P.partner D.towerExp p e τ) -
        D.lowColumns j (P.partner D.towerExp p e τ))⁺ +
      (D.lowBoxes j τ / p ^ e - D.lowBoxes j (P.partner D.towerExp p e τ) : ℝ)⁺ - D.lowColumns j τ /
        p ^ e
  else 0

variable {p : ℕ} [q : Fact p.Prime]

/-- The terms `partnerTerm p j S τ e = (L τ / p ^ e - L τ' - c τ')₊ + (l τ / p ^ e - l τ')₊ - c
τ / p ^ e`, where `τ' = (-p ^ e) τ`, `L = longRow S`, `c = lowColumns j` and `l = lowBoxes j` (zero
unless `e ∈ positivePartnerExponents P.d p`), are summable over `e`. -/
lemma summable_partnerTerm (j : ℕ) (S : Finset D.Φ) (τ : D.Φ) :
    Summable (partnerTerm p j S τ) := by
  -- Each term is bounded in absolute value by a constant times `1 / p ^ e`.
  refine (hasSum_div_pow_positivePartnerExponents P.d p
    (longRow S τ + D.lowBoxes j τ + D.lowColumns j τ)).summable.of_norm_bounded fun e ↦ ?_
  have h_abs {a a' b b' c : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b')
      (hc : 0 ≤ c) : |(a - a')⁺ + (b - b')⁺ - c| ≤ a + b + c := by grind [posPart_def]
  rw [partnerTerm, sub_sub, add_div, add_div, norm_eq_abs]
  split_ifs
  · unfold longRow
    apply h_abs <;> positivity
  · simp

/-- After removing the long rows at the places of `S`, the number of columns of height one at `τ`
below `n_{j+1}` is `longRow S τ`. -/
lemma heightOneColumns_eraseHeightOne (j : ℕ) (S : Finset D.Φ) (τ : D.Φ) :
    (heightOneColumns (eraseHeightOne D.columnCount S) (D.n (j + 1)) τ : ℝ) = longRow S τ := by
  have h_one : 1 < D.n (j + 1) := by grind [n]
  by_cases τ ∈ S <;> simp [heightOneColumns, eraseHeightOne, longRow, columnCount, *]

/-- Erasing the columns of height one at the places of `S` from `D.columnCount` keeps the number of
low columns: `lowColumnCount` at height bound `D.n (j + 1)` equals `D.lowColumns j τ`. -/
lemma lowColumnCount_eraseHeightOne (j : ℕ) (S : Finset D.Φ) (τ : D.Φ) :
    lowColumnCount (eraseHeightOne D.columnCount S) (D.n (j + 1)) τ = D.lowColumns j τ :=
  sum_congr rfl fun h _ ↦ by simp +contextual [eraseHeightOne]

/-- Erasing the columns of height one at the places of `S` from `D.columnCount` keeps the number of
boxes in the low columns: `lowBoxCount` at height bound `D.n (j + 1)` equals `D.lowBoxes j τ`. -/
lemma lowBoxCount_eraseHeightOne (j : ℕ) (S : Finset D.Φ) (τ : D.Φ) :
    lowBoxCount (eraseHeightOne D.columnCount S) (D.n (j + 1)) τ = D.lowBoxes j τ :=
  sum_congr rfl fun h _ ↦ by simp +contextual [eraseHeightOne]

variable (D) in
/-- The loss `D.loss p` is at least `f * logB ^ 2 * (a / p)`: for `p ≡ ±1` modulo `m` it carries
the additional factor `m ≥ 1`. -/
lemma le_loss (p : ℕ) : D.f * D.logB ^ 2 * (D.a / p) ≤ D.loss p := by
  unfold loss
  bound [D.ten_thousand_le_m]

variable (D) in
/-- For odd `e` and an `a`-place `τ`, the place `D.placeOfInt (-p ^ e) * τ` is an `a`-place if and
only if `D.o₀ p` divides `e`. -/
lemma placeOfInt_mul_mem_aPlaces_iff {p e : ℕ} (he : Odd e) (τ : D.Φ) (hτ : τ ∈ D.aPlaces) :
    D.placeOfInt (-p ^ e) * τ ∈ D.aPlaces ↔ D.o₀ p ∣ e := by
  simp_all [← he.neg_pow, ← Parameters.placeOfInt_pow, o₀, aPlaces, orderOf_dvd_iff_pow_eq_one]

/-- If `(τ, e)` is a collision at `p` outside `S`, that is, `τ` and `placeOfInt (-p ^ e) * τ` are
`a`-places outside `S` and `e ∈ I_p` (it is odd, or `p = d`), then `p ≠ d`, and `e` is odd and
divisible by the order `o₀ p` of `-p` modulo `q₀`. -/
lemma IsCollision.ne_and_odd_and_dvd {p : ℕ} {S : Finset D.Φ} {τ : D.Φ} {e : ℕ}
    (h : D.IsCollision p S τ e) : p ≠ P.d ∧ Odd e ∧ D.o₀ p ∣ e := by
  grind [IsCollision, mem_positivePartnerExponents, mem_partnerExponents, aPlaces,
    ne_d_of_placeClass_eq, placeOfInt_mul_mem_aPlaces_iff]

/-- Let `p` be a prime and `S` a set of infinite places of `E` (`D.Φ` is the type of these places,
`f` their number). If every collision has `e ≥ o`, then `collisionSum p S`, the sum of `a / p ^ e`
over the collisions, is at most `2 f a / p ^ o`; here `a = D.a` is the length of a long row. -/
lemma collisionSum_le {S : Finset D.Φ} {o : ℕ}
    (h_le : ∀ {τ : D.Φ} {e : ℕ}, D.IsCollision p S τ e → o ≤ e) :
    D.collisionSum p S ≤ 2 * D.f * D.a / p ^ o := by
  classical
  -- At each of the `f` places the series starts at `e = o`, and as `p ≥ 2` its terms are at most
  -- those of the geometric series with first term `a / p ^ o` and ratio `1 / 2`.
  have h_place (τ : D.Φ) :
      ∑' e : ℕ, ite (D.IsCollision p S τ e) (D.a / p ^ e : ℝ) 0 ≤ D.a / p ^ o * 2 := by
    set t : ℕ → ℝ := fun e ↦ ite (D.IsCollision p S τ e) (D.a / p ^ e : ℝ) 0
    have h_support : Function.support t ⊆ Set.range (o + ·) :=
      fun e he ↦ le.dest (h_le (by by_contra hc; exact he (if_neg hc)))
    have h_bound (e : ℕ) : ‖t (o + e)‖ ≤ D.a / p ^ o * 2 / 2 / 2 ^ e :=
      calc ‖t (o + e)‖ ≤ (D.a / p ^ o / p ^ e : ℝ) := by
            unfold t
            split <;> simp [pow_add, ← div_div]; positivity
        _ ≤ D.a / p ^ o / 2 ^ e := by gcongr; exact mod_cast q.1.two_le
        _ = _ := by ring
    grw [← (add_right_injective o).tsum_eq h_support, le_norm_self (tsum _)]
    exact tsum_of_norm_bounded (hasSum_geometric_two' _) h_bound
  grw [collisionSum, h_place]
  simp [field]

/-- The least height `k` of a low column is below `n_{j+1}`. -/
lemma k_mem_range_n_succ (j : ℕ) : D.k ∈ range (D.n (j + 1)) := by simp [n]

variable {j : ℕ}

/-- The number `lowBoxes j σ` of boxes in the low columns at `σ` is at least `k w`, where
`w = D.weight σ` and `k` is the least height of a low column: the columns of height `k` alone have
that many boxes. -/
lemma mul_weight_le_lowBoxes (j : ℕ) (σ : D.Φ) : D.k * (D.weight σ : ℝ) ≤ D.lowBoxes j σ := by
  have h_single : D.k * (if D.k = 1 then 0 else D.columnCount σ D.k) ≤ D.lowBoxes j σ :=
    single_le_sum (f := fun h : ℕ ↦ h * if h = 1 then 0 else D.columnCount σ h) (by simp)
      (k_mem_range_n_succ j)
  grw [← h_single, weight_le_liftWeight_sub _ 1]
  rify
  gcongr
  norm_cast
  grind [columnCount]

/-- Let `j < m`, with `m = D.m` the number of lifts, and `σ : D.Φ` an infinite place of `E`. The
number `D.lowColumns j σ` of columns at `σ` of height below `n_{j+1}` and other than `1` is at most
`D.weight σ + x ^ 60`, where `x` is the scale `D.x`: there are about `D.weight σ` of height `k` and
at most `D.gap` of every other height. -/
lemma lowColumns_le (hj : j < D.m) (σ : D.Φ) :
    D.lowColumns j σ ≤ (D.weight σ : ℝ) + D.x ^ 60 := by
  -- The size of the rank, as an instance for `D.le_of_hasLogBound`, which compares orders of
  -- magnitude.
  have := D.hasLogUpper_of_le (D.n_mono hj)
  calc (D.lowColumns j σ : ℝ) ≤ D.liftWeight 1 σ + D.n (j + 1) * D.gap := by
        grw [lowColumns, columnCount_le]
        simp [k_mem_range_n_succ j, sum_add_distrib]
    _ ≤ D.weight σ + D.x ^ 60 := by
        grw [D.liftWeight_le_weight_add D.nat_le_of_hasLogBound, add_assoc]
        exact add_le_add le_rfl D.le_of_hasLogBound

/-- For `j < D.m`, the number `D.lowBoxes j σ` of boxes in the columns at `σ` of height below
`n_{j+1}` and different from `1` is at most `D.k * D.weight σ + D.x ^ 60`. -/
lemma lowBoxes_le (hj : j < D.m) (σ : D.Φ) :
    D.lowBoxes j σ ≤ D.k * (D.weight σ : ℝ) + D.x ^ 60 := by
  have := D.hasLogUpper_of_le (D.n_mono hj)
  calc (D.lowBoxes j σ : ℝ) ≤
        D.k * D.liftWeight 1 σ + (D.n (j + 1) * (D.n (j + 1) - 1) / 2 : ℕ) * D.gap := by
        grw [lowBoxes, columnCount_le]
        simp [k_mem_range_n_succ j, mul_add, sum_add_distrib, ← sum_mul, sum_range_id]
    _ ≤ D.k * D.weight σ + D.x ^ 60 := by
        grw [D.liftWeight_le_weight_add D.nat_le_of_hasLogBound, Nat.div_le_self, sub_le, mul_add,
          add_assoc]
        exact add_le_add le_rfl D.le_of_hasLogBound

/-- For `j < D.m`, the number `boxes D.columnCount (D.n (j + 1))` of boxes in the columns of height
below `D.n (j + 1)` equals `D.a` times the number of a-places `D.aPlaces`, plus the sum over `σ` of
`D.lowBoxes j σ`, the boxes in columns at `σ` of height below `D.n (j + 1)` other than `1`. -/
lemma boxes_eq_aPlaces_add_low (_hj : j < D.m) :
    (boxes D.columnCount (D.n (j + 1)) : ℝ) = #D.aPlaces * D.a + ∑ σ : D.Φ,
      (D.lowBoxes j σ : ℝ) := by
  have h_one : 1 < D.n (j + 1) := by grind [n]
  have h_split (σ : D.Φ) (h : ℕ) : h * D.columnCount σ h =
      (if h = 1 then if σ ∈ D.aPlaces then D.a else 0 else 0) + h * if h = 1 then 0 else
        D.columnCount σ h := by
    split_ifs <;> simp_all [columnCount]
  simp_rw [boxes, h_split, sum_add_distrib]
  simp [lowBoxes, h_one]

/-- For `j < m` the boxes removed with the columns of height one at the places of `S` are the `a`
boxes at each a-place in `S`. -/
lemma boxes_sub_boxes_eraseHeightOne (hj : j < D.m) (S : Finset D.Φ) :
    (boxes D.columnCount (D.n (j + 1)) - boxes (eraseHeightOne D.columnCount S) (D.n (j + 1)) : ℝ)
      =
      #(D.aPlaces ∩ S) * D.a := by
  have h_card : (#D.aPlaces : ℝ) = #(D.aPlaces \ S) + #(D.aPlaces ∩ S) :=
    mod_cast (card_sdiff_add_card_inter D.aPlaces S).symm
  simp [-Nat.cast_sum, boxes_eq_aPlaces_add_low hj, boxes_eq_sum, heightOneColumns_eraseHeightOne,
    lowBoxCount_eraseHeightOne, sum_add_distrib, longRow, h_card, add_mul, sum_ite_mem, -mem_sdiff]

/-- Let `j < m`, let the prime `p` be below the cut-off `x₁` and non-split in `K = ℚ(√-d)`, let
`e ∈ positivePartnerExponents P.d p`, let `S` be a set of infinite places of `E`, and let
`τ' = D.placeOfInt (-p ^ e) * τ` be the product of `τ` with the place of the class of `-p ^ e`
modulo `q₁`. With `a = x b` the product of the scales `x` and `b`, the weight `w = D.weight` is
`a / x` at the b-places and `a / x₁` elsewhere. Let `L = longRow S` be `a` at the a-places outside
`S` and `0` elsewhere, and let `c = lowColumns j` count the columns of height below `n_{j+1}` other
than `1`. For an a-place `τ` the number `(a / p ^ e - w τ')₊` is at most
`(L τ / p ^ e - L τ' - c τ')₊ + x ^ 60`, plus `a / p ^ e` if `τ ∈ S` or if `(τ, e)` is a collision.
For `τ ∈ S` and `e = 1` the bound still holds with `a / x₁` added on the left. -/
lemma posPart_sub_weight_le_posPart_longRow (hj : j < D.m) (hp : D.IsSmallNonsplit p)
    (S : Finset D.Φ) (τ : D.Φ) {e : ℕ} (he : e ∈ positivePartnerExponents P.d p)
    [Decidable (D.IsCollision p S τ e)] :
    (if τ ∈ D.aPlaces then (D.a / p ^ e - D.weight (D.placeOfInt (-p ^ e) * τ) : ℝ)⁺ else 0) +
        (if e = 1 ∧ τ ∈ D.aPlaces ∩ S then D.a / D.x₁ else 0) ≤
      (longRow S τ / p ^ e - longRow S (D.placeOfInt (-p ^ e) * τ) -
          D.lowColumns j (D.placeOfInt (-p ^ e) * τ))⁺ +
        (if τ ∈ D.aPlaces ∩ S then (D.a / p ^ e : ℝ) else 0) +
        (if D.IsCollision p S τ e then (D.a / p ^ e : ℝ) else 0) + D.x ^ 60 := by
  set τ' : D.Φ := D.placeOfInt (-p ^ e) * τ with hτ'
  have hp_pos : (0 : ℝ) < p := mod_cast q.out.pos
  have h_quot : (0 : ℝ) ≤ D.a / p ^ e := by positivity
  have h_err : 0 ≤ D.x ^ 60 := by positivity
  have h_weight : (D.a / D.x₁ : ℝ) ≤ D.weight τ' := (D.weight_mem_Icc τ').1
  by_cases h_aPlace : τ ∈ D.aPlaces
  swap
  · simp only [h_aPlace, mem_inter, false_and, and_false, ite_false, add_zero]
    positivity
  have h_nonneg : (0 : ℝ) ≤ D.weight τ' := Nat.cast_nonneg _
  simp only [IsCollision, ← hτ', mem_inter, mem_sdiff, h_aPlace, he, posPart_def, longRow]
  by_cases h_removed : τ ∈ S
  · -- A removed row: only the surplus at `e = 1` is to be absorbed.
    have h_surplus (h_one : e = 1) : (D.a / D.x₁ : ℝ) ≤ D.a / p ^ e := by
      simpa [h_one] using div_le_div_of_nonneg_left (Nat.cast_nonneg D.a) hp_pos hp.1.le
    grind
  · -- A row that stays: `τ'` is an a-place outside `S` (a collision), or its long row is empty.
    grind [lowColumns_le hj τ']

/-- For `j < m` and `z > 0`, the second term of the gain, `k (w(τ) / z - w(τ'))₊` with `w` the
weight and `k` the least height of a column other than `1`, exceeds the same expression in the boxes
of the low columns by at most `x ^ 60`. -/
lemma mul_posPart_weight_le (hj : j < D.m) (τ τ' : D.Φ) {z : ℝ} (hz : 0 < z) :
    D.k * (D.weight τ / z - D.weight τ')⁺ ≤ (D.lowBoxes j τ / z - D.lowBoxes j τ')⁺ + D.x ^ 60 := by
  have h_lower : D.k * (D.weight τ / z) ≤ D.lowBoxes j τ / z := by
    grw [← mul_div_assoc, mul_weight_le_lowBoxes j τ]
  rw [posPart_def, posPart_def, mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero, mul_sub]
  grind [lowBoxes_le hj τ', show 0 ≤ D.x ^ 60 by positivity]

/-- Let `j < m`, the number of lifts, let `S` be a set of places, and let
`-τ = P.partner D.towerExp P.d 0 τ` be the product of `τ` with the place named by `-1`. Let
`L = longRow S` be `a = D.a` at the a-places outside `S` and `0` elsewhere, let `c = lowColumns j`
count the columns of height below `n_{j+1}` other than `1`, and let `l = lowBoxes j` count the boxes
in these columns. Then `min (L τ) (L (-τ) + c (-τ)) + c τ + min (l τ) (l (-τ))` is at most
`3 a / (d m)`, because `τ` and `-τ` are neither both a-places nor both b-places (class `-1`). -/
lemma min_longRow_add_lowColumns_add_min_lowBoxes_le (hj : j < D.m) (S : Finset D.Φ) (τ : D.Φ) :
    min (longRow S τ) (longRow S (P.partner D.towerExp P.d 0 τ) +
          D.lowColumns j (P.partner D.towerExp P.d 0 τ)) + D.lowColumns j τ +
        min (D.lowBoxes j τ : ℝ) (D.lowBoxes j (P.partner D.towerExp P.d 0 τ)) ≤
      3 * (D.a / P.d / D.m) := by
  set τ' : D.Φ := P.partner D.towerExp P.d 0 τ
  have h_class : P.placeClass ⟨towerDeg D.towerExp, rfl⟩ τ' ≠ P.placeClass
    ⟨towerDeg D.towerExp, rfl⟩ τ :=
    fun h_eq ↦ D.ne_d_of_placeClass_eq h_eq rfl
  set u : ℝ := D.a / P.d / D.m
  have h_columns (σ : D.Φ) : (D.lowColumns j σ : ℝ) ≤ u :=
    (lowColumns_le hj σ).trans D.le_of_hasLogBound
  have h_boxes (σ : D.Φ) (hσ : σ ∉ D.bPlaces) : (D.lowBoxes j σ : ℝ) ≤ u :=
    (lowBoxes_le hj σ).trans (by simpa [cast_weight, hσ] using D.le_of_hasLogBound)
  have h_rows : min (longRow S τ) (longRow S τ' + D.lowColumns j τ') ≤ u := by
    obtain h_not | h_not : τ ∉ D.aPlaces ∨ τ' ∉ D.aPlaces := by grind [aPlaces]
    · exact min_le_of_left_le (by simpa [longRow, h_not] using by positivity)
    · exact min_le_of_right_le (by simpa [longRow, h_not] using h_columns τ')
  have h_min : min (D.lowBoxes j τ : ℝ) (D.lowBoxes j τ') ≤ u := by
    obtain h_not | h_not : τ ∉ D.bPlaces ∨ τ' ∉ D.bPlaces := by grind [placeClass_of_mem_bPlaces]
    · exact min_le_of_left_le (h_boxes τ h_not)
    · exact min_le_of_right_le (h_boxes τ' h_not)
  linarith [h_columns τ]

/-- Let `p` be a prime, `j < m` (the number of lifts) and `S` a set of infinite places of `E`.
Remove from the diagrams `D.columnCount` the columns of height one at the places of `S`, and read
them at heights below `n_{j+1}`. Their `predictedDivisibility` at `p`, for the partner map
`P.partner D.towerExp p e τ = (-p ^ e) τ`, is by definition `v(π_p) = piPrimeValuation P.d p` times
the sum over all `e` and `τ` of `partnerTerm p j S τ e`, the term that compares the diagram at `τ`
with that at its partner, less a correction if `p = d`. The correction is at most `2 a / (p m)` for
each of the `f` places, where `a = D.a` is the length of a long row. -/
lemma sub_le_predictedDivisibility (hj : j < D.m) (S : Finset D.Φ) :
    piPrimeValuation P.d p * ∑ τ : D.Φ, ∑' e : ℕ, partnerTerm p j S τ e -
        D.f * (2 * (D.a / p / D.m)) ≤
      predictedDivisibility P.d p (P.partner D.towerExp p) (eraseHeightOne D.columnCount S)
        (D.n (j + 1)) := by
  simp only [predictedDivisibility, heightOneColumns_eraseHeightOne,
    lowColumnCount_eraseHeightOne, lowBoxCount_eraseHeightOne]
  rw [← Summable.tsum_finsetSum fun τ _ ↦ summable_partnerTerm j S τ]
  refine sub_le_sub (by simp only [partnerTerm, sum_ite_irrel, sum_const_zero, le_refl]) ?_
  split_ifs with h_ramified
  · subst h_ramified
    grw [sum_le_card_nsmul univ _ _ fun τ _ ↦
      min_longRow_add_lowColumns_add_min_lowBoxes_le hj S τ, nsmul_eq_mul]
    change (1 / 2 * (D.f * (3 * (D.a / P.d / D.m))) : ℝ) ≤ D.f * (2 * (D.a / P.d / D.m))
    linarith [show (0 : ℝ) ≤ D.f * (D.a / P.d / D.m) by positivity]
  · positivity

/-- For `j < D.m` and a place `τ`, the number `γ_p = gammaPrime P.d p` times the number
`D.lowColumns j τ` of columns at `τ` of height below `n_{j+1}` and different from `1` is at most
`D.a / p / D.m`. -/
lemma gammaPrime_mul_lowColumns_le (hj : j < D.m) (τ : D.Φ) :
    gammaPrime P.d p * D.lowColumns j τ ≤ D.a / p / D.m := by
  have h_inv : (1 / (p - 1) : ℝ) ≤ 2 / p := by
    rw [div_le_div_iff₀] <;> linarith [show (2 : ℝ) ≤ p from mod_cast q.out.two_le]
  calc _ ≤ 2 / p * (D.weight τ + D.x ^ 60) := by
        grw [gammaPrime_le_one_div, h_inv, lowColumns_le hj τ]
    _ ≤ D.a / p / D.m := by
        rw [div_mul_eq_mul_div, div_right_comm]
        exact div_le_div_of_nonneg_right D.le_of_hasLogBound p.cast_nonneg

open scoped _root_.Classical in
/-- The bound for the gain `D.gain p` at one infinite place `τ` of `E`. Let `j < m`, let the prime
`p` be below the cut-off `x₁` and non-split in `K = ℚ(√-d)`, and let `S` be a set of places whose
long rows are removed. Let `I_p = positivePartnerExponents P.d p`, `v = piPrimeValuation P.d p` and
`γ_p = gammaPrime P.d p = v ∑_{e ∈ I_p} 1 / p ^ e`. The weight `w = D.weight` is `a / x` at the
b-places and `a / x₁` elsewhere, `a = x b` being the product of two scales of the data, and
`s_p = localPrimeSum p` is the series `s_p(y, τ) = v ∑_{e ∈ I_p} (y / p ^ e - w((-p ^ e) τ))₊`. The
left side is the share of `τ` in `gain p / m`, namely `s_p(a, τ)` (for an a-place only, that is, of
class `1` modulo `q₀`) plus `k s_p(w(τ), τ)` with `k` the rank of the source, increased by
`v a / x₁` if `τ` is an a-place in `S`. It is at most `v` times the sum of three terms, plus `γ_p`
times the number `lowColumns j τ` of columns of height below `n_{j+1}` other than `1`, plus `γ_p a`
if `τ` is an a-place in `S`. The three terms are the series of `partnerTerm p j S τ e`, the series
of `a / p ^ e` over the `e ∈ I_p` such that `τ` and `(-p ^ e) τ` are a-places outside `S`
(collisions), and `2 x ^ 60` for each of the `clog p ⌈x₁⌉₊` exponents `e` with `p ^ e < x₁`. -/
lemma localPrimeSum_add_le_mul_tsum_partnerTerm_add (hj : j < D.m) (hp : D.IsSmallNonsplit p)
    (S : Finset D.Φ) (τ : D.Φ) :
    (if τ ∈ D.aPlaces then D.localPrimeSum p D.a τ else 0) +
        D.k * D.localPrimeSum p (D.weight τ) τ +
        piPrimeValuation P.d p * (if τ ∈ D.aPlaces ∩ S then D.a / D.x₁ else 0) ≤
      piPrimeValuation P.d p * ((∑' e : ℕ, partnerTerm p j S τ e) +
          (∑' e : ℕ, if D.IsCollision p S τ e then (D.a / p ^ e : ℝ) else 0) +
          clog p ⌈D.x₁⌉₊ * (2 * D.x ^ 60)) +
        gammaPrime P.d p * (D.lowColumns j τ + if τ ∈ D.aPlaces ∩ S then (D.a : ℝ) else 0) := by
  -- Divide by `v`. Each of the seven terms is then the sum of a series in `e`; compare the series
  -- term by term.
  have hv_pos : 0 < piPrimeValuation P.d p := piPrimeValuation_pos P.d p
  suffices h_div :
      (if τ ∈ D.aPlaces then 1 else 0) * (D.localPrimeSum p D.a τ / piPrimeValuation P.d p) +
          D.k * (D.localPrimeSum p (D.weight τ) τ / piPrimeValuation P.d p) +
          (if τ ∈ D.aPlaces ∩ S then D.a / D.x₁ else 0) ≤
        ∑' e : ℕ, partnerTerm p j S τ e +
          (D.lowColumns j τ + if τ ∈ D.aPlaces ∩ S then (D.a : ℝ) else 0) * gammaPrime P.d p /
            piPrimeValuation P.d p +
          (∑' e : ℕ, if D.IsCollision p S τ e then (D.a / p ^ e : ℝ) else 0) +
          clog p ⌈D.x₁⌉₊ * (2 * D.x ^ 60) by
    rw [← boole_mul (τ ∈ D.aPlaces)]
    refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left h_div hv_pos.le).trans_eq ?_)
    · field
    · field
  have h_gain (y : ℝ) : HasSum (fun e : ℕ ↦ if e ∈ positivePartnerExponents P.d p then
        (y / p ^ e - D.weight (D.placeOfInt (-p ^ e) * τ))⁺ else 0)
      (D.localPrimeSum p y τ / piPrimeValuation P.d p) := by
    rw [localPrimeSum, mul_div_cancel_left₀ _ hv_pos.ne']
    exact (D.summable_posPart_sub_weight p y τ).hasSum
  have h_surplus : HasSum
      (fun e : ℕ ↦ if e = 1 then (if τ ∈ D.aPlaces ∩ S then D.a / D.x₁ else 0) else 0)
      (if τ ∈ D.aPlaces ∩ S then D.a / D.x₁ else 0) :=
    hasSum_ite_eq 1 _
  have h_full : HasSum (fun e : ℕ ↦ if e ∈ positivePartnerExponents P.d p then
        ((D.lowColumns j τ + if τ ∈ D.aPlaces ∩ S then (D.a : ℝ) else 0) / p ^ e : ℝ) else 0)
      ((D.lowColumns j τ + if τ ∈ D.aPlaces ∩ S then (D.a : ℝ) else 0) * gammaPrime P.d p /
        piPrimeValuation P.d p) :=
    hasSum_div_pow_positivePartnerExponents P.d p _
  have h_coll : Summable fun e : ℕ ↦ if D.IsCollision p S τ e then (D.a / p ^ e : ℝ) else 0 := by
    refine (hasSum_div_pow_positivePartnerExponents P.d p D.a).summable.of_nonneg_of_le
      (fun e ↦ by positivity) fun e ↦ ?_
    by_cases h_collision : D.IsCollision p S τ e
    · rw [ite_eq_left h_collision, ite_eq_left h_collision.1]
    · rw [ite_eq_right h_collision]
      positivity
  have h_err : HasSum (fun e : ℕ ↦ if e ∈ range (clog p ⌈D.x₁⌉₊) then 2 * D.x ^ 60 else 0)
      (clog p ⌈D.x₁⌉₊ * (2 * D.x ^ 60)) := by
    convert hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
      (s := range (clog p ⌈D.x₁⌉₊)) (fun e he ↦ ite_eq_right he) using 1
    simp [sum_ite_of_true]
  refine hasSum_le (fun e ↦ ?_)
    ((((h_gain D.a).mul_left _).add ((h_gain (D.weight τ)).mul_left _)).add h_surplus)
    ((((summable_partnerTerm j S τ).hasSum.add h_full).add h_coll.hasSum).add h_err)
  by_cases he : e ∈ positivePartnerExponents P.d p
  swap
  · have h_ne : e ≠ 1 := fun h_one ↦
      he (by simpa [h_one] using one_mem_positivePartnerExponents hp.2)
    simpa [partnerTerm, IsCollision, he, h_ne] using by positivity
  simp only [partnerTerm, he, ite_true, add_div, ite_div, zero_div, ite_mul, one_mul, zero_mul,
    ← ite_and, Parameters.partner]
  by_cases h_small : e ∈ range (clog p ⌈D.x₁⌉₊)
  · rw [ite_eq_left h_small]
    linarith [posPart_sub_weight_le_posPart_longRow hj hp S τ he, mul_posPart_weight_le hj τ
      (D.placeOfInt (-p ^ e) * τ) (pow_pos (Nat.cast_pos.2 q.out.pos) e)]
  · -- Here `p ^ e ≥ x₁`, so the terms of the gain vanish, as every weight is at least `a / x₁`.
    have h_pow : D.x₁ ≤ p ^ e := (Nat.le_ceil D.x₁).trans <| mod_cast
      (le_pow_clog q.out.one_lt _).trans (Nat.pow_le_pow_right q.out.pos (by simpa using h_small))
    have h_zero {y : ℝ} (hy : y ≤ D.a) (σ : D.Φ) : (y / p ^ e - D.weight σ)⁺ = 0 :=
      posPart_eq_zero.2 <| sub_nonpos.2 <|
        (div_le_div₀ (Nat.cast_nonneg _) hy (HasLogBound.pos D) h_pow).trans (D.weight_mem_Icc σ).1
    have h_ne : e ≠ 1 := fun h_one ↦ hp.1.not_ge (by simpa [h_one] using h_pow)
    simp only [h_zero le_rfl, h_zero (D.le_of_hasLogBound : (D.weight τ : ℝ) ≤ D.a), h_ne, h_small,
      false_and, ite_false, ite_self, mul_zero, add_zero, ← add_assoc, sub_add_cancel]
    positivity

end DivisibilityBound

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.MarkedPrimes
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Marked primes above `p`, full marks and the scaled Hecke operator

Fix a prime `p` and an embedding `ι : ℂ → ℂ_[p]`. Each infinite place of `E` then induces a prime
above `p`. A finite set `Λ` of such primes is marked if it is disjoint from its conjugate and each
member is induced by an a-place; the definition also asks that `p` be exceptional and below `x₁`.
A *full mark* is a marked set that contains, for each a-place, the prime it induces or the
conjugate of that prime.
This file shows that a full mark exists and defines, with `A_𝔩` the number
`New.Data.heckeScalingExponent` of a prime `𝔩`, a scaled Hecke operator on the space
`D.SourceForm` of source forms.

## Main definitions and results

* `New.Data.IsFullMark`: a marked set that meets each pair of a prime induced by an a-place and its
  conjugate.
* `New.Data.exists_isFullMark`: a full mark exists for every exceptional `p < x₁`.
* `New.Data.IsMarked.scaledHeckeOperator`: the operator `p ^ A_𝔩 • T_{𝔩,𝔯}` at a marked prime, on
  the space of source forms.

Notions from other files:
* `New.Data.aPlaces`: The `a`-places: the infinite places of `E` whose class in `(ℤ/q₁)ˣ` is `1`
  modulo `q₀`.
* `New.Data.IsExceptional`, `New.Data.ceilLogLifts`: A condition on `p` alone: `(p/d) = -1`,
  `p ≢ ±1` modulo `m`, and the order `o₀` of `-p` modulo `q₀` is odd and at most `𝔯`, the least
  natural number with `m ≤ p^𝔯`.
* `New.placeOfEmb`: The prime of `E` induced by an embedding `σ : E →+* F` into an ultrametric
  normed field over `ℚ_p`: the centre on the integers of `E` of the valuation ring
  `{x : E | ‖σ x‖ ≤ 1}`.
* `New.Data.placeOfInt`: The infinite place of E named by the class of the integer ν modulo q₁ if ν
  is prime to q₁, and the identity place otherwise.
* `New.Data.lowColumns`: the number of columns at `τ` of height below `n_{j+1}` and different
  from `1`.
-/

noncomputable section

namespace New.Data

/-! ## Induced primes and marked sets -/

section MarkedDefs

open _root_.GRHReadable.Finset _root_.Finset

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  (Λ : Finset (FinPlace D.E))

/-- A full mark: a marked set that contains, for each a-place `τ`, the prime induced by `τ` or its
conjugate. -/
structure IsFullMark extends D.IsMarked Λ where
  /-- For each a-place, `Λ` contains its induced prime or the conjugate of that prime. -/
  mem_or_star_mem : ∀ τ ∈ D.aPlaces, inducedPlace τ ∈ Λ ∨ star (inducedPlace τ) ∈ Λ

open scoped _root_.Classical in
/-- The places inducing a prime of `Λ`: the infinite places of `E` whose induced prime above `p`
lies in `Λ`. -/
abbrev placesInducing : Finset D.Φ := {σ : D.Φ | inducedPlace σ ∈ Λ}

open scoped _root_.Classical in
/-- The places inducing the conjugate of a prime of `Λ`: the infinite places of `E` whose induced
prime above `p` is conjugate to a prime of `Λ`. -/
abbrev placesInducingConj : Finset D.Φ := {σ : D.Φ | star (inducedPlace σ) ∈ Λ}

end MarkedDefs

/-! ## Existence and properties of marked sets above a non-split prime -/

section MarkedPrimes

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Parameters _root_.Real _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

variable {P : Parameters} {D : Data P} {p : ℕ} [hq : Fact p.Prime]

/-- For an exceptional prime `p` the order `o₀` of `-p` modulo `q₀` is odd. -/
lemma IsExceptional.odd_o₀ {p : ℕ} (h : D.IsExceptional p) : Odd (D.o₀ p) := by
  grind [IsExceptional]

/-- `D.ceilLogLifts p`, the least natural number `k` with `m ≤ p ^ k`, is at most `D.towerExp`, the
exponent `s` with `2 ^ s = m ^ 22`. -/
lemma ceilLogLifts_le_towerExp : D.ceilLogLifts p ≤ D.towerExp := by
  obtain ⟨e, hm, hs⟩ := D.exists_m_eq_two_pow
  refine clog_le_of_le_pow (hm.trans_le ?_)
  exact (Nat.pow_le_pow_right two_pos (by lia)).trans (Nat.pow_le_pow_left hq.out.two_le D.towerExp)

/-- The number `ceilLogLifts p`, the least `𝔯` with `m ≤ p ^ 𝔯`, is bounded in order of magnitude by
`log (log x₁)`: it is at most `s` (`ceilLogLifts_le_towerExp`). -/
instance instHasLogUpperCastRealCeilLogLiftsLogLogX₁ : D.HasLogUpper (D.ceilLogLifts p) (Real.log D.logX₁) :=
  D.hasLogUpper_of_le (A := D.towerExp) ceilLogLifts_le_towerExp

variable (D) [PadicPlace p]

/-! ### Induced primes and the existence of a marked set -/

/-- Multiplying `σ` by `τ` pulls the induced prime back along `τ` in `Gal(E/K)`, that is, moves it
by `τ⁻¹`. The action `•` of infinite places on primes is this pullback. -/
lemma inducedPlace_mul (σ τ : D.Φ) : D.inducedPlace (σ * τ) = τ • inducedPlace σ := by
  ext
  simp [inducedPlace, phi_mul]

/-- For p inert in K and e odd, the prime induced by (−p^e)σ is the conjugate of the prime
induced by σ. -/
lemma inducedPlace_neg_pow_mul_of_odd (h_inert : chiK P.d p = -1) {e : ℕ} (he : Odd e) (σ : D.Φ) :
    D.inducedPlace (D.placeOfInt (-p ^ e) * σ) = star (inducedPlace σ) := by
  rw [mul_comm, inducedPlace_mul]
  exact (smul_eq_star_iff_of_inert (D.p_mem_inducedPlace σ) h_inert).2
    ⟨e, by rw [placeOfInt_pow, he.neg_pow], he⟩

variable {D} {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

/-- Let `p` be a prime with `(p/d) = -1`. Two places induce the same prime or conjugate primes
exactly when they differ by a power of `D.placeOfInt (-p)`, the place of the class of `-p` modulo
`q₁`. -/
lemma inducedPlace_eq_or_star_iff (h_inert : chiK P.d p = -1) (σ τ : D.Φ) :
    D.inducedPlace σ = inducedPlace τ ∨ inducedPlace σ = star (inducedPlace τ) ↔
      ∃ i : ℕ, σ = D.placeOfInt (-p) ^ i * τ := by
  -- Even powers of `-p` fix a prime above `p` (`smul_eq_self_iff_of_inert`), odd powers conjugate
  -- it.
  have h_div : inducedPlace σ = (σ / τ) • inducedPlace τ := by
    rw [← inducedPlace_mul, mul_div_cancel]
  rw [h_div, smul_eq_self_iff_of_inert (D.p_mem_inducedPlace τ) h_inert,
    smul_eq_star_iff_of_inert (D.p_mem_inducedPlace τ) h_inert]
  grind [Nat.even_or_odd, div_eq_iff_eq_mul]

/-! ### Properties of marked sets -/

/-- A marked set has at most `f` primes, `f` being the number of infinite places of `E`: each of its
primes is induced by one of them. -/
lemma IsMarked.card_le (h : D.IsMarked Λ) : #Λ ≤ D.f :=
  card_le_card_of_surjOn inducedPlace fun l hl ↦
    (h.induced_by_aPlace l hl).imp fun τ hτ ↦ ⟨mem_univ τ, hτ.2⟩

/-- For a marked set `Λ` and odd `e`, multiplication by the place named by `-p ^ e` carries the
places whose conjugate induced prime lies in `Λ` onto the places whose induced prime lies in `Λ`. -/
lemma IsMarked.neg_pow_mul_mem_placesInducing_iff (h : D.IsMarked Λ) {e : ℕ} (he : Odd e)
    (σ : D.Φ) :
    D.placeOfInt (-p ^ e) * σ ∈ placesInducing Λ ↔ σ ∈ placesInducingConj Λ := by
  simp [D.inducedPlace_neg_pow_mul_of_odd h.isExceptional.chiK_eq_neg_one he]

/-- Let `Λ` be a marked set of primes of `E`: in particular each prime of `Λ` is induced by an
a-place, and `p` is exceptional, so it is inert in `K` and `-p` has odd order modulo `q₀`. If
`inducedPlace σ` or its conjugate lies in `Λ`, then `σ` is not a b-place. -/
lemma IsMarked.notMem_bPlaces (h : D.IsMarked Λ) (σ : D.Φ)
    (hσ : inducedPlace σ ∈ Λ ∨ star (inducedPlace σ) ∈ Λ) : σ ∉ D.bPlaces := by
  intro h_bPlace
  -- An a-place induces the prime of `σ` or its conjugate, so it lies on the orbit of `σ` under
  -- `-p`.
  obtain ⟨τ, h_aPlace, h_ind⟩ : ∃ τ ∈ D.aPlaces,
      inducedPlace τ = inducedPlace σ ∨ inducedPlace τ = star (inducedPlace σ) := by
    grind [h.induced_by_aPlace]
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, τ = D.placeOfInt (-p) ^ i * σ :=
    (inducedPlace_eq_or_star_iff h.isExceptional.chiK_eq_neg_one τ σ).1 h_ind
  -- Modulo `q₀` an a-place has class `1` and a b-place has class `-1`, so `(-p) ^ i ≡ -1`.
  set c : (ZMod P.q₀)ˣ := P.placeClass (P.q₀.dvd_mul_right _) (D.placeOfInt (-p))
  have h_neg : -c ^ i = 1 := by
    simpa [aPlaces, placeClass_of_mem_bPlaces, h_bPlace, c] using h_aPlace
  -- Raising this to the odd order `o₀` of `-p` gives `1 ≡ -1` modulo `q₀`.
  have h_order : c ^ D.o₀ p = 1 := by rw [o₀, pow_orderOf_eq_one]
  have h_eq : (1 : (ZMod P.q₀)ˣ) = -1 :=
    calc (1 : (ZMod P.q₀)ˣ) = (-c ^ i) ^ D.o₀ p := by rw [h_neg, one_pow]
      _ = -(c ^ D.o₀ p) ^ i := by rw [h.isExceptional.odd_o₀.neg_pow, pow_right_comm]
      _ = -1 := by rw [h_order, one_pow]
  exact P.d_pow_ne_neg_one 0 (by simpa using congrArg Units.val h_eq)

/-- At a place whose induced prime, or its conjugate, lies in a marked set, the weight is `a / x₁`,
because such a place is not a b-place. -/
lemma IsMarked.cast_weight_eq (h : D.IsMarked Λ) (σ : D.Φ)
    (hσ : inducedPlace σ ∈ Λ ∨ star (inducedPlace σ) ∈ Λ) :
    (D.weight σ : ℝ) = D.a / D.x₁ := by
  rw [cast_weight, ite_eq_right (h.notMem_bPlaces σ hσ)]

/-! ### Collisions and full marks -/

/-- Let `Λ` be a full mark: a marked set that contains, for each a-place, the induced prime or its
conjugate. A collision outside `placesInducing Λ` is a pair `(τ, e)` with `e` odd such that `τ` and
its product with the place `D.placeOfInt (-p ^ e)` are a-places that induce no prime of `Λ`. Then
`collisionSum`, the sum of `D.a / p ^ e` over these collisions, is zero. -/
lemma IsFullMark.collisionSum_placesInducing_eq_zero (h : D.IsFullMark Λ) :
    D.collisionSum p (placesInducing Λ) = 0 := by
  -- In a collision `(τ, e)` the a-place `τ` induces no prime of `Λ`, so it induces the conjugate of
  -- one. As `e` is odd, the partner `-p ^ e τ` then induces a prime of `Λ`: there is no collision.
  have h_none (τ : D.Φ) (e : ℕ) : ¬D.IsCollision p (placesInducing Λ) τ e := by
    intro hc
    obtain ⟨-, h_odd, -⟩ := hc.ne_and_odd_and_dvd
    obtain ⟨-, hτ, h_partner⟩ := hc
    obtain ⟨h_aPlace, h_notMem⟩ : τ ∈ D.aPlaces ∧ τ ∉ placesInducing Λ := mem_sdiff.1 hτ
    have h_conj : τ ∈ placesInducingConj Λ := by
      simpa using (h.mem_or_star_mem τ h_aPlace).resolve_left (by simpa using h_notMem)
    exact notMem_sdiff_of_mem_right
      ((h.toIsMarked.neg_pow_mul_mem_placesInducing_iff h_odd τ).2 h_conj) h_partner
  simp [collisionSum, h_none]

end MarkedPrimes

/-! ## The cost of the low columns at the places inducing `Λ` -/

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.ChainValuation
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# p-adic gauge bounds for chains of theta lifts and restrictions to `Y_m`

This file proves that the value of a chain of theta lifts is a sum over classes. It deduces a
general p-adic gauge bound for the chain. It then gives gauge and norm bounds for the restriction
`New.Data.restrictToY` to `Y_m`, and describes the values of source forms. `New.weylGauge` is the
gauge of a vector at a finite point `g`: a maximum of p-adic absolute values read through the
embedding ι of `[PadicPlace p]`. `New.GaugeLe d c φ` says that `φ g` has gauge at most `c` at
`g * d` for all `g`.

## Main definitions and results

* `New.Data.chainCombination_eq_sum`: take a chain that is jointly invariant for the kernels
  `D.liftKernel ϑ`. Its value at `g D.m` is a sum over tuples of classes for the levels
  `D.levelX j`, `j < D.m`, and over the tuples x in the support of Ψ. The terms are the kernel
  products times Ψ x.
* `New.Data.IsWeakChainDatum.gaugeLe_chain`: let `Ψ` be a weak chain datum for the twist `ϑ`, and
  let the places of `ϑ` have norm prime to `p`. Suppose every datum of the chain, changed by an
  operator `t j` that commutes with the levels, multiplies gauges by at most `p ^ r j` from the base
  point `d j` to `d (j + 1)`. Then the `Ψ`-combination of the chains sends a source form of gauge at
  most 1 at `d 0` to a form of gauge at most `p ^ ∑ r j` at `d D.m`.

Throughout, `D : Data P` fixes a CM field `E = D.E`, primes `p₀`, `p₁`, `N = D.N`, an integer
`π = D.piN` of `E` with `π π̄ = N`, and a length `m = D.m`. The type `D.X j` indexes a basis of a
definite hermitian space `X_j` over `E`, and `Gf D.E (D.X j)` is the group of finite adelic points
of its unitary group. Forms on `X_j` (`D.FormX j`) are algebraic automorphic forms on this group.
The level of `X_j` is `D.levelX j`, the elements of the integral subgroup `D.chosenLevel` whose last
row is `(0, …, 0, 1)` modulo `π`. Source forms are the forms on `X_0` fixed by `D.levelX 0`.

Notions from other files:
* `New.Data.Twist`: A twist: a tame character (`New.Data.TameChar`) whose tame part is non-trivial
  at every place of its set Q.
* `New.Data.Translations`: Tuples (x_j) of finite adelic matrices with rows X_{j+1} and columns X_j,
  the translations that define the data of a chain.
* `New.IsJointlyInvariant`: the tensor ∑_x L_x ⊗ Φ_{x,m−1} ⊗ ⋯ ⊗ Φ_{x,0} is unchanged by the joint
  action of the levels K_j, j < m.
* `New.Data.translateDatum`: The j-th datum of the tuple x: the normalised vacuum of Hom(X_j,
  X_{j+1}) translated by the finite Heisenberg operator of x_j.
* `New.Data.piNPlaces`: the set of primes dividing `π`, where `π π̄ = N`.
-/

noncomputable section

namespace New.Data

/-!
## Standard data at p and the chain value as a sum over classes

Ψ is a finitely supported function on tuples x of translations, and `New.Data.IsWeakChainDatum`
records where these are integral, that the coefficients Ψ x are integral away from the twist, and
that the combination is jointly invariant under the levels.
-/

section StandardData

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Parameters _root_.GRHReadable.New.Space

variable {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime]

/-- Let x be an admissible tuple of translations for q (the `x_j` become integral at the places
prime to q after multiplication by the image of `New.Data.piMBar`), and S a set of places such that
at each w in S, q is not in w, and δ is `New.Data.piMBar` or the conjugate of w is not chosen. Then
x_j lies in `integralAfter δ S`. -/
lemma mem_integralAfter_of_mem_admissibleTranslations {q : ℕ} {x : D.Translations} {j : ℕ}
    {δ : NumberField.RingOfIntegers P.K}
    {S : FinPlace (P.E D.towerExp) → Prop} (hx : x ∈ D.admissibleTranslations q)
    (hS : ∀ w : FinPlace D.E, S w → ↑q ∉ w.asIdeal ∧ (δ = D.piMBar ∨ ¬D.IsChosen (star w))) :
    x j ∈ integralAfter δ S := by
  intro i w hw
  obtain ⟨hq, hδ⟩ := hS w hw
  -- `star piM * x j i` is integral at `w`, and `star piM` is the image of `piMBar`, so it is
  -- enough that `δ * x j i` is at most as large at `w`
  refine (hx j i w hq).trans' ?_
  have h_coe (y : NumberField.RingOfIntegers P.K) : algebraMap P.K D.E y = (algebraMap
      (NumberField.RingOfIntegers P.K) (NumberField.RingOfIntegers D.E) y : D.E) := rfl
  rcases hδ with rfl | not_chosen
  · simp [h_coe]
  -- if `star w` is not chosen, `piMBar` is a unit at `w`, while `δ` is integral
  have h_unit : w.valuation D.E
      (algebraMap (NumberField.RingOfIntegers P.K) (NumberField.RingOfIntegers D.E) D.piMBar : D.E)
        =
        1 := w.valuation_eq_one_iff_notMem.2 (by simpa [IsChosen] using not_chosen)
  simpa [h_unit, h_coe] using mul_le_of_le_one_left' (w.valuation_le_one
    (algebraMap (NumberField.RingOfIntegers P.K) (NumberField.RingOfIntegers D.E) δ))

variable {D} {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}

/-- **A chain of lifts is a plain sum.** Let `D.liftKernel ϑ j` be the theta kernel from forms on
`X_j` to forms on `X_{j+1}` for the twist `ϑ`, and let the tensor `∑ x, Ψ x • ⊗ⱼ Φ x j` of data be
jointly invariant under the levels `D.levelX j`, `j < D.m`. Let `φ` be a source form, a form on
`X_0` fixed by its level. The form `chainCombination ϑ Ψ Φ D.m φ` is the sum over `x` of `Ψ x` times
the result of `D.m` successive lifts of `φ` with data `Φ x`. Its value at `g D.m` is the sum, over
tuples `c` of classes for these levels and over `x` in the support of `Ψ`, of `Ψ x` times
`kernelProduct`: the kernels at the points `classPoints c g`, applied in turn to the value of `φ` at
the first point. -/
theorem chainCombination_eq_sum {Φ : D.Translations → ∀ j : ℕ, (D.homX j).finitePart}
    (h_inv : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x : D.Translations ↦ Ψ x • LinearMap.id) Φ)
    (φ : D.SourceForm) (g : ∀ j : ℕ, Gf D.E (D.X j)) :
    (chainCombination ϑ Ψ Φ D.m φ).val (g D.m) =
      ∑ c : ∀ j : Fin D.m, StdClasses (D.levelX j), ∑ x ∈ Ψ.support,
        Ψ x • kernelProduct (D.liftKernel ϑ) (Φ x) φ (classPoints c g) D.m := by
  -- The classes for the levels below `D.m` have trivial automorphism groups.
  have free (j : ℕ) (hj : j < D.m) : ∀ g, classAut stdRatPoints (D.levelX j) g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel inf_le_left (by grind [card_X, D.n_mono hj.le])
  simpa [Finsupp.sum] using h_inv.sum_chain_eq_sum_kernelProduct _ free φ.prop g

end StandardData

/-!
## Valuation bound for chains with data changed by commuting operators

`New.Kernel.raises` collects the data whose kernel multiplies gauges by at most a constant.
-/

section ChainValuation

open _root_.GRHReadable.Finset _root_.Finset _root_.Real

variable {P : Parameters} {D : Data P}
  {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}

/-- Let the tensor of data `∑ x, Ψ x • ⊗ⱼ Φ x j` be jointly invariant: it is unchanged when `Φ x j`
is moved by `(D.liftKernel ϑ j).ω (a j, a (j + 1))`, for `a j` in the level `D.levelX j` and
`a j = 1` for `j ≥ m = D.m`. Let the `Ψ x` be integral at `p`, and let the kernel of each `Φ x j`
send vectors of gauge `c` at `g * d j` to vectors of gauge at most `p ^ r j * c` at `g' * d (j + 1)`
(`raises`). Then the `Ψ`-combination of the chains of `m` lifts sends a source form of gauge at most
`1` at `d 0` to a form of gauge at most `p ^ ∑ j < m, r j` at `d m`. -/
lemma gaugeLe_chainCombination {Φ : D.Translations → ∀ j : ℕ, (D.homX j).finitePart}
    (h_inv : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x : D.Translations ↦ Ψ x • LinearMap.id) Φ)
    (h_int : ∀ x : D.Translations, ‖ιₚ (Ψ x)‖ ≤ 1) (d : ∀ j : ℕ, Gf D.E (D.X j)) {r : ℕ → ℝ}
    (h_raise : ∀ x ∈ Ψ.support, ∀ j < D.m,
      Φ x j ∈ (D.liftKernel ϑ j).raises (d j) (d (j + 1)) (p ^ r j))
    {φ : D.SourceForm} (hφ : GaugeLe (d 0) 1 φ.val) :
    GaugeLe (d D.m) (p ^ ∑ j ∈ range D.m, r j) (chainCombination ϑ Ψ Φ D.m φ) := by
  -- The value at `h` is a plain sum of products of kernels, each of gauge at most `∏ p ^ r j`. The
  -- gauge is ultrametric, so the whole sum obeys the same bound.
  intro h
  obtain ⟨g, rfl⟩ : ∃ g : ∀ j : ℕ, Gf D.E (D.X j), g D.m = h := ⟨Pi.mulSingle D.m h, by simp⟩
  rw [chainCombination_eq_sum h_inv]
  refine weylGauge_sum_le _ (by positivity) fun c _ ↦
    weylGauge_sum_le _ (by positivity) fun x hx ↦ ?_
  have h_term : weylGauge D.columnCount (D.lastEntry D.m) (g D.m * d D.m)
      (kernelProduct (D.liftKernel ϑ) (Φ x) φ.val (classPoints c g) D.m) ≤
      (∏ j ∈ range D.m, max ((p : ℝ) ^ r j) 0) * 1 := by
    simpa only [classPoints_of_le c g le_rfl] using apply_kernelProduct_le_prod_mul (D.liftKernel ϑ)
      (fun j g ↦ weylGauge D.columnCount (D.lastEntry j) (g * d j)) (by simp) (h_raise x hx) hφ
      (classPoints c g)
  grw [weylGauge_smul, h_term, h_int]
  simp [rpow_nonneg, rpow_sum_of_pos, NeZero.pos]

/-- Let `Ψ` be a weak chain datum for the twist `ϑ`: the tensor `∑ x, Ψ x • ⊗ⱼ D.translateDatum x j`
is invariant under the joint action of the levels `D.levelX j`, `j < m = D.m`, and the `Ψ x` are
integral at the primes that do not divide `ϑ.normQ`, such as `p` (`hQ`). Let `t j` be linear
operators on the finite part of `D.homX j`, and let `d j` be base points. Suppose that (a) the `t j`
commute with the action of `D.levelX j × D.levelX (j + 1)` on the data `D.translateDatum x j`, `x`
in the support of `Ψ`; (b) the theta kernel of each `t j (D.translateDatum x j)` sends vectors of
gauge at most `c` at `g * d j` to vectors of gauge at most `p ^ r j * c` at `g' * d (j + 1)`
(`raises`); (c) the source form `φ` has gauge at most `1` at `d 0`. Then the `Ψ`-combination of the
chains of `m` lifts with data `t j (D.translateDatum x j)` sends `φ` to a form of gauge at most
`p ^ ∑ j < m, r j` at `d m`. -/
lemma IsWeakChainDatum.gaugeLe_chain (h_weak : IsWeakChainDatum ϑ Ψ) (hQ : p.Coprime ϑ.normQ)
    (t : ∀ j : ℕ, Module.End ℂ (D.homX j).finitePart)
    (ht : ∀ j : ℕ, ∀ x ∈ Ψ.support, ∀ a : D.levelX j, ∀ b ∈ D.levelX (j + 1),
      (D.liftKernel ϑ j).ω (a, b) (t j (D.translateDatum x j)) =
        t j ((D.liftKernel ϑ j).ω (a, b) (D.translateDatum x j)))
    (d : ∀ j : ℕ, Gf D.E (D.X j)) {r : ℕ → ℝ}
    (h_raise : ∀ x ∈ Ψ.support, ∀ j < D.m,
      t j (D.translateDatum x j) ∈ (D.liftKernel ϑ j).raises (d j) (d (j + 1)) (p ^ r j))
    {φ : D.SourceForm} (hφ : GaugeLe (d 0) 1 φ.val) :
    GaugeLe (d D.m) (p ^ ∑ j ∈ range D.m, r j)
      (chainCombination ϑ Ψ (fun (x : D.Translations) (j : ℕ) ↦ t j (D.translateDatum x j))
        D.m φ) := by
  -- The changed data are still jointly invariant, as the `t j` commute with the levels.
  have h_inv : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x ↦ Ψ x • LinearMap.id) fun x j ↦ t j (D.translateDatum x j) := fun a ha β ↦ by
    -- apply the invariance of the original data to `β` composed with the tensor of the `t j`
    simpa +contextual [*] using
      h_weak.isJointlyInvariant a ha (β ∘ₗ TensorChain.map (fun j ↦ t j) D.m)
  exact gaugeLe_chainCombination h_inv (fun x ↦ by simpa using h_weak.integral x p hQ ιₚ) d h_raise
    hφ

lemma norm_star_piMBar_le_one : ‖ιₚ (star D.piMBar)‖ ≤ 1 :=
  norm_le_one_of_isIntegral (ιₚ.comp (starRingEnd _)) D.piMBar.prop.algebraMap

end ChainValuation

end New.Data

/-! ## Gauge and norm bounds for the restriction of forms -/

/-! ## Values of source forms -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.ChainDatumExpansion
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.TensorChain end GRHReadable.New.TensorChain
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Two invariant sums of translates attached to a chain datum

A chain datum `Ψ` has a plain tensor `φ♭` and a glued tensor `Glue φ♭`, and the latter is jointly
invariant. Expanding the gluing writes `Glue φ♭` as a double sum of translates of the vacuum
(`IsChainDatum.gluedTensor_eq_sum_translates`), and collecting its terms gives a weak chain datum
(`IsChainDatum.exists_isWeakChainDatum_compositeLift_eq`); this serves for sums of norms and for the
primes `p ≠ N`. The projection on vacua above `N` takes `Glue φ♭` to `φ♭`, so `φ♭` is jointly
invariant too (`IsChainDatum.isWeakChainDatum`); this serves for `p = N`.

Notions from other files:
* `D : Data P`: a CM field `E` with `f` infinite places, spaces `X_0, …, X_m` over it in a chain of
  `m` theta lifts, `X_j` of rank `n_j`, and a prime level `N = π π̄` with `π = D.piN`.
* `D.piNPlaces`: the places `w ∣ π`.
* `D.X j = D.InitIndex j ⊕ Unit`: the basis indices of `X_j`; the last one is the `Unit` summand.
* A tuple of translations `t`: a finite adelic matrix `t j` for each `j`, with rows indexed by
  `X_{j+1}` and columns by `X_j`. It is admissible for `q` if each `t j`, times the conjugate of
  `D.piM`, is integral at the places prime to `q`.
* `D.translateDatum t j`: the integral vacuum of `Hom(X_j, X_{j+1})` translated by the matrix `t j`.
* `D.gluedDoubleLiftDatum v i`: the gluing, the sum over `y` modulo `N` of the translates of
  `v (2 i) ⊗ v (2 i + 1)` by the last column `-y / N` and the last row `-ȳ / N`.
* `plainTensor Ψ`, `gluedTensor Ψ`: the tensors `φ♭ = ∑ x, Ψ x • ⊗ⱼ translateDatum x j` and
  `Glue φ♭`.
* `IsAdmissibleCombination v A q d p B z`: `z = ∑ x, r x • v x` with `r` supported in `A`, each
  `d * r x` integral away from `q` and, if `p` holds, all conjugates of `r` of `ℓ¹`-norm at most
  `B`.
* `IsChainDatum ϑ Ψ`, `IsWeakChainDatum ϑ Ψ`: admissible coefficients whose glued, respectively
  plain, tensor is jointly invariant under the levels `D.levelX j`; the conditions on support and
  sum of norms are weaker for a weak chain datum.

## Relation to the literature

See `New.UpperBound.Divisibility.LocalDivisibility` for related work.
-/

namespace New.Data

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.Space _root_.GRHReadable.New.TensorChain

variable {P : Parameters} (D : Data P)

variable {D} in
/-- A place `w` above the level `N` does not divide `ϑ.normQ`, the product of the norms of the
places in the finite set `ϑ.Q` of the tame character `ϑ`. -/
lemma TameChar.normQ_notMem_of_N_mem (ϑ : D.TameChar) {w : FinPlace D.E}
    (hw : ↑D.N ∈ w.asIdeal) : ↑ϑ.normQ ∉ w.asIdeal :=
  w.isPrime.notMem_of_isCoprime_of_mem ϑ.coprime.coprime_mul_left.cast hw

/-- Let the tuple of translations `t` vanish at the places above `N` and let the matrix `z` vanish
at all other places, that is, outside `D.piNPlaces` and its conjugate. Then translating the integral
vacuum by `t j` and then by `z` is translating it by `z + t j`: as the supports are disjoint, there
is no phase. -/
lemma heisenbergFinPart_translateDatum_of_disjoint {t : D.Translations}
    (ht : ∀ (j : ℕ) (k : D.X (j + 1) × D.X j) (w : FinPlace D.E), ↑D.N ∈ w.asIdeal → t j k w = 0)
    (j : ℕ) (z : D.X (j + 1) × D.X j → 𝔸f D.E)
    (hz : ∀ (k : D.X (j + 1) × D.X j) (w : FinPlace D.E),
      w ∉ D.piNPlaces → star w ∉ D.piNPlaces → z k w = 0) :
    (D.homX j).heisenbergFinPart z (D.translateDatum t j) =
      (D.homX j).heisenbergFinPart (z + t j) (D.translateDatum 0 j) := by
  have h_orth (k : D.X (j + 1) × D.X j) : star (t j k) * z k = 0 := by
    ext w
    by_cases hw : ↑D.N ∈ w.asIdeal
    · simp [ht j k (star w) (by simpa using hw)]
    · rw [D.isSplitLevel_piNPlaces.natCast_mem_iff, not_or] at hw
      simp [hz k w hw.left hw.right]
  ext1
  simp [translateDatum, finHeisenbergOp_finHeisenbergOp, dotProduct, h_orth]

open scoped _root_.Classical in
/-- Let the translations `t` vanish at the places above `N`. Then `D.gluedDoubleLiftDatum` is a sum
over the vectors `y` on `X_{2i+1}` of classes modulo `N` at each place `w ∣ π` (`D.piNPlaces`). Its
term is the tensor of the translates of the integral vacuum by `t (2 i)` plus `poleColumn`, the
matrix with last column `-y / N` at the `w ∣ π`, and by `t (2 i + 1)` plus `poleRow`, the matrix
with last row `-ȳ / N` at their conjugates. -/
lemma gluedDoubleLiftDatum_translateDatum {t : D.Translations}
    (ht : ∀ (j : ℕ) (k : D.X (j + 1) × D.X j) (w : FinPlace D.E), ↑D.N ∈ w.asIdeal → t j k w = 0)
    (i : ℕ) :
    D.gluedDoubleLiftDatum (D.translateDatum t) i = ∑ y : D.X (2 * i + 1) → D.piNPlaces → ZMod D.N,
      (D.homX (2 * i)).heisenbergFinPart (poleColumn (D.InitIndex (2 * i)) y + t (2 * i))
          (D.translateDatum 0 (2 * i)) ⊗ₜ
        (D.homX (2 * i + 1)).heisenbergFinPart
          (poleRow (D.InitIndex (2 * i + 1 + 1)) y + t (2 * i + 1))
          (D.translateDatum 0 (2 * i + 1)) := by
  simp only [gluedDoubleLiftDatum, doubleLiftGluing, LinearMap.sum_apply, map_tmul,
    D.heisenbergFinPart_translateDatum_of_disjoint ht _ _
      fun k w hw _ ↦ poleColumn_apply_eq_zero _ k w hw,
    D.heisenbergFinPart_translateDatum_of_disjoint ht _ _
      fun k w _ hw_star ↦ poleRow_apply_eq_zero _ k w hw_star]

/-- The tensor `⊗ⱼ translateDatum t j` of the translates of the integral vacuum by `t`, grouped by
double lifts and not glued. -/
noncomputable def ungluedVacuum (t : D.Translations) : D.ChainTensor :=
  pure (fun i : ℕ ↦ D.translateDatum t (2 * i) ⊗ₜ D.translateDatum t (2 * i + 1)) (D.ϱ + 1)

variable {D} in
/-- The plain tensor of `Ψ` is `∑ x, Ψ x • D.ungluedVacuum x`. -/
lemma plainTensor_eq_sum_ungluedVacuum (Ψ : D.Translations →₀ ℂ) :
    plainTensor Ψ = Ψ.sum fun (x : D.Translations) (c : ℂ) ↦ c • D.ungluedVacuum x :=
  rfl

variable {D} in
/-- Adding a tuple `z` that vanishes at the places not above `N` to a tuple that is admissible for
`q` gives a tuple that is admissible for `q N`. -/
lemma add_mem_admissibleTranslations_mul_N {q : ℕ} {t z : D.Translations}
    (ht : t ∈ D.admissibleTranslations q) (hz : z ∈ D.supportedTranslations D.N) :
    t + z ∈ D.admissibleTranslations (q * D.N) := by
  intro j k w hw
  rw [Nat.cast_mul, w.isPrime.mul_mem_iff_mem_or_mem, not_or] at hw
  simpa [hz j k w hw.right] using ht j k w hw.left

variable {D}

/-- Suppose that the plain tensor `∑ x, Ψ x • ⊗ⱼ translateDatum x j`, with the factors grouped in
pairs `2 i, 2 i + 1` (the double lifts), is fixed by every tuple `b j ∈ D.levelX j` with `b m = 1`.
Then the same sum, with `m` single factors, is jointly invariant: for every tuple `b` with `b j = 1`
for all `j ≥ m` and every linear map from the `m`-fold tensor product to the functions on the Weyl
indices of `X_m`, the sum before and after the action of `b` has the same image. -/
lemma isJointlyInvariant_of_plainTensor {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
    (h_plain : (plainTensor Ψ).IsInvariant ϑ) :
    IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x : D.Translations ↦ Ψ x • LinearMap.id) D.translateDatum := by
  -- `T` regroups the `ϱ + 1` pairs into `m = 2 (ϱ + 1)` single factors.
  let S (j : ℕ) : Type := (D.homX j).finitePart
  let T : D.ChainTensor →ₗ[ℂ] TensorChain S (2 * (D.ϱ + 1)) :=
    TensorChain.lift (liftInPairs (M := fun j ↦ TensorChain S j) fun j ↦
      TensorProduct.mk ℂ (S j) (TensorChain S j)) (1 : ℂ) (D.ϱ + 1)
  have hT (f : ∀ j : ℕ, S j) :
      T (pure (fun i : ℕ ↦ f (2 * i) ⊗ₜ f (2 * i + 1)) (D.ϱ + 1)) = pure f (2 * (D.ϱ + 1)) :=
    (lift_pure ..).trans (compUpTo_liftInPairs_tmul ..)
  rw [show D.m = 2 * (D.ϱ + 1) from D.m_eq_two_mul_varrho_add_two]
  intro b hb β
  have h_inv : β (T (TensorChain.map (twoKernelAction (D.liftKernel ϑ) fun j ↦ b j) (D.ϱ + 1)
      (plainTensor Ψ))) = β (T (plainTensor Ψ)) := by
    rw [h_plain b (hb _ le_rfl)]
  simpa [plainTensor, twoKernelAction, ← hT, Finsupp.sum] using h_inv

/-- A place `w` above the level `N` divides neither the principal level `D.M` nor `ϑ.normQ`, the
product of the norms of the places in the finite set `ϑ.Q` of the tame character `ϑ`. -/
lemma TameChar.M_mul_normQ_notMem_of_N_mem (ϑ : D.TameChar) {w : FinPlace D.E}
    (hw : ↑D.N ∈ w.asIdeal) : ↑(D.M * ϑ.normQ) ∉ w.asIdeal := by
  have h_gProd : ↑D.M ∉ w.asIdeal := by
    simpa [← piM_mul_star, IsChosen, w.isPrime.mul_mem_iff_mem_or_mem]
      using D.not_isChosen_of_N_mem hw
  simpa [w.isPrime.mul_mem_iff_mem_or_mem, h_gProd] using ϑ.normQ_notMem_of_N_mem hw

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.ValuationAtNonSplitPrimes
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Kernel end GRHReadable.New.Kernel
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Valuations of lifts at non-split primes

This file concerns a non-split prime `p`, for a p-adic place of ℂ. Fix a marked set `Λ` of primes
of `D.E` above `p` (`New.Data.IsMarked`), and write 𝔯 = `D.ceilLogLifts p`. For a weak chain datum
`Ψ` for a twist `ϑ` of level prime to `p`, this file moves Hecke operators at `Λ` from the source
onto the data of the lifts, where each term is a lift evaluated at a neighbor. It then bounds the
gauge of the restricted chain on the image of powers of the scaled Hecke operators.

## Main definitions and results

* `New.Data.IsMarked.ω_ofSplitPlaces_mem_raises`: the bound for one lift evaluated at a neighbor.
* `New.Data.IsWeakChainDatum.exists_sum_heckeSplit_lift_eq_smul`: at a prime of `Λ` of norm
  `q = z ^ 2`, with t = `D.t`, the operator `z ^ ((t + 1) i) * q ^ i.choose 2 • T_i` passes through
  one lift as an integral combination of the Hecke operators `T_{i'}` with i' ≤ i.
* `New.Data.IsWeakChainDatum.exists_sum_heckeSplit_lift_eq_pow_smul`: so for i ≤ 𝔯 the same holds
  with the factor `p ^ (f 𝔯 t)`, where f = `D.f`.
* `New.Data.IsWeakChainDatum.exists_sum_heckeSplit_chain_eq_pow_smul`: the iteration of this over
  the lifts of the chain.
* `New.Data.IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator`: the operators
  `New.Data.IsMarked.scaledHeckeOperator` are moved onto the data of the lifts, with a bound on the
  changed data that involves `New.Data.liftLoss`.
* `New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow`: the bound on the gauge of
  `New.Data.restrictedChain` on the image of the `m`-th power of the product of the operators
  `New.Data.IsMarked.scaledHeckeOperator`.

Notions from other files:
* `New.Data.N`: The level: a chosen prime N ≡ 1 mod q₂² with log N ∈ [λ, λ + √(log b)], where
  λ = `New.Data.logLevelTarget`.
* `New.Data.liftKernel`: The theta kernel of the lift from forms on X_j (`New.Data.FormX`) to forms
  on X_{j+1}. The finite unitary groups of X_j and X_{j+1} act on its data by ω.
* `New.chain`, `New.doubleLiftChain`, `New.TensorChain.lift`: The chain of theta lifts with data
  Φ_0, Φ_1, …, the same chain taken in pairs with data in S_{2i} ⊗ S_{2i+1}, and the chain with a
  tensor of data.
* `New.Data.IsMarked`: Λ is disjoint from its conjugate, each prime of Λ is induced by an a-place,
  and p is an exceptional non-split prime below the bound x₁.

## Relation to the literature

See `New.UpperBound.Divisibility.ValuationAtLevel` for related work.
-/

/-! ## One lift, evaluated at a neighbor -/

namespace New.Data

variable {P : Parameters} {D : Data P} {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)}

open _root_.Fact _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.Polynomial _root_.Real.Polynomial _root_.GRHReadable.New.SiegelWeil _root_.GRHReadable.New.Gf _root_.GRHReadable.New.Parameters _root_.GRHReadable.New.Kernel

/-! ## Hecke transfer along the chain of lifts -/

/-! ## The valuation on the image of the scaled Hecke operators -/

/-- The action `b ↦ ω (1, b)` of the finite unitary group of `X_{j+1}` on the data of the lift from
`X_j` to `X_{j+1}`. -/
noncomputable abbrev liftTargetRep (ϑ : D.TameChar) (j : ℕ) :
    Representation ℂ (Gf D.E (D.X (j + 1))) (D.homX j).finitePart :=
  (D.liftKernel ϑ j).ω.comp (.inr (Gf D.E (D.X j)) (Gf D.E (D.X (j + 1))))

open scoped _root_.Classical in
/-- Let `Λ` be a marked set of primes of `E = D.E` above `p`, and let `l ∈ Λ`. A tuple `g` of
components at the primes of `Λ` gives an element `ofSplitPlaces _ g` of the group of `X_{j+1}`.
Suppose that for every `u` in the double coset of `diag(ϖ 1_i, 1)` at `l` the action of
`g * Pi.mulSingle l u` sends `ψ` to a datum whose kernel multiplies `p`-adic gauges by at most `c`
(`Kernel.raises`). Then the action of `g` does so with the image of `ψ` under the Hecke operator
`heckeSplit` of this double coset. -/
lemma IsMarked.ω_heckeSplit_mem_raises (hΛ : D.IsMarked Λ) (ϑ : D.TameChar) (j : ℕ) (l : Λ)
    (hl_split : star l.val ≠ l.val) (i : ℕ) {ψ : (D.homX j).finitePart}
    {g : (l' : Λ) → GL (D.X (j + 1)) (LocField l'.val)} {c : ℝ}
    (h_raises : ∀ u ∈ basicDoubleCoset (D.X (j + 1)) l.val i,
      (D.liftKernel ϑ j).ω (1, ofSplitPlaces hΛ.star_notMem (g * Pi.mulSingle l u)) ψ ∈
        (D.liftKernel ϑ j).raises 1 1 c) :
    (D.liftKernel ϑ j).ω (1, ofSplitPlaces hΛ.star_notMem g)
        (heckeSplit (liftTargetRep ϑ j) hl_split i ψ) ∈
      (D.liftKernel ϑ j).raises 1 1 c := by
  let k := D.liftKernel ϑ j
  let ρ : Representation ℂ (Gf D.E (D.X (j + 1))) (D.homX j).finitePart := liftTargetRep ϑ j
  change k.ω (1, ofSplitPlaces hΛ.star_notMem g) (heckeSplit ρ hl_split i ψ) ∈ k.raises 1 1 c
  rw [heckeSplit, heckeGL, heckeFun_eq_sum_toFinset (by simp), map_sum]
  refine sum_mem fun u hu ↦ ?_
  have hu_mem : u.out ∈ basicDoubleCoset (D.X (j + 1)) l.val i := by simpa using hu
  have h_single : ofSplitPlaces hΛ.star_notMem (Pi.mulSingle l u.out) =
      ofSplitPlace hl_split u.out :=
    MonoidHom.noncommPiCoprod_mulSingle ..
  have h_join : k.ω (1, ofSplitPlaces hΛ.star_notMem g) (ρ (ofSplitPlace hl_split u.out) ψ) =
      k.ω (1, ofSplitPlaces hΛ.star_notMem (g * Pi.mulSingle l u.out)) ψ := by
    simp [k, ρ, Kernel.omega_omega, h_single]
  simpa [hu_mem, h_join] using h_raises u.out hu_mem

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.LocalDivisibility
attribute [-instance] _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The divisibility of the composite lift at each prime

This file bounds the gauge of the composite lift `New.Data.compositeLift` at a prime p, for a fixed
embedding ι : ℂ → ℂ_p; for p ≠ N it does so through the expansion `New.Data.restrictedChain` into
chains of `m` lifts. At the exceptional primes it uses the bound of
`New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator` for the elementary divisors of the
normalised Hecke operators `New.Data.IsMarked.scaledHeckeOperator`.

A form *has valuation at least* `v` if its gauge at the base point `1` is at most `p ^ (-v)`. The
*a-places* (`New.Data.aPlaces`) are the infinite places ≡ 1 modulo q₀. At a non-split prime `p < x₁`
that is not *exceptional* (`New.Data.IsExceptional`), the loss pays for all collisions between
a-places. For an exceptional prime `p < x₁`, a *full mark* is a choice `Λ` of one prime from each
conjugate pair induced by the a-places; the places *inducing* `Λ` are those that induce a prime of
`Λ`, the *odd* places those that induce the conjugate of one.

With `m` the number of lifts, `f` the number of infinite places of `E` and `a` the length of a long
row, the exponents below are built from the following numbers.

* `D.heckeScalingExponent l` is `a` times the number of a-places that induce the prime `l`.
* `D.collisionExponent p`, written `j_p`, is the ceiling of `2 m f a / p`.
* `D.collisionSum p ev` is the sum of `a / p ^ e` over the collisions `(τ, e)` outside the set of
  places `ev` (`New.Data.IsCollision`).

## Main definitions and results

* `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_one`: for p different from N and d, the chain
  of lifts keeps integrality.
* `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum`: at a non-split prime `p < x₁`
  the bounds for single lifts add up to the gain, less the loss and `m` times the collision sum.
* `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark`: for a full mark Λ, the bound
  for `New.Data.restrictedChain` on the image of the m-th power of the product of the operators
  `New.Data.IsMarked.scaledHeckeOperator`.
* `New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow`: this power keeps the integral
  source forms and is onto modulo `p ^ j_p` up to a small colength.
* `New.Data.exists_colengthDvd_gaugeLe_compositeLift`: there is a module of source forms whose
  integral members have colength at most l in the integral source forms, with
  l ≤ allowedLoss(p) · dim (source forms), and on whose ramified members the composite lift of a
  chain datum has valuation at least gain(p) − allowedLoss(p).
* `New.Data.exists_err_gaugeLe_compositeLift`: the same bound for all primes p, on a submodule of
  the integral ramified source forms, with losses err(p) such that every finite sum ∑ err(p) log p
  is at most `New.Data.errorUnit`.

Notions from other files:
* `New.GaugeLe d c φ`: for every `g`, the p-adic gauge of the value `φ g` at `g * d` is at most `c`.
* `New.ColengthDvd M N z`: the index of `N` in `M` divides `z`, that is, each finite family in `M`
  has combinations in `N` by a matrix whose determinant divides `z`.
* `New.IsOntoUpToColength p M n y c`: the endomorphism `y` keeps `M`, and `y (M) + p ^ n • M` has
  index dividing `p ^ l` in `M` for some natural number `l ≤ c`.
* `New.Data.allowedLoss`: 2·loss(p) for a non-split prime p < x₁ (`New.Data.loss`); otherwise 2mfb
  if p = N, and 0 if not.
* `New.Data.gain`: the divisibility asked of the chain of lifts at p.

## Relation to the literature

For each prime p and twist of conductor prime to p, the chain of theta lifts is divisible by the
predicted power of p, less an error, on a submodule of the ramified source forms whose colength per
dimension is at most that error. The errors times log p have a small sum, which gives the
divisibility side of the bound. p-integrality of single theta lifts is known in the literature.
Related work: X. Zhang, Non-vanishing mod p of theta lifts for (O(2n+1),Mp(4n)), 2022; Berger,
Arithmetic properties of similitude theta lifts, 2009; Prasanna, Integrality of a ratio of Petersson
norms, 2006.

At an inert prime p pairing two a-places, each lift may lose divisibility. Outside a sparse set of
such p, the chain regains the predicted power of p, up to about one lift's loss, on the image of
scaled Hecke operators above p applied once per lift. Once enlarged by a p-power multiple of all
source forms, this image has small colength. Hecke operators passing through theta lifts, p-power
scaling by weight and p-adapted lifts at ordinary p are known in the literature. Related work:
Rallis, Langlands' functoriality and the Weil representation, 1982; V. Lafforgue, Estimées pour les
valuations p-adiques des valeurs propres des opérateurs de Hecke, 2011; Z. Liu, Test Schwartz
functions at p for theta lifts of Hida families, arXiv 2510.21644, 2025.
-/

open _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.Submodule _root_.Real

namespace New.GaugeLe

/-! ## Gauge bounds under sums, scalars and larger exponents -/

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {d : Gf E n}

/-- Gauge bounds can be weakened. If the `p`-adic gauge of every value `φ g` of a form, taken at
`g * d` for a fixed adelic point `d` (`New.GaugeLe`), is at most `p ^ r`, then it is at most
`p ^ r'` for every `r' ≥ r`. -/
lemma rpow_mono {r r' : ℝ} {φ : AlgForm (E := E) n κ e} (hφ : GaugeLe d (p ^ r) φ) (hr : r ≤ r') :
    GaugeLe d (p ^ r') φ :=
  fun g ↦ (hφ g).trans (rpow_le_rpow_of_exponent_le (mod_cast hp.1.pos) hr)

/-- Let `c` bound, for a fixed adelic point `d` and every `g`, the `p`-adic gauge of the value `φ g`
at `g * d` (`New.GaugeLe`). Then the values of `a • φ` are bounded in the same sense by `c` times
the `p`-adic absolute value of the complex number `a`. -/
lemma smul {c : ℝ} {φ : AlgForm (E := E) n κ e} (hφ : GaugeLe d c φ) (a : ℂ) :
    GaugeLe d (‖ιₚ a‖ * c) (a • φ) := fun g ↦ by
  rw [Submodule.coe_smul, Pi.smul_apply, weylGauge_smul]
  exact mul_le_mul_of_nonneg_left (hφ g) (norm_nonneg _)

end New.GaugeLe
end GRHReadable
end


