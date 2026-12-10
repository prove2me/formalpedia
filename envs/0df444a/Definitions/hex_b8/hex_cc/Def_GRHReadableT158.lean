-- Prove2me | Definitions.hex_b8.hex_cc.Def_GRHReadableT158
-- name    : GRHReadableT158
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:46:44.041533+00:00
-- url     : https://prove2.me/theorems/b8cc3062-660f-5bcf-84ed-612ee4d6786b
-- title:
--   Definitions bundle GRHReadableT158 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 174 declarations of that development: 100 definitions, 6 inductive types or structures, 12 instances and 56 theorems. The definitions and types are `GRHReadable.New.Data.ClearsProjection`, `GRHReadable.New.Data.ConjFormY`, `GRHReadable.New.Data.Corner`, `GRHReadable.New.Data.Corner.IsTurn`, `GRHReadable.New.Data.Corner.char`, `GRHReadable.New.Data.Corner.columnFourier`, `GRHReadable.New.Data.Corner.newEdges`, `GRHReadable.New.Data.Corner.newMatrix`, `GRHReadable.New.Data.Corner.newRow`, `GRHReadable.New.Data.Corner.newTuple`, `GRHReadable.New.Data.Corner.oldColumn`, `GRHReadable.New.Data.Corner.oldEdges`, `GRHReadable.New.Data.Corner.oldMatrix`, `GRHReadable.New.Data.Corner.oldTuple`, `GRHReadable.New.Data.Corner.sndGL`, `GRHReadable.New.Data.Corner.sumGL`, `GRHReadable.New.Data.Corner.turned`, `GRHReadable.New.Data.CriticalPair.HasEmptyRow`, `GRHReadable.New.Data.CriticalPair.IsMainPair`, `GRHReadable.New.Data.CriticalPair.IsRamified`, `GRHReadable.New.Data.CriticalPair.IsTwistMeasure`, `GRHReadable.New.Data.CriticalPair.TrivialLiftIndex`, `GRHReadable.New.Data.CriticalPair.denomBound`, `GRHReadable.New.Data.CriticalPair.integralAlgebraicPart`, `GRHReadable.New.Data.CriticalPair.kernelPairing`, `GRHReadable.New.Data.CriticalPair.liftPoint`, `GRHReadable.New.Data.CriticalPair.lowerPoint`, `GRHReadable.New.Data.CriticalPair.pointDatum`, `GRHReadable.New.Data.CriticalPair.pointKernel`, `GRHReadable.New.Data.CriticalPair.ratio`, `GRHReadable.New.Data.CriticalPair.stickelbergerChar`, `GRHReadable.New.Data.CriticalPair.trivialLiftClassSum`, `GRHReadable.New.Data.DetIndex`, `GRHReadable.New.Data.DualVector`, `GRHReadable.New.Data.EdgeDatum`, `GRHReadable.New.Data.EdgePoly`, `GRHReadable.New.Data.EdgeTuple`, `GRHReadable.New.Data.FixedByOuterLevels`, `GRHReadable.New.Data.FormY`, `GRHReadable.New.Data.GridForm` and 66 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `New.Congruences.GaloisRepresentations.SelmerHypotheses`, `New.Congruences.Selmer.ClassSums`, `New.Congruences.Selmer.LValueSystems`, `New.Determinant.AuxiliaryForms.LastPath`, `New.Determinant.AuxiliaryForms.PathData`, `New.Determinant.AuxiliaryForms.SpanningForms`, `New.Determinant.AuxiliaryForms.Turns`, `New.Determinant.Chain.TriangleLifts`, `New.Determinant.Exchange.ExplicitMatching`, `New.Determinant.Norms.AdjointThetaLift`, `New.Determinant.Twist.FitTwists`, `New.OneLift.ComparisonOperator.ExchangeData`, `New.OneLift.ComparisonOperator.GluingMaps`, `New.OneLift.ComparisonOperator.ThetaKernelEstimates`, `New.OneLift.HeckeValues.AlgebraicPartIntegrality`, `New.OneLift.HeckeValues.AlgebraicPartSize`, `New.OneLift.HeckeValues.CharacterLiftNorm`, `New.OneLift.HeckeValues.TwistedRatio`, `New.OneLift.HeckeValues.TwistedValueHeights`, `New.Reduction.Data.LevelAndTwists`, `New.Reduction.Data.Magnitudes`, `New.Spanning.Unfolding.PoincareSeries`, `New.Spanning.Unfolding.SeriesPeriod`, `New.UpperBound.Objects.LiftChains`, `New.UpperBound.Objects.Parameters`, `New.UpperBound.Objects.RowChain`, `New.UpperBound.Objects.Rows`, `New.UpperBound.Objects.Weights`, `New.UpperBound.Seesaw.EdgePairEvaluation`, `New.UpperBound.Seesaw.SeesawIdentity`.
--
--   **Imports.** It imports the bundles `GRHReadableT144` and `GRHReadableT145` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT168`, `GRHReadableT169`, `GRHReadableT170`, `GRHReadableT171`, `GRHReadableT172`, `GRHReadableT173`, `GRHReadableT174`, `GRHReadableT175`, `GRHReadableT176` and `GRHReadableT197`; the statements `GRHReadable.New.Data.CriticalPair.integralAlgebraicPart_insert`, `GRHReadable.New.Data.CriticalPair.integralAlgebraicPart_ne_zero`, `GRHReadable.New.Data.CriticalPair.ratio_eq_algPart_div`, `GRHReadable.New.Data.CriticalPair.ratio_eq_integralAlgebraicPart_div`, `GRHReadable.New.Data.exists_isTestForm_inner_kernelForm_eq`, `GRHReadable.New.Data.exists_isTestForm_le_norm_inner_trivialLift`, `GRHReadable.New.Data.range_goodLift_le_range_inf_ker` and `GRHReadable.New.Selmer.hasTriangleCost_of_isCharacterCocycle`; the proofs of `GRHReadable.New.Data.CriticalPair.integralAlgebraicPart_ne_zero`, `GRHReadable.New.Data.CriticalPair.ratio_eq_integralAlgebraicPart_div`, `GRHReadable.New.Data.exists_datum_norm_modKernel_sub_polyMatrixCoeff_le`, `GRHReadable.New.Data.norm_apply_one_le_of_forall_isPeak`, `GRHReadable.New.Data.range_tupleIdem_le`, `GRHReadable.New.Selmer.hasTriangleCost_of_isCharacterCocycle`, `GRHReadable.New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType` and `GRHReadable.New.Selmer.summand_defect_le_at_place`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_5c.hex_e6.Def_GRHReadableT144
import Definitions.hex_1e.hex_3b.Def_GRHReadableT145

section
-- module Solutions.GRHReadable.New.Reduction.Data.Magnitudes
attribute [-instance] _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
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

/-- The weight `D.natB` at the `b`-places, which is the scale `b`, has the exponent `log b`. -/
instance instHasLogBoundCastRealNatBLogB : HasLogBound D u D.natB D.logB := by
  rw [cast_natB]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

/-! ### Inequalities and parities of the ranks -/

attribute [grind] t gap

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.LevelAndTwists
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions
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

namespace New.Data

/-!
## The row parameter, the level N, twists and the characters of the lifts

`New.Data.le_of_hasLogBound` proves an inequality by comparing bounds `New.Data.HasLogBound`, so
sizes are recorded here as instances.
-/

/-! ## Powers of tame characters and m-fold twists -/

section MFoldTwists

variable {P : Parameters} (D : Data P)

/-- An m-fold twist: a twist ϑ whose tame part has `tamePart w ^ n ≠ 1` for all w in Q and
1 ≤ n ≤ m. -/
structure MFoldTwist extends D.Twist where
  /-- For `1 ≤ n ≤ m` the `n`-th power of the tame part is non-trivial at every place of `Q`. -/
  pow_ne_one : ∀ n ∈ D.LiftIndex, ∀ w ∈ Q, tamePart w ^ n ≠ 1

/-- The trivial twist is an m-fold twist, since its set Q is empty. -/
instance instOneMFoldTwist : One D.MFoldTwist := ⟨⟨1, fun _ _ w hw ↦ absurd hw (Finset.notMem_empty w)⟩⟩

/-- An m-fold twist is read as its underlying twist. -/
instance instCoeMFoldTwistTwist : Coe D.MFoldTwist D.Twist := ⟨MFoldTwist.toTwist⟩

end MFoldTwists

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.LiftChains
attribute [-instance] _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Chains of theta lifts, jointly invariant combinations, and free levels

This file treats chains of theta lifts and their jointly invariant combinations for a general
tower of finite adelic unitary groups joined by theta kernels. It shows that, in bounded rank, the
levels that reduce to `1` at the chosen places are free, that is, that they have trivial
stabilisers `New.classAut`. The chosen places of `E = D.E` are the prime divisors of
`New.Data.piM`; `D.f` is the number of infinite places of `E`. For every integral level in bounded
rank, the orders of the stabilisers divide `New.Data.chosenGroupOrder`.

## Main definitions and results

* `New.chain`: the composite of the first `j` lifts. It is equivariant (`New.chain_equivariant`),
  and its values are linear in the pure tensor of the data
  (`New.exists_linearMap_chain_eq_apply_pure`).
* `New.IsJointlyInvariant.sum_chain_mem_nsmul`: at free levels, a jointly invariant combination of
  chains is a sum with one term for each tuple of double cosets, with no denominators.
* `New.Data.principalLevel_le_chosenLevel`, `New.Data.classAut_eq_bot_of_le_chosenLevel`: in bounded
  rank, levels that reduce to `1` at the chosen places are free.
* `New.Data.card_classAut_dvd_chosenGroupOrder`: in rank at most `2 * D.n D.m` and for every
  integral level the stabilisers have order dividing `chosenGroupOrder`.

Notions from other files:
* `New.TensorChain`: The complex tensor product S_{j−1} ⊗ ⋯ ⊗ S_0, equal to ℂ for j = 0.
* `New.classAut`: `classAut Γ K g` is Γ ∩ gKg⁻¹, the stabiliser in Γ of the coset gK; here
  Γ = `stdRatPoints` is the rational unitary group of the standard definite space `New.stdSpace`,
  inside the finite adelic group.
* `New.Data.n`: The rank 𝗇_j = k + j(t + 1) of X_j.
-/

noncomputable section

/-!
## Chains of theta lifts and jointly invariant combinations

A tower of finite adelic unitary groups `Gf E (n j)` is joined by theta kernels `k j`
(`New.Kernel`). Each kernel lifts forms on `Gf E (n j)` to forms on `Gf E (n (j + 1))`
(`New.Kernel.lift`). The forms of stage `j` take values in the Weyl module
`WeylIndex (n j) κ → ℂ` of weight `(κ, e j)`. The kernel `k j` has a space of data `S j`, an action
`ω` of the pair of groups on `S j`, and a map `jetMap` that sends a datum to a linear map from the
Weyl module of stage `j` to that of stage `j + 1`.

For a set `A`, `n • A` is the set of sums of `n` elements of `A`.
-/

/-!
## Chosen places, the chosen group order and free levels

These are facts on the places of `E` that the data single out: the places above the level prime
`D.N`, and the chosen places, with `D.ChosenPlace i` the chosen places above the prime
p_i = `D.levelPrime i`. The map `D.chosenPlace` sends a pair `(i, w)` to the place `w`.

* `New.Data.chosenGroupOrder`: the order of the product of the groups `GL (r t)` over the residue
  fields at the chosen places.
* `New.Data.card_pi_GL_chosenPlace`, `New.Data.log_chosenGroupOrder_le`: the order of such a product
  in terms of the primes p_i, and the bound `log chosenGroupOrder ≤ D.x ^ 32`.
-/

namespace New.Data

open _root_.GRHReadable.New.Parameters _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.Embedding _root_.Function.Embedding

variable {P : Parameters} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n]
  [DecidableEq n]

/-! ### Places above the level and chosen places -/

/-- The product, over the chosen places above `D.levelPrime 0` and `D.levelPrime 1`, of the orders
of the groups `GL (r t)` over the residue fields, for the rank r = `D.r` and t = `D.t` = 5 r. It is
a common multiple of the orders of the stabilisers in
`New.Data.card_classAut_dvd_chosenGroupOrder`. -/
def chosenGroupOrder : ℕ :=
  Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i, GL (Fin (D.r * D.t)) (ResField (D.chosenPlace x)))
  deriving NeZero

/-! ### The principal level and the orders of stabilisers -/

variable {K : Subgroup (Gf D.E n)}

/-! ### The residue characters, and size bounds -/

lemma IsChosen.not_star (hw : D.IsChosen w) : ¬D.IsChosen (star w) := by
  obtain ⟨i, -, hw_mem⟩ := D.isChosen_iff.1 hw
  exact fun hw_star ↦ (isChosen_star_iff hw_mem).1 hw_star hw

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Weights
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Harish-Chandra parameters, weights and lift diagrams of the definite spaces

A weight is given by its last entry and by the number of columns of each height of its Young diagram
at each infinite place of `E`. This file fixes the weights on the spaces `X_j` and `Y_m`. It defines
the Harish-Chandra parameters of the `X_j` and of `Y_m` in decreasing order, the highest weights
`μ(X_j)` and `μ(Y_m)`, and the diagrams of the lifts between the `X_j`. It computes the columns and
bounds the rows of these diagrams, and it shows that `μ(X_m)` and `μ(Y_m)` interlace. It also
computes `n_τ = |μ(X_m)_τ| - |μ(Y_m)_τ|`, where `|·|` is the sum of the entries.

## Main definitions and results

* `New.Data.columnCount`, `New.Data.lastEntry`: the columns and the last entry of the weight on
  `X_j`.
* `New.Data.keptColumns`, `New.Data.columnsY`: the columns of the weight on `Y_m`, obtained by
  branching.
* `New.Data.paramX`, `New.Data.weightX`, `New.Data.liftDiagram`: the doubled parameters and the
  weights of the `X_j`, and the diagrams of the lifts.
* `New.Data.weightX_eq`, `New.Data.weightY_eq`: the weights in terms of their columns.
* `New.Data.branchExponent_eq`: the formula for `n_τ`.

Notions from other files:
* `New.Data`: data `D` for parameters `P : New.Parameters`. They give a CM field `E`, the number
  `m = D.m` of lifts and a rank `r = D.r`. From these come `k = D.k = r + 1 - m`, `t = D.t = 5 r`,
  the ranks `n_j = D.n j = k + j (t + 1)` and the gap `Δ = D.gap = 2 * D.halfGap = 2 r ^ 8`.
* `X_j`, `Y_m`: the standard definite hermitian spaces over `E` of ranks `n_j` and `n_m - 1`. Lift
  `j + 1` is the theta lift from forms on `U(X_j)` to forms on `U(X_{j+1})`. Branching is the
  restriction of representations from `U(X_m)` to `U(Y_m)`. This file has only their weights.
* `New.Data.Φ`: the set of infinite places of `E`.
* `New.Data.a`, `New.Data.aPlaces`: the integer `a = x b`, for the scales `x` and `b` of the data,
  and the set of `a`-places, the places `≡ 1` modulo `P.q₀`.
* `New.Data.liftWeight`: the weight `κ_j(σ) = κ(σ) + (j + 1/2) Δ` at `σ`, with `κ = D.weight`. It is
  not to be confused with the column count `New.Data.columnCount`.
* `New.Data.targetParameter`: the sequence `λ^Y = (k/2 - 1, …, 1 - k/2; -κ_{1/2}, -κ_{3/2}, …)` at a
  place, where `κ_{i - 1/2} = κ_i - Δ / 2`.
-/

noncomputable section

/-! ## The column diagrams of the weights -/

/-!
## Parameters, weights and lift diagrams of the definite spaces

Parameters are doubled, so that they are integers; weights are not doubled. Entries and rows are
numbered from `0`.
-/

section Diagrams

open _root_.GRHReadable.Finset _root_.Finset

namespace New

namespace Data

variable {P : Parameters} (D : Data P)

/-! ### The parameters and weights of the spaces `X_j` -/

/-! ### The columns and rows of the diagrams -/

/-! ### The parameter and the weight of `Y_m` -/

/-- Twice the Harish-Chandra parameter of `Y_m` at the place `τ`, in decreasing order: first
`[k - 1]`, then for `i = 1, 2, …` the entry `-κ_{i - 1/2}` followed by the block `-κ_i + [t]`. Here
`[n] = ((n - 1) / 2, …, (1 - n) / 2)` is the block of `twiceBlockEntry`, `κ_i = D.liftWeight i τ`
and `κ_{i - 1/2} = κ_i - D.halfGap`. The block `[k - 1]` and the `-κ_{i - 1/2}` are the entries of
`D.targetParameter τ`. The parameter consists of the first `n_m - 1` entries. -/
def sortedParamY (τ : D.Φ) (p : ℕ) : ℤ :=
  if p + 1 < D.k then
    2 * D.targetParameter τ p
  else if D.t + 1 ∣ p + 1 - D.k then
    2 * D.targetParameter τ (D.k - 1 + (p + 1 - D.k) / (D.t + 1))
  else
    twiceBlockEntry D.t ((p + 1 - D.k) % (D.t + 1) - 1) -
      2 * D.liftWeight ((p + 1 - D.k) / (D.t + 1) + 1) τ

/-- Entry `p` of the highest weight `μ(Y_m)` at the place `τ`: the decreasing parameter less the
block `[n] = ((n - 1) / 2, …, (1 - n) / 2)` for the rank `n = n_m - 1` of `Y_m`. Both
`D.sortedParamY τ` and `twiceBlockEntry` are doubled, and the division by `2` is exact
(`two_mul_weightY`). -/
def weightY (τ : D.Φ) (p : ℕ) : ℤ := (D.sortedParamY τ p - twiceBlockEntry (D.n D.m - 1) p) / 2

/-! ### The exponent of the branching map -/

end Data

end New

end Diagrams

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Parameters
attribute [-instance] _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.BlockIndex end GRHReadable.New.BlockIndex
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Index sets, signs and parameters of the grids; the parameters of every step correspond

Two grids of unitary groups, `Y` and `Ỹ`, with nodes `(i, j)`, are treated together by a flag `z`
(`false` for `Y`, `true` for `Ỹ`). A node has a base block of `r` (in `Ỹ`, `r + 1`) indices, `i`
added blocks of one kind and `j` of another (`New.BlockIndex`). For `z = false` the node `(i, j)` is
`Y^i_j` with its parameter. For `z = true` it is `Ỹ^j_i` with the negative of its parameter, so that
one formula serves both grids. An offset `o` shifts the second kind of block; the grids have
`o = 0`, and the nodes with `i = 0` are the intervals `[o + 1, o + j]` of the triangles.

* `New.Data.GridIndex`, `New.Data.gridSigns`, `New.Data.gridParam`: index set, signs and doubled
  parameter of a node.
* `New.Data.gridDiagEquiv`: at `(j, j)`, `j ≤ m`, `Ỹ` is `Y` plus one vector of sign `(-1)^j`.
* `New.Data.gridParam_interlace`: at the node `(m, m)` the parameter of `Y` and that of `Ỹ`
  (`-gridParam true`) interlace.
* `New.Data.gridCentres`, `New.Data.isParam_gridParam`: the parameter of a node consists of a stem
  and the blocks of a set of centres (`New.CentreSystem`).
* `New.Data.paramsCorrespond_grid_succ_left`, `New.Data.paramsCorrespond_grid_succ_right`,
  `New.Data.paramsCorrespond_leftPair`: each step inserts a block, so the parameters correspond
  (`New.ParamsCorrespond`).

Notions from other files:
* `New.Data`: the admissible data `D`, with `m` (even) lifts, the rank `r` (odd), `k = r + 1 - m`,
  `t = 5 r`, the gap `Δ = D.gap = 2 halfGap` and the set `D.Φ` of infinite places.
* `New.Data.RowIndex`: an index set with `r` elements, numbered by `New.Data.basisNumber`.
* `New.Data.liftWeight`: the centre `w_j = κ_j = κ + (j + 1/2) Δ` at an infinite place, with
  `κ = D.weight`, the gap `Δ = D.gap` and `Δ / 2 = D.halfGap`.
* `New.Data.targetParameter`: the target parameter, the vector
  `λ^Y = ([k - 1]; -κ_{1/2}, -κ_{3/2}, …)`, with entries numbered from `0`; the entry `r` is
  `-κ_{m+1/2}`.
* `New.ParamsCorrespond γ γ' l l' s s'`: at each infinite place, the doubled parameters `l` (signs
  `s`) and `l'` (signs `s'`) satisfy the block rule (`New.IsBlockRule`) for the weights `γ`, `γ'`.
-/

noncomputable section

namespace New.Data

open _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.BlockIndex _root_.GRHReadable.New.Exchange

section Nodes

variable {j : ℕ} {P : Parameters} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)

/-- The numbering of the base index set: `D.basisNumber` on `D.RowIndex`, and `r` for the extra
point of grid `Ỹ`. -/
def gridNumber : ∀ z : Bool, BlockIndex D.RowIndex Unit z.toNat ≃ Fin (D.r + z.toNat)
  | false => D.basisNumber
  | true => (D.basisNumber.sumCongr finOneEquiv.symm).trans finSumFinEquiv

/-- A chosen splitting of the index set of the node `(i, j)` into blocks. An index becomes either a
base number or a pair `(l, b)` of a block of the first or second kind and a position in that block.
At the node `(0, 0)` the base number is the one under `D.gridNumber z`; otherwise the bijection is
arbitrary (`New.BlockIndex.equivSum`). -/
def gridBlockEquiv {z : Bool} {i : ℕ} : D.GridIndex z i j ≃
    (Fin (D.r + z.toNat) ⊕ Fin i × Fin (D.t + z.toNat)) ⊕ Fin j × Fin (D.t - z.toNat) :=
  equivSum (equivSum (D.gridNumber z) i) j

/-- The sign `entrySign o j a` is `-1` if `o + a + min (a - o) j` is odd and `1` otherwise, the
subtraction being truncated at `0`. -/
lemma entrySign_eq_ite (j a : ℕ) :
    entrySign o j a = (if (o + a + min (a - o) j) % 2 = 1 then -1 else 1) := by
  grind [entrySign_eq_neg_one_pow, neg_one_pow_eq_ite]

/-- The signs at the node `(i, j)` with offset `o`; the grids are the case `o = 0`, the triangles
the case `i = 0`. The base index with number `n` has the sign `entrySign o j (n + 1 - k)`, and the
added blocks have the sign `+1`. -/
def gridSigns (j : ℕ) (x : D.GridIndex z i j) : ℤˣ :=
  (D.gridBlockEquiv x).elim
    (Sum.elim (fun n : Fin (D.r + z.toNat) ↦ entrySign o j (n.val + 1 - D.k)) 1) 1

/-- The doubled parameter at the node `(i, j)` with offset `o` and the infinite place `τ`: an
integer vector on the index set (`HCParam`). For `o = 0` it is twice the
parameter of `Y^i_j` if `z = false`, and minus twice the parameter of `Ỹ^j_i` if `z = true`; see
`gridParam_false` and `neg_gridParam_true`. A block of length `s` centred at `c` has the doubled
entries `2c + s - 1, 2c + s - 3, …, 2c - s + 1`. -/
def gridParam (j : ℕ) (τ : D.Φ) : HCParam (D.gridSigns z o i j) := fun x : D.GridIndex z i j ↦
  let y : ℤ := (D.gridBlockEquiv x).elim
    (Sum.elim (fun n : Fin (D.r + z.toNat) ↦ 2 * D.targetParameter τ n.val)
      fun (l, b) ↦ 2 * D.liftWeight (l + 1) τ + D.t - 1 - 2 * b)
    fun (l, b) ↦ D.t - 1 - 2 * (D.liftWeight (l + 1 + o) τ + z.toNat) - 2 * b
  bif z then y + 1 else if (j + i) % 2 = 1 then y - 1 else y

/-- The signs of the space `Y_j` on its index type `D.Y j` (`D.RowIndex` and `j` blocks of length
`t`), which is the node `(0, j)` of grid `Y` with offset `0`. -/
def signsY (j : ℕ) : D.Y j → ℤˣ := D.gridSigns false 0 0 j

/-- Twice the parameter of the space `Y_j` at each infinite place, on the index type `D.Y j`
(`D.RowIndex` and `j` blocks of length `t`): the node `(0, j)` of grid `Y` with offset `0`. -/
def paramY (j : ℕ) : D.Φ → D.Y j → ℤ := D.gridParam false 0 0 j

variable {z o i}

/-- A step between two nodes inserts the block of a centre `±w_{l+1}`, and each of the two nodes has
a weight: if its index type `n` has cardinality `N`, the weight at `τ` is `⌊N/2⌋ - w_{l+1}(τ)` for
`c = true` and `⌈N/2⌉ - w_{l+1}(τ)` for `c = false`. The ceiling is written `(N + 1) / 2`. -/
def gridWeight (c : Bool) (l : ℕ) (n : Type) [Fintype n] (τ : D.Φ) : ℤ :=
  (((Fintype.card n + (!c).toNat) / 2 : ℕ) - D.liftWeight (l + 1) τ : ℤ)

/-! ### Ranks and numbers of negative signs -/

/-- The node `(i, j)` has rank `r + i t + j t` in grid `Y`, and `r + 1 + i (t + 1) + j (t - 1)` in
grid `Ỹ`, where it is the space `Ỹ^j_i`. -/
lemma card_gridIndex : Fintype.card (D.GridIndex z i j) =
    D.r + z.toNat + i * (D.t + z.toNat) + j * (D.t - z.toNat) := by
  simp [card_congr D.gridBlockEquiv]

/-- The negative signs of the node `(i, j)` with offset `o` all lie on the base, so their number
is that of the `n < r + z` with `entrySign o j (n + 1 - k) = -1`. -/
lemma negCount_gridSigns_eq_sum : negCount (D.gridSigns z o i j) =
    ∑ n ∈ range (D.r + z.toNat), (if (entrySign o j (n + 1 - D.k) = -1) then 1 else 0) := by
  rw [negCount, Fintype.card_subtype, card_filter, ← D.gridBlockEquiv.symm.sum_comp, sum_range]
  -- the added blocks have the sign `+1` and contribute nothing
  simp [gridSigns, -sum_boole]
  rfl

/-- With offset `0`, the node `(i, j)` has `⌊(m - j)/2⌋` negative signs in grid `Y` and
`⌊(m - j + 1)/2⌋` in grid `Ỹ` (the space `Ỹ^j_i`), where `m - j` is truncated at `0`. -/
lemma negCount_gridSigns (z : Bool) (i j : ℕ) :
    negCount (D.gridSigns z 0 i j) = (D.m - j + z.toNat) / 2 := by
  -- `entrySign 0 j a = -1` exactly for `a = j + 1, j + 3, …`
  have h_count (N : ℕ) : ∑ n ∈ range N, (if entrySign 0 j (n + 1 - D.k) = -1 then 1 else 0) =
      (N + 1 - D.k - j) / 2 := by
    induction N with
    | zero => grind [sum_range_zero]
    | succ N ih => grind [entrySign_eq_ite, units_ne_neg_self, sum_range_succ]
  rw [negCount_gridSigns_eq_sum, h_count]
  grind [Bool, D.r_add_one]

/-- With offset `0`, the signs of grid `Ỹ` at the node `(0, 0)` are those of `D.Y 0` (`D.signsY 0`),
with the sign `+1` at the extra point. -/
lemma gridSigns_true_zero : D.gridSigns true 0 0 0 = Sum.elim (D.signsY 0) 1 := by
  ext1 (x | x)
  · rfl
  · -- the extra point has the number `r`, and `r + 1 - k = m` is even
    change entrySign 0 0 (D.r + (finOneEquiv.symm x : ℕ) + 1 - D.k) = 1
    simp [entrySign_eq_ite, show (D.r + 1 - D.k) % 2 = 0 by grind]

/-- On the diagonal, with offset `0`, the signs of `Ỹ` are, up to a bijection of the index types,
the signs of `Y` together with one more sign `(-1) ^ min j m`. -/
lemma exists_equiv_diagonal_signs (j : ℕ) :
    ∃ e : D.GridIndex true j j ≃ D.GridIndex false j j ⊕ Unit,
      Sum.elim (D.gridSigns false 0 j j) (fun _ : Unit ↦ (-1) ^ min j D.m) ∘ e =
        D.gridSigns true 0 j j := by
  -- It suffices to compare the cardinalities and the numbers of negative signs.
  have h_card :
      Fintype.card (D.GridIndex true j j) = Fintype.card (D.GridIndex false j j ⊕ Unit) := by
    have h_blocks : j * (D.t + 1) + j * (D.t - 1) = j * D.t + j * D.t := by
      zify [D.t_odd.pos]
      ring
    simp only [card_sum, card_unit, card_gridIndex, Bool.toNat_true, Bool.toNat_false, add_zero,
      tsub_zero]
    omega
  -- the extra point counts as negative exactly when `min j m` is odd
  have h_extra : negCount (fun _ : Unit ↦ (-1) ^ min j D.m) = min j D.m % 2 := by
    rcases Nat.even_or_odd (min j D.m) with h_even | h_odd
    · simp [negCount, h_even.neg_one_pow, Nat.even_iff.1 h_even]
    · simp [negCount, h_odd.neg_one_pow, Nat.odd_iff.1 h_odd]
  have h_neg : negCount (D.gridSigns true 0 j j) =
      negCount (Sum.elim (D.gridSigns false 0 j j) fun _ : Unit ↦ (-1) ^ min j D.m) := by
    rw [negCount_sumElim, negCount_gridSigns, negCount_gridSigns, h_extra]
    grind
  exact exists_equiv_comp_eq_of_negCount_eq h_card h_neg

/-- A bijection from the index set of `Y` at `(j, j)` plus one point to that of `Ỹ`. It is the
identity for `j = 0`. Otherwise it is chosen to match the signs (`exists_equiv_diagonal_signs`). -/
def gridDiagEquiv : ∀ j : ℕ, D.GridIndex false j j ⊕ Unit ≃ D.GridIndex true j j
  | 0 => Equiv.refl (D.GridIndex false 0 0 ⊕ Unit)
  | j + 1 => (D.exists_equiv_diagonal_signs (j + 1)).choose.symm

/-- For `j ≤ m` and offset `0`, the signs of `Ỹ` at `(j, j)` are, through `D.gridDiagEquiv j`,
those of `Y` together with the sign `(-1)^j` at the extra point. -/
lemma sumElim_gridSigns_comp_gridDiagEquiv_symm (hj : j ≤ D.m) :
    Sum.elim (D.gridSigns false 0 j j) (fun _ : Unit ↦ (-1) ^ j) ∘ (D.gridDiagEquiv j).symm =
      D.gridSigns true 0 j j := by
  cases j with
  | zero => exact D.gridSigns_true_zero.symm
  | succ j =>
    rw [gridDiagEquiv, Equiv.symm_symm]
    simpa only [min_eq_left hj] using (D.exists_equiv_diagonal_signs (j + 1)).choose_spec

/-! ### Gaps, interlacing and sizes of the parameters -/

/-- The parity of the size of the index set `D.GridIndex z i j` of the node `(i, j)`: it is even in
grid `Ỹ` (`z = true`), and in grid `Y` (`z = false`) it is odd iff `i + j` is even. -/
lemma card_gridIndex_mod_two (z : Bool) (i j : ℕ) :
    Fintype.card (D.GridIndex z i j) % 2 = (if z then 0 else (i + j + 1) % 2) := by
  -- each added block has odd length in grid `Y` and even length in grid `Ỹ`
  rw [card_gridIndex]
  induction i with
  | zero => induction j <;> grind [D.r_odd, D.t_odd]
  | succ i ih => grind [D.t_odd]

local grind_pattern liftWeight_add_gap_le => D.liftWeight a τ, D.liftWeight b τ

/-- For `m ≤ j` and offset `0`, all signs at the node `(i, j)` are `+1`. -/
lemma gridSigns_eq_one (hj : D.m ≤ j) : D.gridSigns z 0 i j = 1 := by
  funext x
  rw [gridSigns]
  rcases D.gridBlockEquiv x with (⟨n, hn⟩ | y) | y
  · -- here `n + 1 - k ≤ m ≤ j`, so the exponent of `-1` is `2 (n + 1 - k)`
    have h_le : n + 1 - D.k ≤ j := by grind [Bool]
    simp [entrySign_eq_neg_one_pow, h_le, ← two_mul]
  all_goals rfl

/-- For `i, j ≤ m`, the node `(i, j)` of either grid has rank at most `2 * D.n m`, where
`D.n m = k + m (t + 1)`. -/
lemma card_gridIndex_le (hi : i ≤ D.m) (hj : j ≤ D.m) :
    Fintype.card (D.GridIndex z i j) ≤ 2 * D.n D.m :=
  calc
    _ = D.r + z.toNat + i * (D.t + z.toNat) + j * (D.t - z.toNat) := D.card_gridIndex
    _ ≤ D.r + z.toNat + D.m * (D.t + z.toNat) + D.m * (D.t - z.toNat) := by gcongr
    _ ≤ 2 * (D.k + D.m * (D.t + 1)) := by grind [mul_tsub, Bool]

instance instNonemptyGridIndex : Nonempty (D.GridIndex z i j) := by
  rw [← card_pos_iff, D.card_gridIndex]
  grind

/-! ### The centres of a grid and the blocks of its nodes -/

/-- The entries of the target parameter are at most `k / 2`. -/
lemma two_mul_targetParameter_le (n : ℕ) : 2 * D.targetParameter τ n ≤ D.k := by
  grind [targetParameter_eq]

lemma gap_le_liftWeight_succ (l : ℕ) : D.gap ≤ D.liftWeight (l + 1) τ := D.nat_le_of_hasLogBound

/-- For `l < l'`, the weight `D.liftWeight (l' + 1) τ` exceeds `D.liftWeight (l + 1) τ` by at least
the gap `D.gap`. -/
lemma liftWeight_succ_add_gap_le {l l' : ℕ} (h_lt : l < l') :
    D.liftWeight (l + 1) τ + D.gap ≤ D.liftWeight (l' + 1) τ := by
  have h_mul : (l + 1 + 1) * D.gap ≤ (l' + 1) * D.gap := Nat.mul_le_mul_right D.gap (by omega)
  grind

/-- The centres whose blocks are present at the node `(i, j)` with offset `o`: the up centres
`l < i` and the down centres `o ≤ l < o + j`. -/
def gridBlocks (o i j : ℕ) : Finset (ℕ ⊕ ℕ) := (range i).disjSum (Ico o (o + j))

/-- The step from `(i, j)` to `(i + 1, j)` adds the up centre `i`. -/
lemma gridBlocks_succ_left (o i j : ℕ) :
    gridBlocks o (i + 1) j = insert (.inl i) (gridBlocks o i j) := by
  ext (l | l) <;> grind [gridBlocks, inl_mem_disjSum, inr_mem_disjSum]

/-- For `i ≤ D.m` and `o + j ≤ D.m`, the centres `gridBlocks o i j` of the node `(i, j)` with offset
`o` lie in the centres `(D.gridCentres τ z).centres` of the grid `z` at `τ`. -/
lemma gridBlocks_subset (z : Bool) (hi : i ≤ D.m) (hj : o + j ≤ D.m) :
    gridBlocks o i j ⊆ (D.gridCentres τ z).centres :=
  disjSum_mono (range_subset_range.2 hi) (by grind)

end Nodes

/-- At an infinite place `τ` of the field `D.E`, the centres `±w_(l+1)(τ)`, `l < m`, of the grid `z`
are separated by `Δ - t - 2`. The block lengths have the parity of the size of the stem, the
parameter on the base. For each centre `c`, the doubled entries of the stem and of the blocks of the
other centres are at distance at least `Δ - t - 2` plus the block length of `c` from `2c`. -/
lemma isSeparated_gridCentres {P : Parameters} (D : Data P) (τ : D.Φ) (z : Bool) :
    (D.gridCentres τ z).IsSeparated (D.gap - D.t - 2) := by
  have h_z : z.toNat ≤ 1 := z.toNat_le
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  refine ⟨?length_mod_two, ?odd_add_card, ?stem_far, ?block_far⟩
  case length_mod_two =>
    rw [card_stem_gridCentres]
    simp only [gridCentres]
    rintro (l | l) - <;> grind [D.t_odd, D.r_odd]
  case odd_add_card =>
    rw [card_stem_gridCentres, gridCentres]
    grind [D.r_odd]
  case stem_far =>
    rintro c - y hy
    obtain ⟨n, -, rfl⟩ := mem_image.1 hy
    rcases c with l | l
    · have h_stem : 2 * D.targetParameter τ n ≤ D.k := D.two_mul_targetParameter_le τ n
      have h_centre : D.gap ≤ D.liftWeight (l + 1) τ := D.gap_le_liftWeight_succ τ l
      simp only [gridCentres, Sum.elim_inl, le_abs]
      omega
    · have h_far : D.halfGap ≤ D.targetParameter τ n + D.liftWeight (l + 1) τ ∨
          D.targetParameter τ n + D.liftWeight (l + 1) τ ≤ -D.halfGap :=
        (lt_or_ge n (D.posRank (l + 1))).imp (D.halfGap_le_targetParameter_add_liftWeight τ)
          (D.targetParameter_add_liftWeight_le_neg_halfGap τ)
      simp only [gridCentres, Sum.elim_inr, le_abs]
      omega
  case block_far =>
    -- in all four cases the two centres are at least `D.gap` apart
    rintro (l | l) - (l' | l') - hne y hy
    all_goals
      obtain ⟨b, hb, rfl⟩ := mem_centredBlock.1 hy
      have h_centre : D.gap ≤ D.liftWeight (l + 1) τ := D.gap_le_liftWeight_succ τ l
      have h_centre' : D.gap ≤ D.liftWeight (l' + 1) τ := D.gap_le_liftWeight_succ τ l'
      have h_lt : l < l' → D.liftWeight (l + 1) τ + D.gap ≤ D.liftWeight (l' + 1) τ :=
        D.liftWeight_succ_add_gap_le τ
      have h_gt : l' < l → D.liftWeight (l' + 1) τ + D.gap ≤ D.liftWeight (l + 1) τ :=
        D.liftWeight_succ_add_gap_le τ
      simp only [gridCentres, Sum.elim_inl, Sum.elim_inr, le_abs, ne_eq, Sum.inl.injEq,
        Sum.inr.injEq] at hb hne ⊢
      omega

section Entries

variable {j : ℕ} {P : Parameters} (D : Data P) {z : Bool} {o i : ℕ} (τ : D.Φ)

/-- The sign `entrySign o j a` is `-1` if `o + a + min (a - o) j` is odd and `1` otherwise. Let
`a ≤ D.m`. Let `y` be a doubled entry with `y ≤ 2 * D.liftWeight (l + 1) τ` for all `l ≥ i`. For `l`
outside `[o, o + j)`, let `y < -2 * D.liftWeight (l + 1) τ` hold exactly if `l < a`. Then
`entrySign o j a` is `(-1) ^ o` times the sign of `y` in `D.gridCentres τ z`, the centres of grid
`z` at the place `τ` (`CentreSystem.sign`). -/
lemma entrySign_eq_mul_sign {a : ℕ} {y : ℤ} (ha : a ≤ D.m)
    (h_up : ∀ l : ℕ, i ≤ l → y ≤ 2 * D.liftWeight (l + 1) τ)
    (h_down : ∀ l : ℕ, l ∉ Ico o (o + j) → (y < 2 * -(D.liftWeight (l + 1) τ : ℤ) ↔ l < a)) :
    entrySign o j a = (-1) ^ o * (D.gridCentres τ z).sign (gridBlocks o i j) y := by
  have h_set : {c ∈ (D.gridCentres τ z).centres \ gridBlocks o i j |
      (D.gridCentres τ z).CountsFor c y} = (range a \ Ico o (o + j)).map .inr := by
    ext c
    rw [mem_filter, mem_sdiff]
    rcases c with l | l
    · simpa [gridCentres, gridBlocks, CentreSystem.CountsFor] using fun _ ↦ h_up l
    · suffices (l < D.m ∧ l ∉ Ico o (o + j)) ∧ y < 2 * -(D.liftWeight (l + 1) τ : ℤ) ↔
          l < a ∧ l ∉ Ico o (o + j) by
        simpa [gridCentres, gridBlocks, CentreSystem.CountsFor, -mem_Ico]
      grind
  have h_count : #(range a \ Ico o (o + j)) + min (a - o) j = a := by
    rw [card_sdiff, range_eq_Ico, Ico_inter_Ico, Nat.card_Ico, Nat.card_Ico]
    omega
  rw [CentreSystem.sign, h_set, card_map, entrySign_eq_neg_one_pow, ← pow_add]
  exact neg_one_pow_congr (by grind)

/-- The doubled entries at the node `(i, j)` of grid `z` with offset `o` and the infinite place `τ`,
after the lowering is undone; the lowering is `1` in grid `Y` for odd `i + j`, else `0`. Read `z` as
`0` or `1`, and put `λ_n = D.targetParameter τ n` and `w_a = D.liftWeight a τ`. The base entry with
number `n` is `2 λ_n + z`. The entry at the position `b` of the block `l` is
`2 w_(l+1) + (t + z) - 1 - 2 b` for a block of the first kind (`l < i`) and
`-2 w_(o+l+1) + (t - z) - 1 - 2 b` for a block of the second kind (`l < j`). -/
lemma gridParam_add_lowering (τ : D.Φ) (x : D.GridIndex z i j) :
    D.gridParam z o i j τ x + (D.gridCentres τ z).lowering (gridBlocks o i j) =
      (D.gridBlockEquiv x).elim
        (Sum.elim (fun n : Fin (D.r + z.toNat) ↦ 2 * D.targetParameter τ n.val + z.toNat)
          fun (l, b) ↦ (2 * D.liftWeight (l + 1) τ + (D.t + z.toNat : ℕ) - 1 - 2 * b : ℤ))
        fun (l, b) ↦ (2 * -D.liftWeight (o + l + 1) τ + (D.t - z.toNat : ℕ) - 1 - 2 * b : ℤ) := by
  have h_lowering : (D.gridCentres τ z).lowering (gridBlocks o i j) =
      if z = false ∧ (j + i) % 2 = 1 then 1 else 0 := by
    simp only [CentreSystem.lowering, card_stem_gridCentres, gridBlocks, card_disjSum, card_range,
      Nat.card_Ico]
    grind
  rw [h_lowering, gridParam]
  rcases D.gridBlockEquiv x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind

/-- Take two entries of the target parameter with numbers `n` and `n'`, where
`n + 1 - D.k ≠ n' + 1 - D.k` (truncated subtraction). They differ by at least the gap `D.gap`. -/
lemma gap_le_abs_targetParameter_sub {n n' : ℕ} (hne : n + 1 - D.k ≠ n' + 1 - D.k) :
    D.gap ≤ |D.targetParameter τ n - D.targetParameter τ n'| := by
  wlog h_lt : n + 1 - D.k < n' + 1 - D.k generalizing n n' with h_main
  · rw [abs_sub_comm]
    exact h_main hne.symm (by omega)
  -- The later entry is `halfGap - w_(a+1)` with `a = n' + 1 - k` positive.
  have h_step : D.liftWeight (n + 1 - D.k + 1) τ + D.gap ≤ D.liftWeight (n' + 1 - D.k + 1) τ :=
    D.liftWeight_succ_add_gap_le τ h_lt
  have h_centre : D.gap ≤ D.liftWeight (n + 1 - D.k + 1) τ :=
    D.gap_le_liftWeight_succ τ (n + 1 - D.k)
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  grind [targetParameter_eq]

/-- For `l < j`, if the base entry with number `n` at the node `(i, j)` with offset `o` has sign
`entrySign o j (n + 1 - D.k) ≠ 1`, then `D.targetParameter τ n` is at distance at least
`3 * D.halfGap` from the block centre `-D.liftWeight (o + l + 1) τ`. The reason is that the two
entries of the target parameter next to this centre have the sign `+1`. -/
lemma three_mul_halfGap_le_abs_targetParameter_add_liftWeight {n l : ℕ} (hl : l < j)
    (h_sign : entrySign o j (n + 1 - D.k) ≠ 1) :
    3 * D.halfGap ≤ |D.targetParameter τ n + D.liftWeight (o + l + 1) τ| := by
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  have h_ne : n + 1 - D.k ≠ o + l ∧ n + 1 - D.k ≠ o + l + 1 := by grind [entrySign_eq_ite]
  have h_above : n + 2 - D.k < o + l + 1 →
      D.liftWeight (n + 2 - D.k) τ + D.gap ≤ D.liftWeight (o + l + 1) τ := by
    intro h_lt
    have h_le := D.liftWeight_add_gap_le τ _ _ h_lt
    split_ifs at h_le <;> omega
  have h_below : o + l + 2 < n + 2 - D.k →
      D.liftWeight (o + l + 1) τ + 2 * D.gap ≤ D.liftWeight (n + 2 - D.k) τ := by
    intro h_lt
    have h_le := D.liftWeight_add_gap_le τ (o + l + 1) (n + 2 - D.k) (by omega)
    rwa [ite_eq_left h_lt] at h_le
  have h_far : 2 * D.gap ≤ D.liftWeight (o + l + 1) τ := D.nat_le_of_hasLogBound
  rw [targetParameter_eq, le_abs]
  split_ifs <;> omega

end Entries

/-- At an infinite place `τ` the doubled parameter of the node `(i, j)` of grid `z` with offset `o`
takes distinct values at distinct indices. -/
lemma gridParam_injective {j : ℕ} {P : Parameters} (D : Data P) {z : Bool} {o i : ℕ} (τ : D.Φ) :
    Injective (D.gridParam z o i j τ) := by
  intro x y hxy
  have h_eq : D.gridParam z o i j τ x + (D.gridCentres τ z).lowering (gridBlocks o i j) =
      D.gridParam z o i j τ y + (D.gridCentres τ z).lowering (gridBlocks o i j) := by rw [hxy]
  rw [gridParam_add_lowering, gridParam_add_lowering] at h_eq
  -- The base entries are distinct. The blocks are short against the distance of their centres
  -- from each other and from the base entries.
  have h_z : z.toNat ≤ 1 := z.toNat_le
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  have h_base (n n' : ℕ) (h_row : D.targetParameter τ n = D.targetParameter τ n') : n = n' :=
    (D.targetParameter_strictAnti τ).injective h_row
  have h_stem (n : ℕ) : 2 * D.targetParameter τ n ≤ D.k := D.two_mul_targetParameter_le τ n
  have h_centre (l : ℕ) : D.gap ≤ D.liftWeight (l + 1) τ := D.gap_le_liftWeight_succ τ l
  have h_apart (l l' : ℕ) (h_near : |(D.liftWeight (l + 1) τ - D.liftWeight (l' + 1) τ : ℤ)| <
    D.gap) : l = l' := by
    have h_lt : l < l' → D.liftWeight (l + 1) τ + D.gap ≤ D.liftWeight (l' + 1) τ :=
      D.liftWeight_succ_add_gap_le τ
    have h_gt : l' < l → D.liftWeight (l' + 1) τ + D.gap ≤ D.liftWeight (l + 1) τ :=
      D.liftWeight_succ_add_gap_le τ
    rw [abs_lt] at h_near
    omega
  have h_far (n l : ℕ) :
      D.halfGap ≤ D.targetParameter τ n + D.liftWeight l τ ∨ D.targetParameter τ n + D.liftWeight l
        τ ≤
        -D.halfGap :=
    (lt_or_ge n (D.posRank l)).imp (D.halfGap_le_targetParameter_add_liftWeight τ)
      (D.targetParameter_add_liftWeight_le_neg_halfGap τ)
  refine D.gridBlockEquiv.injective ?_
  revert h_eq
  -- Each index lies in the base, in an up block or in a down block.
  rcases D.gridBlockEquiv x with (⟨n, hn⟩ | ⟨⟨l, hl⟩, b, hb⟩) | ⟨⟨l, hl⟩, b, hb⟩ <;>
    rcases D.gridBlockEquiv y with (⟨n', hn'⟩ | ⟨⟨l', hl'⟩, b', hb'⟩) | ⟨⟨l', hl'⟩, b', hb'⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Fin.mk.injEq, reduceCtorEq]
  · grind only [h_base n n']
  · grind only [h_stem n, h_centre l']
  · grind only [h_far n (o + l' + 1)]
  · grind only [h_stem n', h_centre l]
  · grind [h_apart l l']
  · grind only [h_centre l, h_centre (o + l')]
  · grind only [h_far n' (o + l + 1)]
  · grind only [h_centre l', h_centre (o + l)]
  · grind [h_apart (o + l) (o + l')]

section Steps

variable {j : ℕ} {P : Parameters} (D : Data P) {z : Bool} {o i : ℕ} (τ : D.Φ)

/-- Each entry of the doubled parameter `D.gridParam z o i j τ` at the node `(i, j)` has the parity
of `card (D.GridIndex z i j) - 1`, the size of the index set minus one. -/
lemma even_gridParam_add_card_sub_one (x : D.GridIndex z i j) :
    Even (D.gridParam z o i j τ x + card (D.GridIndex z i j) - 1) := by
  have h_t : D.t % 2 = 1 := Nat.odd_iff.1 D.t_odd
  have h_rank : card (D.GridIndex z i j) % 2 = (if z then 0 else (i + j + 1) % 2) :=
    D.card_gridIndex_mod_two z i j
  generalize card (D.GridIndex z i j) = N at h_rank ⊢
  rw [Int.even_iff, gridParam]
  rcases D.gridBlockEquiv x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind

/-- At the infinite place `τ`, two entries of the doubled parameter at a node whose signs differ
are at least `2 * D.gap = 4 * D.halfGap` apart. -/
lemma two_mul_gap_le_abs_gridParam_sub {x y : D.GridIndex z i j}
    (h_sign : D.gridSigns z o i j x ≠ D.gridSigns z o i j y) :
    2 * D.gap ≤ |D.gridParam z o i j τ x - D.gridParam z o i j τ y| := by
  have h_z : z.toNat ≤ 1 := z.toNat_le
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  wlog h_neg : D.gridSigns z o i j x ≠ 1 generalizing x y with h_main
  · rw [abs_sub_comm]
    exact h_main h_sign.symm (by grind)
  -- The added blocks have the sign `+1`, so `x`, of sign `-1`, is a base index.
  obtain ⟨n, hx⟩ : ∃ n : Fin (D.r + z.toNat), D.gridBlockEquiv x = .inl (.inl n) := by
    rcases hx : D.gridBlockEquiv x with (n | p) | p <;> simp_all [gridSigns]
  rw [← add_sub_add_right_eq_sub _ _ ((D.gridCentres τ z).lowering (gridBlocks o i j)),
    gridParam_add_lowering, gridParam_add_lowering]
  rcases hy : D.gridBlockEquiv y with (n' | ⟨⟨l, hl⟩, b, hb⟩) | ⟨⟨l, hl⟩, b, hb⟩ <;>
    simp only [gridSigns, hx, hy, Sum.elim_inl, Sum.elim_inr, le_abs] at h_sign h_neg ⊢
  · -- `y` lies in the base
    have h_far : D.gap ≤ |D.targetParameter τ n - D.targetParameter τ n'| :=
      D.gap_le_abs_targetParameter_sub τ fun h_eq ↦ h_sign (by rw [h_eq])
    grind
  · -- `y` lies in an up block
    have h_stem : 2 * D.targetParameter τ n ≤ D.k := D.two_mul_targetParameter_le τ n
    have h_centre : 2 * D.gap ≤ D.liftWeight (l + 1) τ := D.nat_le_of_hasLogBound
    omega
  · -- `y` lies in a down block
    have h_far : 3 * D.halfGap ≤ |D.targetParameter τ n + D.liftWeight (o + l + 1) τ| :=
      D.three_mul_halfGap_le_abs_targetParameter_add_liftWeight τ hl h_neg
    grind

/-- The doubled parameter `D.gridParam z o i j τ` at the node `(i, j)` with offset `o` has, at the
infinite place `τ`, the gap `D.gap` for the signs of the node (`HasGap`): its entries are distinct,
have the parity of the rank minus one, and differ by at least `2 * D.gap` where the signs differ. -/
lemma hasGap_gridParam (z : Bool) (o i j : ℕ) : (D.gridParam z o i j τ).HasGap D.gap where
  injective := D.gridParam_injective τ
  parity := D.even_gridParam_add_card_sub_one τ
  gap _ _ := D.two_mul_gap_le_abs_gridParam_sub τ

/-- Let `o + j ≤ m`, with `o = 0` (the grids) or `i = 0` (the triangles). For every infinite place
`τ`, the sign at the index `x` of the node `(i, j)` with offset `o` is `(-1) ^ o * (-1) ^ N`. Let
`y` be the doubled entry `gridParam` at `τ` and `x`, plus `1` if the stem of `D.gridCentres τ z` and
the set `gridBlocks o i j` both have odd size. Then `N` is the number of centres outside
`gridBlocks o i j` that are up and below `y / 2`, or down and above `y / 2`. -/
lemma gridSigns_eq_mul_sign (hj : o + j ≤ D.m) (h_zero : o = 0 ∨ i = 0) (x : D.GridIndex z i j) :
    D.gridSigns z o i j x = (-1) ^ o * (D.gridCentres τ z).sign (gridBlocks o i j)
      (D.gridParam z o i j τ x + (D.gridCentres τ z).lowering (gridBlocks o i j)) := by
  have h_z : z.toNat ≤ 1 := z.toNat_le
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  rw [gridParam_add_lowering, gridSigns]
  rcases D.gridBlockEquiv x with (⟨n, hn⟩ | ⟨⟨l, hl⟩, b, hb⟩) | ⟨⟨l, hl⟩, b, hb⟩
  all_goals simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply]
  · -- A base entry with number `n` lies below the down centres `l' < n + 1 - k`.
    have h_rank : D.r + 1 = D.k + D.m := D.r_add_one
    refine D.entrySign_eq_mul_sign τ (by omega) (fun l' _ ↦ ?_) fun l' _ ↦ ?_
    · have h_stem : 2 * D.targetParameter τ n ≤ D.k := D.two_mul_targetParameter_le τ n
      have h_centre : D.gap ≤ D.liftWeight (l' + 1) τ := D.gap_le_liftWeight_succ τ l'
      omega
    · have h_above : n < D.k + (l' + 1) - 1 → D.halfGap ≤ D.targetParameter τ n + D.liftWeight
        (l' + 1)
        τ :=
        D.halfGap_le_targetParameter_add_liftWeight τ
      have h_below : D.k + (l' + 1) - 1 ≤ n → D.targetParameter τ n + D.liftWeight (l' + 1) τ ≤
        -D.halfGap :=
        D.targetParameter_add_liftWeight_le_neg_halfGap τ
      omega
  · -- An up block lies above all down centres, and it occurs only for `o = 0`.
    obtain rfl : o = 0 := by omega
    have h_sign : entrySign 0 j 0 = 1 := by simp [entrySign_eq_neg_one_pow]
    refine h_sign.symm.trans
      (D.entrySign_eq_mul_sign τ D.m.zero_le (fun l' hl' ↦ ?_) fun l' _ ↦ ?_)
    · have h_far : D.liftWeight (l + 1) τ + D.gap ≤ D.liftWeight (l' + 1) τ :=
        D.liftWeight_succ_add_gap_le τ (by omega)
      omega
    · have h_centre : D.gap ≤ D.liftWeight (l + 1) τ := D.gap_le_liftWeight_succ τ l
      omega
  · -- The missing down centres above a down block are those with `l' < o`.
    have h_sign : entrySign o j o = 1 := by simp [entrySign_eq_neg_one_pow, ← two_mul]
    refine h_sign.symm.trans
      (D.entrySign_eq_mul_sign τ (by omega) (fun l' _ ↦ ?_) fun l' hl' ↦ ?_)
    · have h_centre : D.gap ≤ D.liftWeight (l' + 1) τ := D.gap_le_liftWeight_succ τ l'
      omega
    · have h_lt : l' < o + l → D.liftWeight (l' + 1) τ + D.gap ≤ D.liftWeight (o + l + 1) τ :=
        D.liftWeight_succ_add_gap_le τ
      have h_gt : o + l < l' → D.liftWeight (o + l + 1) τ + D.gap ≤ D.liftWeight (l' + 1) τ :=
        D.liftWeight_succ_add_gap_le τ
      rw [mem_Ico] at hl'
      omega

/-- Let `τ` be an infinite place of the field `D.E`, let `o + j ≤ m`, and let `o = 0` or `i = 0`.
The doubled parameter at `τ` of the node `(i, j)` of grid `z` with offset `o` is the parameter of
the set `gridBlocks o i j` in the system `D.gridCentres τ z`. -/
lemma isParam_gridParam (τ : D.Φ) (z : Bool) (hj : o + j ≤ D.m) (h_zero : o = 0 ∨ i = 0) :
    (D.gridCentres τ z).IsParam (gridBlocks o i j) ((-1) ^ o) (D.gridParam z o i j τ) := by
  refine ⟨?_, ?_, D.gridSigns_eq_mul_sign τ hj h_zero⟩
  · rw [card_gridIndex, CentreSystem.rank, card_stem_gridCentres]
    simp [gridBlocks, gridCentres, add_assoc]
  · have h_shift (p : ℕ → Prop) :
        (∃ l : ℕ, (o ≤ l ∧ l < o + j) ∧ p l) ↔ ∃ l < j, p (o + l) :=
      ⟨fun ⟨l, hl, hp⟩ ↦ ⟨l - o, by grind⟩, fun ⟨l, h_lt, hp⟩ ↦ ⟨o + l, by omega, hp⟩⟩
    ext y
    simp only [gridParam_add_lowering, mem_image, mem_univ, true_and]
    rw [D.gridBlockEquiv.exists_congr_left]
    simp [CentreSystem.entries, CentreSystem.block, gridCentres, gridBlocks, mem_centredBlock,
      Fin.exists_iff, h_shift, or_assoc, eq_comm (a := y)]

/-! ### The parameters at the two ends of a step correspond -/

/-- The separation `D.gap - D.t - 2` of the centres is at least `500 (N + N') ^ 3` for the ranks
`N`, `N'` of two nodes `(i, j)`, `(i', j')` of a grid with `i, j, i', j' ≤ m`. -/
lemma mul_card_gridIndex_add_pow_three_le {i' j' : ℕ} (hi : i ≤ D.m) (hj : j ≤ D.m) (hi' : i' ≤ D.m)
    (hj' : j' ≤ D.m) :
    500 * (card (D.GridIndex z i j) + card (D.GridIndex z i' j')) ^ 3 ≤ D.gap - D.t - 2 := by
  have h_size : 500 * (2 * D.n D.m + 2 * D.n D.m) ^ 3 + D.t + 2 ≤ D.gap := D.nat_le_of_hasLogBound
  grw [D.card_gridIndex_le hi hj, D.card_gridIndex_le hi' hj']
  omega

/-- For `i + 1 ≤ D.m`, `j ≤ D.m` and offset `0`, the negated parameters of the nodes `(i, j)` and
`(i + 1, j)` correspond (`ParamsCorrespond`). The weight of a node with `N` indices is
`D.gridWeight z i`. The step inserts the block of the up centre `D.liftWeight (i + 1) τ`. -/
lemma paramsCorrespond_grid_succ_left (z : Bool) (i j : ℕ) (hi : i + 1 ≤ D.m) (hj : j ≤ D.m) :
    ParamsCorrespond (D.gridWeight z i (D.GridIndex z i j))
      (D.gridWeight z i (D.GridIndex z (i + 1) j))
      (-D.gridParam z 0 i j) (-D.gridParam z 0 (i + 1) j)
      (D.gridSigns z 0 i j) (D.gridSigns z 0 (i + 1) j) := by
  intro τ
  -- In grid `Ỹ` (`z = true`) the ranks are even, so the two roundings of half the rank agree.
  have h_weight (a : ℕ) : D.gridWeight z i (D.GridIndex z a j) τ =
      -(D.gridCentres τ z).centre (.inl i) + ((card (D.GridIndex z a j) : ℤ) + 1) / 2 := by
    simp only [gridWeight, gridCentres, Sum.elim_inl]
    grind [D.card_gridIndex_mod_two z a j]
  have h_param (a : ℕ) :
      (D.gridCentres τ z).IsParam (gridBlocks 0 a j) ((-1) ^ 0) (D.gridParam z 0 a j τ) :=
    D.isParam_gridParam τ z (by omega) (.inl rfl)
  rw [h_weight, h_weight]
  exact (h_param i).isBlockRule_neg_insert_of_up (h_param (i + 1)) (gridBlocks_succ_left 0 i j)
    (D.isSeparated_gridCentres τ z) (D.gridBlocks_subset τ z (by omega) (by omega))
    (inl_mem_disjSum.2 (mem_range.2 hi)) (by simp [gridBlocks])
    (D.mul_card_gridIndex_add_pow_three_le (by omega) hj hi hj) rfl

end Steps

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Rows
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHermitianUnitBesselIndexSplitGramOfMiddleIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.sigmaFinite_G₁
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.floorGroup_zero _root_.GRHReadable.New.Floors.FloorGroups.floorWeyl_mem_floorGroup _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.FloorGroups.partialUnitriangularGroup_add_two_eq_besselU _root_.GRHReadable.New.Floors.FloorGroups.splitGram_col _root_.GRHReadable.New.Floors.FloorGroups.splitGram_eq_ite_oppositeIndex _root_.GRHReadable.New.Floors.FloorGroups.splitGram_mulVec_and_vecMul_apply _root_.GRHReadable.New.Floors.FloorGroups.weylElem_star _root_.GRHReadable.New.Floors.FloorGroups.weylElem_update _root_.GRHReadable.New.Floors.FloorGroups.weylElem_zero _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.mem_partialUnitriangularGroup_of_mem_besselU _root_.GRHReadable.New.mem_partialUnitriangularGroup_of_mem_floorGroup _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Spaces Y_j and W_j, the forms on them, and the target parameter

This file treats the hermitian spaces Y_j and W_j and the forms on them, for admissible data
`New.Data` and a tame character ϑ with modulus Q. The chosen places are the prime divisors of
`New.Data.piM`, written π̄₀π̄₁ as one symbol, with conjugate `New.Data.piMBar` written π₀π₁. These
are one half of the places above M = p₀p₁, and N = ππ̄ is the level. The target parameter ς
(`New.Data.targetParameter`) is a staircase whose lower steps are at least the gap h = 2h₂ apart, so
the spaces of forms `New.Data.principalForms` are finite-dimensional. This file also sets up the
levels and Weil representation data along the spaces Y_j, the gaps of the target parameter, and the
Harish-Chandra parameters on the descent pairs (W_j, V_j).

## Main definitions and results

* `New.Data.spaceY`: the spaces Y_j with their lattices; `New.Data.spaceW`: the diagonal spaces W_j.
* `New.Data.goodForms`: the image of the idempotent e₀ on forms of principal level at the chosen
  places.
* `New.Data.isCuspKernel_typeKernel_paramW`: for signs such that entries of ς at indices of opposite
  sign differ by at least h, the kernel of this parameter (`New.Data.paramW` = 2ς) is a cusp kernel
  of order h₂.
* `New.Data.paramsCorrespond_descentPair`, `New.Data.fitsParams_descentPair`: the parameters on W_j
  and V_j correspond, by insertion of the block of the centre −w_j, and the descent pair (W_j, V_j)
  satisfies `New.DescentPair.FitsParams`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.Data.TameChar`: a character of U(1)(𝔸) of weight 0 with tame part supported on a finite set Q
  of places of norm prime to MN, Q disjoint from its conjugate.
* `New.Data.liftWeight`: the weight w_j = κ(σ) + j·h + h₂ at the infinite place σ, with
  κ = `New.Data.weight`, h the gap and h₂ half the gap.
-/

noncomputable section

/-- The bijection from κ plus a string of length 2ϱ + 1 to the basis indices
`New.Shape.BesselIndex`: κ goes to the x_i, and the string index a goes to e_a if a < ϱ, to z if
a = ϱ and to e*_{2ϱ−a} if a > ϱ (e and e* numbered from 0). -/
def New.Shape.besselIndexEquiv (𝔰 : Shape) : 𝔰.κ ⊕ Fin (2 * 𝔰.ϱ + 1) ≃ 𝔰.BesselIndex :=
  -- The inverse sends `e_i` to `i`, keeps `κ`, sends `z` to `ϱ` and `e*_i` to `2 ϱ - i`.
  Equiv.symm <|
    Equiv.ofBijective
        (Sum.elim (fun i ↦ Sum.inr ⟨i, by grind⟩)
          (Sum.elim (Sum.elim Sum.inl fun _ ↦ Sum.inr ⟨𝔰.ϱ, by grind⟩) fun i ↦
            Sum.inr ⟨2 * 𝔰.ϱ - i, by grind⟩)) <| by
      -- an injection between finite sets of the same size
      simp [↓Fintype.bijective_iff_injective_and_card, Function.Injective]
      grind

namespace New.Data

open _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Seesaw

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-! ### Sizes and places -/

/-! ### Ideles, lattices and spaces -/

/-- A finite idele that generates the ideal `(π̄₀ π̄₁)` and is `1` away from the chosen places;
see `valued_chosenIdele` and `chosenIdele_apply_of_not_isChosen`. The ideal is a modulus because
the conjugate of a chosen place is not chosen. -/
def chosenIdele : (𝔸f D.E)ˣ :=
  Modulus.generator
    { ideal := span {D.piM}
      ne_bot := by simp
      not_le_star := by simpa [IsChosen] using fun _ ↦ IsChosen.not_star }

/-- The finite idele α/β, with α the idele of the Weil data (`New.WeilData`) and β the
conjugate of `chosenIdele`, which generates the ideal (π₀π₁); it generates the fractional ideal
𝔞 = 𝔞₀/π₀π₁, where 𝔞₀ is the ideal of α. -/
def ideleA : (𝔸f D.E)ˣ := WeilData.α / star D.chosenIdele

/-- The principal finite idele of E given by the nonzero element π. -/
def piNIdele : (𝔸f D.E)ˣ := principalIdele (Units.mk0 D.piN (by simp) : D.Eˣ)

/-- The principal idele of `π` satisfies `N = π π̄`, is a uniformiser at the places `D.piNPlaces`
that divide `π` and a unit elsewhere, and no place of `D.piNPlaces` has its conjugate there. -/
lemma isSplitSquarefree_piNIdele : IsSplitSquarefree D.piNPlaces D.N D.piNIdele := by
  refine ⟨?_, fun w ↦ ?_, D.isSplitLevel_piNPlaces.star_notMem⟩
  · simp [piNIdele, ← map_mul, ← coe_star_ringOfIntegers, piN_mul_star]
  · have h_val : Valued.v (D.piNIdele.val w) = w.intValuation D.piN :=
      v_algebraMap_eq_intValuation _
    rw [h_val]
    split_ifs with hw
    · exact D.intValuation_piN (by simpa [piNPlaces] using hw)
    · simpa [piNPlaces] using hw

/-- For index j, the finite idele (a/ā) raised to ⌈(m−j)/2⌉, exponent zero for j ≥ m, where a is
the idele `New.Data.ideleA`. -/
def latticeScale : unitary (𝔸f D.E) := divStar D.ideleA ^ ((D.m - j + 1) / 2)

/-- For j < m, a bijection from the indices of X_j plus 2ϱ + 1 − j string indices to those of Y_j:
`New.Shape.besselIndexEquiv` for j = 0, an arbitrary one (the two sides have the same number of
elements) otherwise. -/
def indexEquivY : ∀ j < D.m, D.X j ⊕ Fin (2 * D.ϱ + 1 - j) ≃ D.Y j
  | 0, _ => D.shape.besselIndexEquiv
  | _ + 1, _ =>
    Fintype.equivOfCardEq <| by
      simp
      grind [n]

/-- There is a hermitian space with the signs of `Y_j` that is standard for `D.m ≤ j` and that, for
`j < D.m`, has the Gram matrix `gradedGram` (identity on `X_j`, antidiagonal on the string) and, up
to an integral change of basis that is trivial at the chosen places, the lattice basis
`gradedLatticeBasis`. The lattice basis of `V` is the finite part `V.xFin` of its point. -/
lemma exists_space_isStd_of_le_and_gram_eq_of_lt :
    ∃ V : Space D.E (D.Y j) (D.signsY j),
      -- (a) for `D.m ≤ j` the space is standard
      (D.m ≤ j → V.IsStd) ∧
      ∀ hj : j < D.m,
        -- (b) for `j < D.m` its Gram matrix is `gradedGram`
        V.J = gradedGram (D.indexEquivY j hj) (D.N : D.E) ∧
        -- (c) and its lattice basis is `gradedLatticeBasis` times an integral `k` that reduces
        -- to `1` at the chosen places
        ∃ k : intGL (D.Y j) (Ô D.E),
          (∀ x : Σ i : Fin 2, D.ChosenPlace i, intGL.map (reduceAt (D.chosenPlace x)) k = 1) ∧
          V.xFin.val =
            gradedLatticeBasis (D.indexEquivY j hj) D.ideleA D.piNIdele (D.latticeScale j) *
              (k : GL (D.Y j) (𝔸f D.E)).val := by
  by_cases! hj : D.m ≤ j
  · -- For `D.m ≤ j` all signs are `1` and the standard space does it.
    exact ⟨signedSpace D.E (D.signsY j), fun _ ↦ isStd_signedSpace (D.gridSigns_eq_one hj),
      fun h_lt ↦ absurd hj h_lt.not_ge⟩
  let J : Matrix (D.Y j) (D.Y j) D.E := gradedGram (D.indexEquivY j hj) (D.N : D.E)
  let L : Matrix (D.Y j) (D.Y j) (𝔸f D.E) :=
    gradedLatticeBasis (D.indexEquivY j hj) D.ideleA D.piNIdele (D.latticeScale j)
  -- The number of signs `-1` is half the length `2 * D.ϱ + 1 - j` of the string, rounded up; so at
  -- each infinite place there is a frame `y w` for `J` with the right signs.
  have h_frame (w : D.Φ) : ∃ y : GL (D.Y j) ℂ,
      y.val.conjTranspose * J.map (New.Φ w) * y.val = signMatrix (D.signsY j) := by
    have h_card : Exchange.negCount (D.signsY j) = (2 * D.ϱ + 1 - j + 1) / 2 :=
      (D.negCount_gridSigns false 0 j).trans (by grind)
    obtain ⟨y, hy, -⟩ :=
      exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix (D.indexEquivY j hj) (New.Φ w)
        D.N_prime.pos h_card
    have hy_unit : IsUnit y :=
      isUnit_of_mul_isUnit_right (.of_mul_eq_one _ (by rw [hy, signMatrix_mul_self]))
    exact ⟨hy_unit.unit, hy⟩
  choose y hy using h_frame
  -- At the finite places, the lattice with basis `L` is unimodular, so has an orthonormal basis
  -- `L * l` with `l` integral.
  obtain ⟨l, hl, hl_orth⟩ : ∃ l ∈ intGL (D.Y j) (Ô D.E),
      l.val.conjTranspose * (L.conjTranspose * J.map (algebraMap D.E (𝔸f D.E)) * L) * l.val = 1 :=
    exists_orthonormal_Ô
      (isUnimodular_gradedLatticeBasis_gram _ D.isSplitSquarefree_piNIdele.algebraMap_eq_mul_star)
  have hL_unit : IsUnit L :=
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right (.of_mul_eq_one _ hl_orth))
  -- Correct `l` by an integral unitary `k` with the inverse reductions at the chosen places.
  obtain ⟨k, hk⟩ : ∃ k : stdLevel D.E (D.Y j),
      stdLevel.reduceFamily D.chosenPlace k = fun x ↦
        (intGL.map (reduceAt (D.chosenPlace x)) ⟨l, hl⟩)⁻¹ :=
    ⟨liftResidue _, reduceFamily_liftResidue _⟩
  let k' : intGL (D.Y j) (Ô D.E) := ⟨k.val.val, k.prop⟩
  let V : Space D.E (D.Y j) (D.signsY j) :=
    { J
      x := mkAdelicGL (y, hL_unit.unit * (l * k'.val))
      gram_point :=
        gram_mkAdelicGL hy (gram_mul_of_gram_eq rfl (gram_mul_of_gram_eq hl_orth k.val.prop)) }
  refine ⟨V, fun h_le ↦ absurd h_le hj.not_ge, fun _ ↦ ⟨rfl, ⟨l, hl⟩ * k', fun x ↦ ?_, by rfl⟩⟩
  have hk' : intGL.map (reduceAt (D.chosenPlace x)) k' =
      (intGL.map (reduceAt (D.chosenPlace x)) ⟨l, hl⟩)⁻¹ :=
    congrFun hk x
  rw [map_mul, hk', mul_inv_cancel]

/-- The hermitian space `Y_j` with its lattice `𝖬_j`, chosen as in
`exists_space_isStd_of_le_and_gram_eq_of_lt`. Its properties are `isStd_spaceY_of_le`,
`spaceY_gram_eq` and `exists_spaceY_xFin_eq`. -/
def spaceY : Space D.E (D.Y j) (D.signsY j) :=
  (D.exists_space_isStd_of_le_and_gram_eq_of_lt j).choose

/-- For `D.m ≤ j` the space `Y_j` is standard: all its signs are `1` and its point is `1`. -/
lemma isStd_spaceY_of_le (hj : D.m ≤ j) : (D.spaceY j).IsStd :=
  (D.exists_space_isStd_of_le_and_gram_eq_of_lt j).choose_spec.left hj

/-- The last space Y_m is standard: all its signs are +1 and its point is 1. -/
instance isStd_spaceY_last : (D.spaceY D.m).IsStd := D.isStd_spaceY_of_le D.m le_rfl

/-! ### Forms and descent pairs -/

end New.Data

namespace New.Data

/-!
## Levels and Weil representation data along the chain of spaces

* `New.Data.levelY`: the integral points of `U(Y_j)` that reduce to 1 at all level places
  `New.Data.levelPlaces` (the chosen places above p₀p₁ and those of Q).
* `New.Data.LevelReductionsY`: the group of families of reductions at the level places.
* `New.Data.pointDatumY`: the datum named by the indicator of the inclusion `Y_j → Y_{j+1}` modulo
  the level places `New.Data.levelPlaces`.
-/

/-!
## Gaps of the target parameter and finiteness of spaces of forms

* `New.Data.hasGap_signsY_paramW`, `New.Data.hasGap_paramW`: for the signs of Y₀ and of W_j, entries
  of ς at indices of opposite sign differ by at least h (`New.HCParam.HasGap`).
-/

section RowKernel

variable {P : Parameters} (D : Data P) (j : ℕ) (v : D.Φ)

grind_pattern targetParameter_add_liftWeight_gap => D.targetParameter τ p, D.liftWeight j τ

/-- At each infinite place, the doubled target parameter 2ς is a parameter of gap h for the signs
`New.Data.signsY` of Y₀. -/
instance hasGap_signsY_paramW :
    (toHCParam (n := D.RowIndex) (D.signsY 0) (D.paramW v)).HasGap D.gap :=
  D.hasGap_gridParam v false 0 0 0

/-- At each infinite place, the doubled target parameter 2ς is a parameter of gap h for the signs
`New.Data.signsW` of W_j. -/
instance hasGap_paramW : (toHCParam (D.signsW j) (D.paramW v)).HasGap D.gap :=
  { D.hasGap_signsY_paramW v with
    gap := by
      -- Entries of `targetParameter` at indices of opposite sign lie on either side of `-w_j`, at
      -- least `D.halfGap` from it.
      have h_far (p : ℕ) :
          if p < D.posRank j then D.halfGap ≤ D.targetParameter v p + D.liftWeight j v
          else D.targetParameter v p + D.liftWeight j v ≤ -D.halfGap :=
        D.targetParameter_add_liftWeight_gap j v p
      grind [paramW, signsW] }

variable {s : D.RowIndex → ℤˣ}

/-- If at each infinite place `v` the doubled parameter `D.paramW v` (twice the target parameter)
has gap `D.gap` for the signs `s`, then the product kernel `typeKernel D.paramW s` is a cusp kernel
of order `D.halfGap`, half the gap. -/
theorem isCuspKernel_typeKernel_paramW [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap] :
    IsCuspKernel D.halfGap (typeKernel D.paramW s) := by
  -- `isCuspKernel_typeKernel` asks for the gap `500 r³ + halfGap`, and `500 r³ ≤ halfGap`.
  have h_size : 500 * D.r ^ 3 ≤ D.halfGap := D.nat_le_of_hasLogBound
  refine isCuspKernel_typeKernel fun v ↦ (hs v).mono ?_
  rw [gapThreshold, card_rowIndex, gap]
  omega

variable [∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap] in
/-- If at each infinite place 2ς is a parameter of gap h for the signs s of V, the forms on V of
parameter ς and principal level at the chosen places make up a finite-dimensional space. -/
instance instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms {V : Space D.E D.RowIndex s} : Module.Finite ℂ (D.principalForms V) :=
  V.finite_levelSpace D.isCuspKernel_typeKernel_paramW ⟨levelOf D.chosenPlace ⊥, isOpen_levelOf⟩

end RowKernel

/-!
## Harish-Chandra parameters on the seesaw spaces and descent pairs

* `New.Data.isHCParam_paramY`: the parameters on Y_m are those of the weight of the algebraic forms
  on this space.

Parameters are doubled so as to be integers.
-/

section Parameters

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Fintype _root_.GRHReadable.New.Exchange

variable {P : Parameters} (D : Data P)

attribute [-grind] m_even

/-- When the block of the only centre of `New.Data.descentCentres` is present, every entry has the
sign +. -/
lemma sign_descentCentres (τ : D.Φ) (j : D.LiftIndex) (y : ℤ) :
    (D.descentCentres τ j).sign (insert (.inr (j - 1)) ∅) y = 1 := by
  simp [CentreSystem.sign, descentCentres]

/-- The doubled parameter `D.paramW τ` (2ς on W_j), with signs `D.signsW j` and read as a vector by
`toHCParam`, is a parameter of the centre system `D.descentCentres τ j` with no block (∅) and global
sign 1. Its entries are those of the stem {2ς_p : p < r}, and the sign is − exactly at the entries
below −2w_j, with w_j = `D.liftWeight j τ`. -/
lemma isParam_paramW (τ : D.Φ) (j : D.LiftIndex) :
    (D.descentCentres τ j).IsParam ∅ 1 (toHCParam (D.signsW j) (D.paramW τ)) := by
  have h_lowering : (D.descentCentres τ j).lowering ∅ = 0 := by simp [CentreSystem.lowering]
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · rw [card_rowIndex, CentreSystem.rank, Finset.sum_empty]
    exact (D.card_stem_gridCentres τ false).symm
  · rw [h_lowering]
    ext y
    simp [CentreSystem.entries, descentCentres, gridCentres, paramW,
      D.basisNumber.exists_congr_left, Fin.exists_iff]
  · have h_pos : 0 < D.halfGap := D.nat_le_of_hasLogBound
    have h_counts : (D.descentCentres τ j).CountsFor (.inr (j - 1)) (D.paramW τ x) ↔
        D.posRank j ≤ D.basisNumber x := by
      have h_far : if D.basisNumber x < D.posRank j then
            D.halfGap ≤ D.targetParameter τ (D.basisNumber x) + D.liftWeight j τ
          else D.targetParameter τ (D.basisNumber x) + D.liftWeight j τ ≤ -D.halfGap :=
        D.targetParameter_add_liftWeight_gap j τ (D.basisNumber x)
      rw [CentreSystem.CountsFor, descentCentres_centre,
        ite_eq_right (by simp [descentCentres, gridCentres]), paramW]
      split_ifs at h_far <;> omega
    rw [h_lowering, add_zero, one_mul, signsW,
      CentreSystem.sign_eq_ite_sign_insert (mem_singleton_self _) (notMem_empty _),
        sign_descentCentres]
    exact if_congr h_counts.symm rfl rfl

/-- For p < r + t: entry p of the doubled parameter `hcParameter` of `D.descentPair ϑ j` at τ, in
decreasing order, lowered by 2u − 1 for u = m − j + w_j − (r − 1)/2. With a = `D.posRank j` and
ς = `D.targetParameter τ`, the entries are: first 2ς_p for p < a, then the t entries
2(−w_j) + t − 1 − 2(p − a) (the doubled block of length t centred at −w_j), then 2ς_(p−t). -/
lemma hcParameter_descentPair_sub (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex) {p : ℕ}
    (hp : p < D.r + D.t) :
    hcParameter (D.descentPair ϑ j).columnCount (D.descentPair ϑ j).detExp
      (card (D.RowIndex ⊕ Fin D.t)) τ p -
        2 * (D.m - j + D.liftWeight j τ - D.r / 2) + 1 =
      if p < D.posRank j then 2 * D.targetParameter τ p
      else if p < D.posRank j + D.t then
        2 * -(D.liftWeight j τ : ℤ) + D.t - 1 - 2 * (p - D.posRank j : ℕ)
      else 2 * D.targetParameter τ (p - D.t) := by
  rw [D.hcParameter_descentPair ϑ τ j (hp.trans_eq D.card_rowIndex_sum_fin.symm)]
  grind [D.r_add_one, D.r_odd, D.t_odd]

/-- Let ϑ be a tame character, τ an infinite place, 1 ≤ j ≤ m, w_j = `D.liftWeight j τ` and
u = m − j + w_j − ⌊r/2⌋. Let l = `paramV τ` − 2u, where `paramV τ` is twice the Harish-Chandra
parameter at τ on the positive definite space V_j of rank r + t of the j-th descent pair. The system
`New.Data.descentCentres` has the stem {2ς_p : p < r}, with ς = `D.targetParameter τ`, and one
centre, with index `.inr (j - 1)`, value −w_j and block {−2w_j + t − 1 − 2b : b < t}. Then l is the
parameter of this system with the block present and common sign 1: the ranks agree, the numbers l
x + 1 are the entries of the stem and of the block, and each of them has the sign +. -/
lemma isParam_paramV (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex) :
    (D.descentCentres τ j).IsParam (insert (.inr (j - 1)) ∅) 1
      (toHCParam 1 fun x : D.RowIndex ⊕ Fin D.t ↦
        (D.descentPair ϑ j).paramV τ x - 2 * (D.m - j + D.liftWeight j τ - D.r / 2)) := by
  have h_stem : #(D.descentCentres τ j).stem = D.r := D.card_stem_gridCentres τ false
  have h_lowering : (D.descentCentres τ j).lowering (insert (.inr (j - 1)) ∅) = 1 := by
    simp [CentreSystem.lowering, h_stem, D.r_odd]
  refine ⟨?_, ?_, fun x ↦ by rw [sign_descentCentres, one_mul, Pi.one_apply]⟩
  · rw [card_rowIndex_sum_fin, CentreSystem.rank, h_stem]
    simp [descentCentres, gridCentres]
  · have h_posRank : D.posRank j ≤ D.r := by grind [j.prop, D.r_add_one]
    have h_card : card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := D.card_rowIndex_sum_fin
    let shift (y : ℤ) : ℤ := y - 2 * (D.m - j + D.liftWeight j τ - D.r / 2) + 1
    have h_image : univ.image (shift ∘ (D.descentPair ϑ j).paramV τ) =
        (range (card (D.RowIndex ⊕ Fin D.t))).image
          (shift ∘ hcParameter (D.descentPair ϑ j).columnCount
          (D.descentPair ϑ j).detExp (card (D.RowIndex ⊕ Fin D.t)) τ) := by
      rw [← image_image, ← image_image, (D.descentPair ϑ j).isHCParam_paramV.image_eq τ]
    rw [h_lowering, CentreSystem.entries_insert, CentreSystem.block, descentCentres_centre]
    refine h_image.trans (Finset.ext fun y ↦ ?_)
    -- Unfold both sides to entries of the shifted parameter, of the stem and of the block.
    simp only [CentreSystem.entries, biUnion_empty, union_empty, descentCentres, gridCentres,
      mem_union, mem_image, Finset.mem_range, mem_centredBlock, Function.comp_apply, Sum.elim_inr,
      Bool.toNat_false, Nat.sub_zero, Nat.cast_zero, add_zero, shift]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [D.hcParameter_descentPair_sub ϑ τ j (hp.trans_eq h_card)]
      split_ifs
      · exact .inl ⟨p, by omega, rfl⟩
      · exact .inr ⟨p - D.posRank j, by omega, rfl⟩
      · exact .inl ⟨p - D.t, by omega, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨b, hb, rfl⟩)
      · -- An entry of `ς` keeps its position above the block and moves down by `t` below it.
        by_cases h_above : p < D.posRank j
        · refine ⟨p, by omega, ?_⟩
          rw [D.hcParameter_descentPair_sub ϑ τ j (by omega), ite_eq_left h_above]
        · refine ⟨p + D.t, by omega, ?_⟩
          rw [D.hcParameter_descentPair_sub ϑ τ j (by omega)]
          grind
      · refine ⟨D.posRank j + b, by omega, ?_⟩
        rw [D.hcParameter_descentPair_sub ϑ τ j (by omega)]
        grind

/-- Let `ϑ` be a tame character and 1 ≤ j ≤ m. The doubled parameter 2ς = `D.paramW` on W_j (signs
`D.signsW j`) and the doubled parameter `paramV` of the j-th descent pair `D.descentPair ϑ j` on V_j
(all signs +) correspond: at every infinite place τ they satisfy the block rule `New.IsBlockRule`
for two weights. The first is the number `negCount (D.signsW j)` of minus signs of W_j, which is
m − j (`negCount_signsW`). The second is ⌊(r + t)/2⌋ − w_j(τ). -/
lemma paramsCorrespond_descentPair (ϑ : D.TameChar) (j : D.LiftIndex) :
    ParamsCorrespond (fun _ : D.Φ ↦ negCount (D.signsW j))
      (fun τ : D.Φ ↦ (card (D.RowIndex ⊕ Fin D.t) / 2 : ℕ) + -(D.liftWeight j τ : ℤ))
      D.paramW (D.descentPair ϑ j).paramV (D.signsW j) 1 := by
  intro τ
  obtain ⟨h_one_le, h_le⟩ : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ D.m := j.prop
  let u : ℤ := D.m - j + D.liftWeight j τ - D.r / 2
  have h_centre : Sum.inr (j - 1 : ℕ) ∈ (D.gridCentres τ false).centres := by
    simpa [gridCentres] using Nat.sub_one_lt_of_le h_one_le h_le
  have h_gap : 500 * (card D.RowIndex + card (D.RowIndex ⊕ Fin D.t)) ^ 3 ≤ D.gap - D.t - 2 := by
    have h_size : 500 * (D.r + (D.r + D.t)) ^ 3 + D.t + 2 ≤ D.gap := D.nat_le_of_hasLogBound
    grind [card_rowIndex_sum_fin, card_rowIndex]
  -- Insert the block of the centre `-w_j`, then raise the first weight by `u`.
  have h_rule : IsBlockRule (-D.liftWeight j τ + card D.RowIndex / 2)
      (-D.liftWeight j τ + card (D.RowIndex ⊕ Fin D.t) / 2) (toHCParam (D.signsW j) (D.paramW τ))
      (toHCParam 1 fun x : D.RowIndex ⊕ Fin D.t ↦ (D.descentPair ϑ j).paramV τ x - 2 * u) := by
    rw [← descentCentres_centre]
    exact (D.isParam_paramW τ j).isBlockRule_insert_of_down (D.isParam_paramV ϑ τ j) rfl
      ((D.isSeparated_gridCentres τ false).subset (singleton_subset_iff.2 h_centre))
      (empty_subset _) (mem_singleton_self _) (notMem_empty _) h_gap rfl
  have h_weight : (negCount (D.signsW j) : ℤ) = -D.liftWeight j τ + card D.RowIndex / 2 + u := by
    grind [negCount_signsW, card_rowIndex]
  rw [h_weight]
  simpa [add_comm] using h_rule.shift u 0

/-- The doubled parameter 2ς = `D.paramW` on W_j fits the j-th descent pair (W_j, V_j), that is:
* it corresponds to the doubled parameter `paramV` on V_j;
* at every infinite place, `numbering c` is the position, counted from 0, of the basis vector c of
  W_j among those of its sign, ordered by decreasing ς for the sign + and increasing ς for −;
* `colsPlus τ i` vanishes if i exceeds the number of basis vectors of sign +, and `colsMinus τ i`
  vanishes if i exceeds the number of basis vectors of sign −. -/
lemma fitsParams_descentPair (ϑ : D.TameChar) (j : D.LiftIndex) :
    (D.descentPair ϑ j).FitsParams D.paramW := by
  let a : ℕ := D.posRank j
  refine ⟨D.paramsCorrespond_descentPair ϑ j, fun τ c ↦ ?_, fun τ i hi ↦ ?_, fun τ i hi ↦ ?_⟩
  · -- As ς decreases, the vectors that precede c are those of its sign with a smaller number
    -- (sign 1) or a larger number (sign -1).
    dsimp [descentPair, signsW]
    split
    · have h_count :
          #{x : D.RowIndex | a ≤ D.basisNumber x ∧ D.basisNumber c < D.basisNumber x} =
            D.r - (D.basisNumber c + 1) :=
        D.card_filter_basisNumber _ _ (by grind) le_rfl
      simpa [a, paramW_lt_iff, tsub_tsub, add_comm] using h_count.symm
    · have h_count : #{x : D.RowIndex | D.basisNumber x < a ∧ D.basisNumber x < D.basisNumber c} =
          D.basisNumber c :=
        D.card_filter_basisNumber 0 _ (by grind) (D.basisNumber c).isLt.le
      simpa [a, paramW_lt_iff, lt_tsub_iff_right] using h_count.symm
  · -- There are `a` vectors of sign 1; above that height `ς_(i-1)` is at most `(t - 1) / 2 - w_j`.
    have h_card : Fintype.card {c : D.RowIndex // D.signsW j c = 1} = a := by
      grind [D.card_filter_basisNumber 0 a, signsW, units_ne_neg_self, Fintype.card_subtype]
    have h_above : a < i := h_card.symm.trans_lt hi
    simp only [descentPair, Int.toNat_eq_zero]
    grind
  · -- There are `m - j` vectors of sign -1; above that height `ς_(r-i)` is at least
    -- `-w_j - (t - 1) / 2`.
    have h_above : D.m - j < i := (D.negCount_signsW j).symm.trans_lt hi
    simp only [descentPair, Int.toNat_eq_zero]
    grind

end Parameters

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.GaloisRepresentations.SelmerHypotheses
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.AutChar.HasWeight end GRHReadable.New.AutChar.HasWeight
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bad places, ℓ-adic avatars and hypotheses on conjugate self-dual representations

Fix data `D`, a prime `ℓ` and a descent pair `O` (`New.DescentPair`) with chosen places
`O.chosenPlace`. This file introduces the bad places and the `ℓ`-adic avatars of characters of
`U(1)`. It states the hypotheses on conjugate self-dual `ℓ`-adic representations `R` of the
absolute Galois group of the CM field `D.E` under which Selmer groups are bounded: conjugate
self-dual representations of given level, main summands and representations of a type. It also
defines lift settings and the idempotents of tuples of types acting on forms. The two primes
`p₀`, `p₁` of the data are `D.levelPrime 0` and `D.levelPrime 1`.

## Main definitions and results

* `New.Selmer.IsConjSelfDual`: `R` is continuous, has a non-degenerate trace form on the span of its
  image, and is conjugate self-dual up to a twist.
* `New.Selmer.IsConjSelfDualOfLevel`: moreover `R` has given jumps and is of finite type at the
  places off a set `S` and at those above `ℓ p₀ p₁`, and has good reduction at those of them prime
  to `p₀ p₁`.
* `New.Selmer.IsMainSummandLike`: the case `S = ∅`, with conditions on the jumps, the ramification
  above `p₀ p₁` and the size of the image.
* `New.Selmer.IsLiftSetting`, `New.Selmer.typeProjection`: descent pairs with type polynomials
  suited to a twist, and the idempotents of tuples of types acting on forms.

Notions from other files:
* `New.DescentPair`: A descent pair: places M and Q, a space W of rank r with numbered basis
  vectors, an embedding of its r indices into a set of n > r indices, weights k⁺ and k⁻, and a
  character μ whose tame part is trivial off these places.
* `New.DescentPair.FormV`: the algebraic forms on the definite space `V = I_n` with the weight and
  level of `O`; the product of the groups `GL_r(k_w)` at the chosen places acts on them.
* `New.conjGal`: The map `g ↦ g^c = c g c`, with `c` complex conjugation.

## Relation to the literature

See `Lib.ClassField.Avatar.LocalGlobalCompatibility` for sources.
-/

noncomputable section

/-!
## Bad places and ℓ-adic avatars of characters of U(1)

For the data `D`, an embedding of `D.E` in `ℚ̄` (`New.Ω`) is fixed.

* `New.Selmer.avatar_conjGal_mul_avatar`: `μ(g^c) μ(g) = cyc(g)^{2j - k}`.
-/

namespace New.Selmer

open _root_.Matrix.GeneralLinearGroup _root_.Polynomial _root_.Units _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.New.AlgHeckeChar _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.AutChar.HasWeight

variable {P : Parameters} (D : Data P) (ℓ : ℕ) [ThePrime ℓ]

/-- `D.E` is a `New.CMFieldWithRoot5040`. Its embedding in `Ω` factors through the cyclotomic field
of conductor `D.cyclotomicConductor`. -/
noncomputable instance instCMFieldWithRoot5040E : CMFieldWithRoot5040 D.E :=
  {((cycloField _).val.comp P.toCycloField).toAlgebra with}

/-! ### The Galois group and the bad places -/

/-- The absolute Galois group of the field E of the data D: automorphisms of an algebraic
closure of E fixing E. -/
abbrev AbsGal : Type := Gal(Ω/D.E)

/-- The set of finite places of E above one of the two primes p₀, p₁ of the data. -/
def placesAboveM : Set (FinPlace D.E) :=
  {v : FinPlace D.E | ∃ i : Fin 2, ↑(D.levelPrime i) ∈ v.asIdeal}

/-- The finite set of places of E dividing `ℓ p₀ p₁ N`, with `N` the level of the data; these are
the bad places. -/
noncomputable def badPlaces : Finset (FinPlace D.E) :=
  (finite_natCast_mem (K := D.E) (ℓ * (D.M * D.N))).toFinset

variable {D ℓ}

@[simp, grind =]
lemma star_mem_placesAboveM {v : FinPlace D.E} : star v ∈ placesAboveM D ↔ v ∈ placesAboveM D := by
  simp [placesAboveM]

@[fun_prop]
lemma continuous_cyclotomicInv : Continuous (cyclotomicInv ℓ D.E (PadicAlgCl ℓ)) :=
  continuous_coe_inv.comp continuous_cyclotomicCharIn

/-! ### Avatars and the cyclotomic character -/

end New.Selmer

/-!
## The chosen places of the level places

For the level places L = `D.levelPlaces ϑ`, the chosen places of L are chosen in the sense of
`New.Data.IsChosen`, lie above p₀ or p₁ and are outside the modulus of ϑ.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.ExchangeData
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Data of the three exchanges: the carrier, the choices and the functions 𝖥_i

For admissible data `D`, the element `ϖ = New.Data.piM` of 𝓞_E generates the product of the primes
at the places `New.Data.chosenPlace`. The file defines the objects of the three exchanges that turn
a twist into a number on `W_j = New.Data.spaceW`, `1 ≤ j ≤ m`: the carrier φ° with its coefficients
𝖺, the modulus `ϖ^c`, the index sets of the spaces, the characters, the choices `i`, the fixed
polynomial `P` and the functions `𝖥_i`.

The standard definite space `E^n` is also written `I_n`, and `υ = New.WeilData.upsilonU1` is the
character `ν_η` of weight 1 and trivial tame part. The letter `ϑ` denotes a tame character
(`New.Data.TameChar`); it is a twist only where this is said.

| object | Lean name | object | Lean name |
|---|---|---|---|
| `S = E^{2m,m}` | `CarrierIndex` | `χ′` | `twistedChiMPow` |
| `W♭ = E^{6m+1}` | `FlatIndex` | `ν″` | `firstFactorChar` |
| `V″`, `W′` | `FirstFactorIndex` | `ν♭ υ^m` | `carrierChar` |
| `V°` | `SecondFactorIndex` | `φ°`, `𝖺 χ′` | `carrierForm`, `carrierCoeff` |
| columns of `μ⁺`, plus Δ′ indices | `DetIndex` | `P`, `𝖥_i` | `paddedMinorProd`, `choiceFn` |
| choices `i` | `ChoiceIndex` | `u`, `u°` | `conjHolomorphicWeight`, `kernelWeight` |

## Main definitions and results

* `New.Rows.carrierForm`: the carrier φ°, the theta lift of the constant function from the unitary
  group of a negative definite space to that of a space with signs `+1` on `2 m` and `−1` on `m`
  coordinates.
* `New.Rows.carrierCoeff`: the coefficients 𝖺 times a character, a class sum of theta kernels
  between two definite spaces.
* `New.Data.choiceFn`: the function `𝖥_i` on `U(W_j)`, the integral of the carrier against a theta
  kernel.
* `New.Data.isTameFor_of_hasWeight`, `New.Data.isTameFor_twistedChiMPow`: let `ϑ` be a twist,
  `c ≠ 0`, and take a character whose tame part is `ψ * ϑ.tamePart`, with `ψ` non-trivial exactly at
  the chosen places. It ramifies exactly at the places dividing `D.twistModulus ϑ c`, that is, the
  chosen places and the places in `ϑ.Q` (`New.Exchange.IsTameFor`). This applies to
  `New.Data.twistedChiMPow`.
* `New.Rows.exists_int_weylRep_invariant_fockPoly_eq_smul_monomial`: for a monomial of the right
  degrees there is an integral vector whose Fock polynomial is a nonzero multiple of the monomial.
  The vector is fixed by the elements that act trivially on the rows of the monomial.

Notions from other files:
* `New.Modulus`: a nonzero ideal of 𝓞_E that is never divisible by both a place w and its conjugate
  w̄.
* `New.Data.spaceW`: the diagonal hermitian space `W_j` of rank r over E with signs `D.signsW j`.
* `New.Data.liftWeight`: the natural number `κ_j`, a function of the infinite place; the character
  `New.Data.liftChar` of the `j`-th lift has weight `−κ_j`.
* The numbers of `D`: the rank `r` of `W_j`, the number `m` of lifts, `k = r + 1 − m`, `t = 5 r`,
  the gap `Δ = New.Data.gap = 2 r ^ 8` and `Δ′ = New.Data.reducedHalfGap = Δ / 2 − (t + 1) / 2`.
* `New.Data.descentPair`: the data (`New.DescentPair`) of the lift from `W_j` to `I_{r+t}`. They
  include a `numbering` of the basis vectors of `W_j` and, at each infinite place, two partitions
  `μ⁺`, `μ⁻` given by their numbers `colsPlus`, `colsMinus` of columns of each height.
* `New.Data.TameChar`, `New.Data.Twist`: a character of U(1)(𝔸) of weight 0 whose tame part is
  trivial outside a finite set Q of places; it is a twist if the tame part is non-trivial on all of
  Q.

## Use in the argument

* The carrier φ° and the coefficients 𝖺: the class sum of a twisted square kernel against 𝖺 is a
  multiple of φ°. See `New.OneLift.ComparisonOperator.ThreeExchanges`.
* Moduli, index sets, polynomial and functions `𝖥_i`: the third exchange and its left side as a
  theta series. See `New.OneLift.ComparisonOperator.ThreeExchanges` and
  `New.OneLift.ComparisonOperator.FirstFactors`.
* Order, weights and gaps on `W_j`: the functions `𝖥_i` separate good forms. See
  `New.OneLift.ComparisonOperator.ProductsSpan`.
* Integral vectors with a monomial Fock polynomial: the height bound for inverse ratios of twisted
  to untwisted Hecke L-values. See `New.OneLift.HeckeValues.TwistedValueHeights`.
-/

noncomputable section

/-! ## The ideal generated by ϖ -/

/-! ## Stacked determinants, the trivial modulus, the carrier φ° and the coefficients 𝖺 -/

/-!
## Moduli, index sets, polynomial and functions of the third exchange

The objects of the third exchange for admissible data `D` (`New.Data`), a tame character `ϑ`
(`New.Data.TameChar`) and an index `j`. The spaces `V″` and `V°` are the standard definite spaces
(all signs `+1`) on the index sets `New.Data.FirstFactorIndex` and `New.Data.SecondFactorIndex`.
-/

namespace New.Data

open _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Rows _root_.GRHReadable.New.WeilData _root_.Fintype _root_.Sum _root_.GRHReadable.New.LevelPlaces _root_.NumberField

variable {P : Parameters} (D : Data P)

/-! ### Index sets and the numbering of the basis -/

/-- The index set of V°: the r indices of W_j and t − 9m − 1 − r further ones. -/
abbrev SecondFactorIndex : Type := D.RowIndex ⊕ Fin (D.t - 9 * D.m - 1 - D.r)

/-- The set of classes of U(V°) at principal level ϖ²: double cosets of U(V°)(𝔸_f) by the
rational points and the congruence subgroup modulo ϖ². -/
abbrev SecondFactorClasses : Type := StdClasses (principalLevel D.SecondFactorIndex (D.piM ^ 2))

/-! ### Choices of classes and rows -/

variable {D} (ϑ : D.TameChar) (j : D.LiftIndex)

/-! ### Characters, padding, the polynomial and the functions `𝖥_i` -/

/-- The j-th descent pair `New.Data.descentPair` at the trivial character: the data of the lift from
W_j to I_{r+t}, with a `numbering` of the basis vectors of W_j and the numbers `colsPlus τ h`,
`colsMinus τ h` of columns of height h of two partitions μ⁺, μ⁻ at each infinite place τ. -/
abbrev untwistedDescentPair : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) :=
  D.descentPair TameChar.one j

/-- The index set of the determinants at the place τ, one for each column of the partition μ⁺.
Let r₊ = `D.posRank j` = k + j − 1, with k = r + 1 − m, be the number of plus signs of W_j. For each
height h < r₊ there are `(untwistedDescentPair j).colsPlus τ h` indices, the number of columns of
height h that the data of the j-th lift assign to μ⁺; for the height r₊ there are
Δ′ = `D.reducedHalfGap` indices. -/
abbrev DetIndex (τ : InfinitePlace D.E) : Type :=
  (Σ h : Fin (D.posRank j), Fin ((untwistedDescentPair j).colsPlus τ h)) ⊕ Fin D.reducedHalfGap

end New.Data

/-! ## Determinant count and character exponent at each infinite place -/

/-!
## Integral vectors with a monomial Fock polynomial

Here `X` is lift data from `U(1)` to a definite unitary group. For a monomial, an integral vector is
found whose Fock polynomial (`New.DescentPair.fockPoly` of `X.descentPair`) is a multiple of
that monomial.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.ExplicitMatching
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Explicit real data: the exchange identity for a definite space with determinant data

`New.Rows.exists_stdClassSum_eq_mul_integral_modKernel` follows from the identity
`New.Exchange.exchange_identity` for the positive definite standard space `I_a` of rank `card a`,
with the real data made explicit as products of determinants.

Its archimedean step, `New.Rows.exists_mul_apply_eq_apply_matchedPoly`, takes an identity between
functionals on two Fock spaces that holds for one polynomial and its translates, and moves it to
explicit products of determinants.

## Main definitions and results

* `New.Rows.matchedPoly`: the explicit polynomial for the pair of signs on `b` and on `n`.
* `New.Rows.realPairWeil_stackedDetProd`, `New.Rows.realPairWeil_matchedPoly`: the laws of
  `New.Rows.stackedDetProd` and `New.Rows.matchedPoly` under the real Weil representation
  `New.realPairWeil`.
* `New.Rows.exists_mul_apply_eq_apply_matchedPoly`: the matching of `New.Rows.stackedDetProd` with
  `New.Rows.matchedPoly`.
* `New.Rows.exists_stdClassSum_eq_mul_integral_modKernel`: a multiple, possibly zero, of the class
  sum equals a non-zero multiple of the integral over the group of the complementary space.
* `New.Rows.exists_mul_stdClassSum_eq_integral_modKernel`: the same identity divided by its non-zero
  constant, with the characters absorbed into the kernels and a free character for `I_a`.

Notions from other files:
* `New.GInf`: The archimedean unitary group G_∞ for signs s: one copy of the complex unitary group
  U(diag s) for each infinite place of E.
* `New.PairFock`, `New.Fock.polyVector`, `New.realPairWeil`: the Fock space of a pair of signs, the
  vector in it attached to a polynomial, and the real Weil representation of the pair on it.
* `New.Rows.stackedDetProd`: The product over τ and k of the determinants of M_{τk} stacked over the
  variable matrix x_τ (`New.Rows.stackedDet`), columns ordered by e.
* `New.AreMatched`: Φ lives on the rows `a` of k⁻¹ and Ψ on the columns `b` of k, for k in GL_n(O),
  and there the values differ by the factor χ(det k). Here the subring O is always `⊤`.
* `New.Exchange.lValueProd`: The number (∏_{w ∈ S} Nw)^(e²) · ∏_{z=1}^{e} |L^S(z, ν)|², for a
  natural number e.

## Relation to the literature

A multiple of a theta kernel summed over a definite unitary group equals a kernel integrated over a
unitary group of no larger rank, with explicit determinant polynomials on both sides. The size of
the multiple is given by Hecke L-values and the conductor up to one fixed factor, which may be zero.
The first term identity between theta integrals of complementary spaces and the harmonic polynomials
given by determinants are known in the literature. Related work: Gan–Qiu–Takeda, The regularized
Siegel–Weil formula, 2014 (after Kudla–Rallis, 1994; Ichino, 2004); Kashiwara–Vergne, On the
Segal–Shale–Weil representations and harmonic polynomials, 1978; Böcherer–Schulze-Pillot, Siegel
modular forms and theta series attached to quaternion algebras, 1991.
-/

noncomputable section

/-!
## Archimedean step for products of determinants in Fock space

Let the pair be U(signs on `n`) × U(`a`). As seen by functionals invariant under U(`a`), a mean over
a circle in the torus removes all variables but one square block, and averaging over U(`a`)
(`New.exists_forall_eq_mul_map_det_pow`) leaves a multiple of the product of determinants for the
standard frame `(1 0)`. Polarisation passes from the unitary translates of that frame to all
matrices, since the products of determinants lie in a module that is irreducible under the unitary
group (`New.exists_pairedDetProd_eq_sum_unitary`).
-/

section RealMatching

namespace New.Rows

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.Sum _root_.GRHReadable.New.Fock _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.Real _root_.ComplexOrder

variable {E n m a b p l : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] [Fintype a] [DecidableEq a] [Fintype b] [Fintype p] [DecidableEq p] [Fintype l]
  [DecidableEq l]

section Blocks

variable (f : p ⊕ l ≃ b) (j : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
  {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)]

/-- The signs on `b ≃ p ⊕ l` that are `+1` on `p` and `-1` on `l`. -/
abbrev blockSigns : b → ℤˣ := (1 ⊕ᵥ -1) ∘ f.symm

/-- The embedding of the compact groups `U(m)`, one for each infinite place, as the positive block
of the unitary group of signs `blockSigns j`. -/
@[simps!]
def posBlockEmb : GInf E (1 : m → ℤˣ) →* GInf E (blockSigns j) :=
  ((U.reindex j (by simp [signMatrix])).toMonoidHom.comp (U.inl 1 (-1))).compLeft (InfinitePlace E)

omit [DecidableEq p] [DecidableEq l] in
@[simp↓]
lemma card_neg_blockSigns : card {i : b // blockSigns f i = -1} = card l := by
  simp [Fintype.card_subtype, card_filter, reindex_equiv f, -sum_boole]

end Blocks

end New.Rows

end RealMatching

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Norms.AdjointThetaLift
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHermitianUnitBesselIndexSplitGramOfMiddleIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.sigmaFinite_G₁
namespace GRHReadable.New.DescentPair end GRHReadable.New.DescentPair
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The lift Θ_W, its adjoint and its norm

For a descent pair (`New.DescentPair`, a descent datum) with spaces W and V, the lift Θ_W is the
theta lift from forms on W to algebraic forms on V. The descent `New.DescentPair.normalizedDescent`
maps forms on V to functions on the adelic group of W; it is defined as a class sum and shown here
to be the adjoint of Θ_W. Both commute with the finite group of the chosen places. The finite datum
of the lift is the block datum modulo `π_M Q` times the vacuum, and the block datum is sharp for the
level `J_M`. For the pair `New.Data.descentPair D ϑ j`, which is `(W_j, V_j)` with a tame character
ξ = `ϑ`, the lift Θ_{j,ξ} = `New.Data.singleLift` goes from the forms of level `J_M` on W_j to the
definite space V_j.

## Main definitions and results

* `New.DescentPair.thetaLift`: the lift Θ_W from forms on W to forms on V. It is the lift
  `New.formLift` by the datum `New.DescentPair.fockDatum` of the highest vector, read as an
  algebraic form.
* `New.Data.singleLift`: the lift Θ_{j,ξ} on `New.Data.principalForms` on W_j. It is Θ_W for the
  pair `New.Data.descentPair` when 1 ≤ j ≤ m and 0 otherwise.
* `New.DescentPair.inner_thetaLift`: `New.DescentPair.normalizedDescent` is adjoint to
  `New.DescentPair.thetaLift`, for the Petersson product on `W` and the class sum product on `V`.
* `New.Data.coe_adjoint_singleLift`, `New.Data.normalizedDescent_eq_zero_iff`: the adjoint of
  Θ_{j,ξ} is the descent θ, so θ kills exactly the forms orthogonal to the lifts.
* `New.Data.singleLift_injective`, `New.Data.exists_hasSum_rallisTerm_inner_singleLift`: Θ_{j,ξ} is
  injective, and its Gram form is a constant `A` times the factor `New.DescentPair.gramFactor` of
  the pair times the sum of the terms `New.Data.rallisTerm`.
* `New.Data.exists_hasSum_inner_singleLift`: the same Gram form as a constant `c` times
  `New.DescentPair.twistFactor` times the sum of the terms `cosetTerm`.

Notions from other files:
* `New.Data.descentPair`: the pair of W_j, of rank r, and the definite space V_j, of rank r + t,
  with the character χ_j ξ = `New.Data.liftChar` of weight −κ_j and the places
  `New.Data.levelPlaces`.
* `New.Data.principalForms`: the forms of parameter λ^Y (twice it is `New.Data.paramW`) and level
  `J_M`, which is principal at the chosen places and maximal elsewhere.

## Relation to the literature

For every tame twist, the theta lift from U(W_j) to a definite unitary group of much larger rank is
injective, and its Gram form is a non-zero twist-free constant times an explicit count at the level
and the twist's conductor times a sum of Hecke operators. The Rallis inner product in the convergent
range, with small-support data giving injectivity at a level, is known in the literature. Related
work: J.-S. Li, Non-vanishing theorems for the cohomology of certain arithmetic quotients, 1992;
Cossutta–Marshall, Theta lifting and cohomology growth in p-adic towers, arXiv 1106.2765, 2011;
Rallis, Injectivity properties of liftings associated to Weil representations, 1984; Rallis,
L-functions and the oscillator representation, 1987.
-/

noncomputable section

namespace New

/-!
## The theta lift of a descent pair as an equivariant map of forms

* `New.DescentPair.normalizedDescent_mul_eq_normalizedDescent_formAction`: the descent θ turns the
  action `New.DescentPair.formAction` into right translation by the stabiliser of the standard
  lattice.
* `New.DescentPair.thetaLift`, `New.Data.singleLift`: the lifts, with their equivariance.
-/

section ThetaLift

open _root_.GRHReadable.Set _root_.Set _root_.MulChar _root_.GRHReadable.New.Space _root_.GRHReadable.New.stdLevel _root_.GRHReadable.New.DescentPair

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] (O : DescentPair E r n)

/-- If the parameter `l` on `W` fits the pair, the datum of the highest vector is an arrow from `W`
to `V`: the theta lift by it takes forms of parameter `l` to forms of parameter `O.paramV`. -/
lemma DescentPair.FitsParams.isArrow_fockDatum [Nonempty r] {O : DescentPair E r n}
    {l : NumberField.InfinitePlace E → r → ℤ} (hfit : O.FitsParams l) :
    IsArrow O.pairThetaKernel (typeKernel l O.signs) (typeKernel O.paramV 1)
      (O.fockDatum (highestVector O.columnCount O.paramV)) :=
  (hfit.isEdge.isArrow O.charW O.charV O.blockDatum.property).left

/-- The lift `Θ_W` from forms on `W`, of any level and of a parameter `l` that fits the pair, to
algebraic forms on `V`: the theta lift by the datum `O.fockDatum` of the highest vector, read as an
algebraic form. That `l` fits the pair (`New.DescentPair.FitsParams`) means that it corresponds to
the parameter `O.paramV` on `V` and to the numbering and column multiplicities of the pair;
`O.signs` are the signs of `W` and `typeKernel l O.signs` is the type of parameter `l` there. -/
noncomputable def DescentPair.thetaLift [Nonempty r] {l : NumberField.InfinitePlace E → r → ℤ}
    (hfit : O.FitsParams l) : O.W.Form (typeKernel l O.signs) →ₗ[ℂ] O.FormV :=
  (((stdSpace E n).toAlgForm O.isHCParam_paramV).toLinearMap ∘ₗ formLift O.pairThetaKernel
    (typeKernel l O.signs) (typeKernel O.paramV 1)
    (O.fockDatum (highestVector O.columnCount O.paramV))).codRestrict _ fun y ↦ by
    -- The level on `V` acts on the datum through the character of `O.FormV`.
    refine mem_levelSpace.2 fun k ↦ ?_
    have h_datum := O.omega_fockDatum_star 1 k (highestVector O.columnCount O.paramV)
    simp only [map_one, Module.End.one_apply, star_highestVector] at h_datum
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← toAlgForm_formRep,
      hfit.isArrow_fockDatum.formRep_formLift_of_eq_smul h_datum, map_one, Module.End.one_apply,
      map_smul]

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar)

/-- The lift `Θ_{j,ξ}`, for the tame character `ξ = ϑ`, from the forms of level `J_M` on `W_j` to
the forms on `V_j`. It is the restriction of the lift `Θ_W` of the pair `D.descentPair ϑ j`, and `0`
for `j` outside `1, …, m`. -/
noncomputable def Data.singleLift (j : ℕ) :
    D.principalForms (D.spaceW j) →ₗ[ℂ] (D.descentPair ϑ j).FormV :=
  if hj : j ∈ D.LiftIndex then
    ((D.descentPair ϑ j).thetaLift (D.fitsParams_descentPair ϑ ⟨j, hj⟩)).domRestrict
      (D.principalForms (D.spaceW j))
  else 0

end ThetaLift

/-!
## Formulas for lift and descent, and the block datum

`M` is the family `chosenPlace` of chosen places and `Q` the family `twistPlace` of the places of
the twist.

* `New.DescentPair.blockFn`: the block datum as a function modulo `π_M Q`.
* `New.DescentPair.blockDatum_eq_vacuumDatum`: `New.DescentPair.blockDatum` is the vacuum datum of
  `New.DescentPair.blockFn`.
* `New.DescentPair.isSharpFn_blockFn`, `New.DescentPair.gramFactor_div_card`: the block datum is
  sharp, and the index of the level on `V` times its mass `New.DescentPair.blockMass` is `c_Q` times
  a factor of the chosen places.
-/

/-!
## The lift from W_j, adjoint to the descent

`Θ_{j,ξ}` with `ξ = ϑ`, or `Θ_j` for short, is the lift `D.singleLift ϑ j`, and
`J_M = levelOf D.chosenPlace ⊥` is the level of the forms `D.principalForms`.
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.HeckeValues.CharacterLiftNorm
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The lift of a character and its squared norm as a Hecke L-value

Let `p = (ν, z)` be a critical pair (`New.Data.CriticalPair`) with `z ≥ 2` and `ϑ` a tame character
with set of places `Q`. The first section defines the lift `φ` of `ν ϑ` from `U(1)` to the definite
`U(2 z)`, a denominator for its values, and its normalized squared norm. The second section works
with any lift data `X` (`New.LValueData`) and the lift `X.trivialLift`, which differs from `φ` by
the scales of the vacuum and of the derivatives. For even rank `2 k ≥ 4` its squared norm is an
explicit multiple of the value at `k` of the partial Hecke `L`-function of `X.u1Char⁻¹`, where
`X.u1Char` is the character of the data.

## Main definitions and results

* `New.Data.CriticalPair.trivialLift`: the lift `φ` of `ν ϑ`, which is the lift for these data times
  `vacuumScale ^ card n` and `(π̄ * jetScale) ^ rowLengthSum`, where `π = D.piMBar`.
* `New.Data.CriticalPair.denomBound`: a denominator `n_ν` for the values of `φ`.
* `New.Data.CriticalPair.algPart`: the squared norm of `φ` divided by `N(Q) ^ (2 z - 1)`;
  `New.Data.CriticalPair.integralAlgebraicPart` is its multiple by
  `n_L = chosenGroupOrder * denomBound ^ 2`.
* `New.LValueData.trivialLift_eq_smul_thetaLift`: `X.trivialLift` is the theta lift of the constant
  function `1` times the index of the level of `U(1)`.
* `New.LValueData.hasLiftHeckePolynomial_trivialLift`: at split places off the level,
  `X.trivialLift` is spherical, with the Hecke polynomials of a lift of the trivial system
  (`New.DescentPair.HasLiftHeckePolynomial`).
* `New.LValueData.inner_thetaLift_constForm_self`: Rallis' inner product formula
  `New.SiegelWeil.IsSharp.petersson_lift_eq_integral` for the constant `1`. It gives the squared
  norm of the theta lift of `1` as a multiple of the sum of the coefficients of the vacuum.

Notions from other files:
* `New.Data.TameChar`: a character of `U(1)(𝔸)` of weight `0` whose tame part is supported on a
  finite set `Q` of places of norm prime to `D.M * D.N`, with `Q` disjoint from its conjugate.
* `New.LValueData`: two families of split places (`chosenPlace`, and `twistPlace` for `Q`), row
  lengths `rowLength`, and a character `u1Char` of `U(1)(𝔸)` whose tame part is trivial off these
  places.
* `New.LValueData.descentPair`: the descent datum (`New.DescentPair`) attached to the data. Its
  source is the definite line, and its weight has one row of length `rowLength τ` at each infinite
  place `τ`.
* `New.Parameters.vacuumScale`, `New.Parameters.jetScale`: the scaling factor of the vacuum, and the
  scale at which Taylor series of theta functions are taken.
* `New.Data.chosenGroupOrder`: a common multiple of the orders of the stabilisers in the class sums.
* `New.placeSign`: signs on the places of `E` whose Euler product at `k` is the value at `2 k` of
  the zeta function `ζ_F` of the maximal real subfield `F`, over which `E` is unramified.

## Relation to the literature

See `Lib.SiegelWeil.RallisInner.SharpData` for sources.
-/

noncomputable section

/-! ## The lift of a pair, its denominator and the algebraic part -/

section AlgebraicPartDefs

open _root_.Fintype

namespace New.Data.CriticalPair

variable {P : Parameters} {D : Data P} (p : D.CriticalPair) (n : Type) [Fintype n] [DecidableEq n]

/-- The pair `p = (ν, z)`, with `ν` of weight `-c`, has empty row: `c τ = z` at every infinite place
`τ`. Moreover the index set `n` has `2 z` elements, and `z ≥ 2`. -/
abbrev HasEmptyRow : Prop := (∀ τ : D.Φ, p.negWeight τ = p.z) ∧ p.HasLiftRank n

/-- A denominator for the values of the lift: the number `n_ν = M ^ (4 f z) * (M d) ^ j`, where
`M = D.M`, `f = D.f` is the number of infinite places, `d = P.d`, and `j = p.rowLengthSum` is the
sum of the row lengths. -/
def denomBound : ℕ := D.M ^ (2 * D.f * (2 * p.z)) * (D.M * P.d) ^ p.rowLengthSum

variable {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n] (H : p.HasLiftRank n)
  (ϑ : D.TameChar)

/-- The multiple `n_L L^alg(z, ν ϑ)` of `algPart H ϑ` by the natural number
`n_L = chosenGroupOrder * denomBound ^ 2`. -/
def integralAlgebraicPart : ℂ := (D.chosenGroupOrder * p.denomBound ^ 2 : ℕ) * algPart H ϑ

end New.Data.CriticalPair

end AlgebraicPartDefs

/-!
## The lift of the constant function and the squared norm

This section concerns the unscaled lift `New.LValueData.trivialLift` from `U(1)` to the definite
`U(n)`, for lift data `X`. Here `New.AutChar.L μ S` is the `L`-function of `x ↦ μ(x / x̄)` without
the factors at `S` and its conjugates, and `New.hookNumber` is the squared Fock norm of the highest
vector of a weight.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Twist.FitTwists
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The ratio of twisted to untwisted Hecke L-values, main pairs and regular families of twists

Consider a pair `(ν, z)`, a tame character `ϑ` with set of places `Q` and a sign `s = ±1` (by
default `1`). For these, `New.Data.CriticalPair.ratio` is the quotient
`|L(z, (ν ϑ^s)⁻¹)| / |L(z, ν⁻¹)|`, as a complex number. The remaining definitions record what the
congruence arguments need to know about a family of twists `θ ι`. The family has one twist for each
prime `ℓ` and isomorphism `ι : ℂ ≃ ℚ̄_ℓ` (`New.PrimePadicIso`).

## Main definitions

* `New.Data.goodLift`: the lift `New.Data.singleLift` restricted to good forms, whose range is the
  space of lifts.
* `New.Data.CriticalPair.IsRamified`, `New.Data.CriticalPair.IsMainPair`: ramified pairs and main
  pairs.
* `New.Data.denominatorBudget`: the bound for the sums over primes of the logarithmic denominator
  bounds.
* `New.Data.IsNegligible`: numbers `e ℓ ≥ 0` with `∑ e ℓ log ℓ ≤ x ^ C` over every finite set of
  primes.
* `New.Data.HasSmallRatios`: families of twists `θ ι` with modulus prime to `ℓ` whose powers have
  ratios of L-values of small height.
* `New.Data.IsRegularFamily`: regular families, that is, families with small ratios for whose powers
  the projections to the lifts have small denominators.

Notions from other files:
* `New.AutChar.L`: The partial Hecke L-function of the character x ↦ ν(x/x̄) of E.
* `New.Data.CriticalPair`: An integer 1 ≤ z ≤ `D.t` and a character ν of U(1)(𝔸) of weight −c, with
  z ≤ c(v) ≤ 4 `D.b` at every infinite place v and tame part ψ supported on the chosen places.
* `New.Data.Twist`, `New.Data.MFoldTwist`: A tame character whose tame part ψ_w (for an m-fold
  twist: each ψ_wⁿ, 1 ≤ n ≤ m) is non-trivial at every place w of its finite set Q.
* `New.HeightLe`: A bound for the height of a family of complex numbers indexed by the ι.

## Relation to the literature

See `New.Congruences.FitTwistsExist` for related work.
-/

namespace New.Data

/-!
## The ratio of twisted to untwisted Hecke L-values of a pair

`New.AutChar.L S` omits the Euler factors at `S` and its conjugate. The inverse in the denominator
does not change the L-value (`New.Data.CriticalPair.L_inv`).
-/

section LValueRatio

variable {P : Parameters} {D : Data P}

/-- For a pair `p = (ν, z)`, a tame character `ϑ` and a sign `s` (by default `1`), the ratio
`|L(z, (ν ϑ^s)⁻¹)| / |L(z, ν⁻¹)|`, as a complex number. Both L-functions omit the Euler factors at
the chosen places and their conjugates. The numerator also omits those at the places `Q` of `ϑ` and
their conjugates. -/
noncomputable def CriticalPair.ratio (p : D.CriticalPair) (ϑ : D.TameChar) (s : ℤˣ := 1) : ℂ :=
  (‖(p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z‖ /
    ‖p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} p.z‖ : ℂ)

end LValueRatio

/-!
## Lifts, ramified pairs, main pairs and regular families

Valuations at `ι : ℂ ≃ ℚ̄_ℓ` are written as norms: `v_ι (y) ≥ -β_ℓ` reads `‖ι y‖ ≤ exp β` with
`β = β_ℓ log ℓ`.
-/

section FitTwists

open _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Selmer

variable {P : Parameters} (D : Data P)

/-- An index type with `20 + (2 z - 20)` elements, so `2 z` for `z ≥ 10`: the basis of the
definite space `E ^ (2 z)` to which the character of a main pair is lifted, split into four blocks
of ranks `12`, `4`, `4` and `2 z - 20`. -/
abbrev RankOneIndex (z : ℕ) : Type := (Fin 12 ⊕ Fin 4 ⊕ Fin 4) ⊕ Fin (2 * z - 20)

/-- The theta lift `New.Data.singleLift` for the tame character `ϑ` and index `j`, restricted to the
good forms. It takes forms on the hermitian space `W_j = D.spaceW j` of rank `D.r` to forms on the
definite space `V` of rank `D.r + D.t`; `D.descentPair ϑ j` is the datum of this lift. The good
forms are the forms fixed by the principal congruence subgroup at the chosen places that lie in the
image of `D.e₀`, an idempotent of the group algebra of the product of the groups `GL_r (k_w)` over
the residue fields `k_w` of the chosen places. -/
noncomputable abbrev goodLift (ϑ : D.TameChar) (j : ℕ) :
    D.goodForms (D.spaceW j) →ₗ[ℂ] (D.descentPair ϑ j).FormV :=
  D.singleLift ϑ j ∘ₗ (D.goodForms (D.spaceW j)).subtype

/-- A pair `p = (ν, z)` is ramified if the tame part `ψ` of `ν`, a character `ψ_w` of the residue
field at each finite place `w` of `E`, is nontrivial exactly at the chosen places, those dividing
the integer `D.piM` of norm `p₀ p₁` of the imaginary quadratic field `K`. -/
def CriticalPair.IsRamified {D : Data P} (p : D.CriticalPair) : Prop :=
  ∀ w : FinPlace D.E, p.tamePart w ≠ 1 ↔ D.IsChosen w

/-- The pair `p = (ν, z)`, with `ν` of weight `-c`, is a main pair for `j`: the type
`RankOneIndex z` has `2 z` elements and `2 ≤ z` (`HasLiftRank`), `m < z ≤ r`, `1 ≤ j ≤ m`, the tame
part of `ν` is `D.chiMLocal ^ j`, and `w_j + r - t ≤ c ≤ w_j` at every infinite place. Here
`m = D.m` is the number of lifts, `r = D.r` the rank of the spaces `W_j` and `t = D.t = 5 r`;
`D.chiMLocal` is the fixed family of residue characters that is trivial off the chosen places, and
`w_j = D.liftWeight j` is minus the weight of the character of the `j`-th lift. -/
structure CriticalPair.IsMainPair {D : Data P} (p : D.CriticalPair) (j : ℕ) : Prop where
  /-- The type `RankOneIndex z` has `2 z` elements, and `2 ≤ z`. -/
  hasLiftRank : p.HasLiftRank (RankOneIndex p.z)
  /-- The point satisfies `m < z ≤ r`. -/
  z_mem : p.z ∈ Ioc D.m D.r
  /-- The index satisfies `1 ≤ j ≤ m`. -/
  j_mem : j ∈ D.LiftIndex
  /-- The tame part of `ν` is `ω ^ j`, with `ω = D.chiMLocal`. -/
  tamePart_eq : p.tamePart = D.chiMLocal ^ (j : ℤ)
  /-- The upper bound `c ≤ w_j` at each infinite place. -/
  negWeight_le (v : D.Φ) : p.negWeight v ≤ D.liftWeight j v
  /-- The lower bound `w_j + r - t ≤ c` at each infinite place, written without subtraction. -/
  le_negWeight (v : D.Φ) : D.liftWeight j v + D.r ≤ p.negWeight v + D.t

open scoped _root_.Classical in
/-- Let `Z` be the space of lifts from `W_j` for the twist `ϑ`, the range of `D.goodLift ϑ j` in the
forms on the space `V` of the lift datum `D.descentPair ϑ j`, and let `pr` be the orthogonal
projection to `Z`. Some operator `Λ` on `Z`, with `log |ι (det Λ)| ≥ -(dim Z) r β` for `r = D.r`,
makes `Λ (pr y)` integral at `ι` for every form `y` that is integral at `ι` and orthogonal to the
false lifts. A form is integral (`integralForms`) if all its values lie in the unit ball of the
`ℓ`-adic gauge at `ι`. The false lifts (`IsOrthogonalToFalseLifts`) are the forms orthogonal to `Z`,
in the image of the idempotent `D.e₀`, that are killed by the Hecke polynomial at its test value at
some split place off the level. -/
def ClearsProjection {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (ϑ : D.Twist) (j : ℕ)
    (β : ℝ) : Prop :=
  ∃ Λ : Module.End ℂ (D.goodLift ϑ j).range,
    Real.exp (-(Module.finrank ℂ (D.goodLift ϑ j).range * (D.r * β))) ≤ ‖ι Λ.det‖ ∧
    ∀ y ∈ LevelPlaces.LevelForm.integralForms ⟨(algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp ι.toRingHom⟩,
      (D.descentPair ϑ j).IsOrthogonalToFalseLifts D.e₀ (D.goodLift ϑ j).rangeᗮ y →
        (Λ ((D.goodLift ϑ j).range.orthogonalProjectionOnto y) : (D.descentPair ϑ j).FormV) ∈
          LevelPlaces.LevelForm.integralForms ⟨(algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp ι.toRingHom⟩

end FitTwists

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.HeckeValues.AlgebraicPartIntegrality
attribute [-instance] _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.LValueData end GRHReadable.New.LValueData
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The lift of a character: denominators, and one group ring element for all twists

Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `ϑ` be a tame character with set of places
(modulus) `Q`, and let `New.Data.CriticalPair.trivialLift` be the lift of `ν ϑ`, a normalised theta
lift from `U(1)` to `U(2 z)`. The number `New.Data.CriticalPair.integralAlgebraicPart` is an integer
multiple of its normalised squared norm `New.Data.CriticalPair.algPart`.

* `New.Data.CriticalPair.trivialLift_apply`: the lift as a finite sum of values of the kernel
  `New.Data.CriticalPair.pointKernel`.
* `New.Data.CriticalPair.weylGauge_denomBound_smul_pointKernel_le_one`:
  `New.Data.CriticalPair.denomBound` times each kernel value is integral at primes prime to the norm
  of `Q`, in terms of the gauge `New.weylGauge`.
* `New.Data.CriticalPair.denomBound_smul_trivialLift_mem_integralForms`,
  `New.Data.CriticalPair.integralAlgebraicPart_mem_integralAway`: so
  `New.Data.CriticalPair.denomBound` times the lift is an integral form away from `Q`, and
  `New.Data.CriticalPair.integralAlgebraicPart` is an integral number away from `Q`.
* `New.Data.CriticalPair.norm_sq_trivialLift_eq_sum`: the squared norm of the lift as a double sum
  of values of the tame character times pairings `New.Data.CriticalPair.kernelPairing` that depend
  on `Q` only.
* `New.Data.TameChar.IsIntegralMeasure`: functions of `ϑ` given, on the tame characters with set
  `Q`, by one element of the group ring of `U(1)(𝔸)` that is integral away from `Q`.
* `New.Data.CriticalPair.isIntegralMeasure_integralAlgebraicPart`: the multiple
  `New.Data.CriticalPair.integralAlgebraicPart` is such a function.

Notions from other files:
* `New.Data.TameChar`: a character of `U(1)(𝔸)` of weight 0 with tame part supported on a finite set
  `Q` of places of norm prime to `D.M * D.N`, `Q` disjoint from its conjugate.
* `New.Data.CriticalPair`: a critical pair, that is, an integer `1 ≤ z ≤ t` and a character `ν` of
  `U(1)(𝔸)` of weight `-c`, with `z ≤ c(v) ≤ 4b` and tame part supported on the chosen places.
* `New.Data.CriticalPair.HasLiftRank`: the index set `n` has `2 z` elements and `z ≥ 2`, for the
  pair `p = (ν, z)`.

## Relation to the literature

This file proves, for this data, versions of known results: integral group-ring elements that
interpolate twisted values of Hecke L-functions (see `New.Congruences.Selmer.ClassSums`), which are
squared norms of theta lifts from U(1) (see `Lib.SiegelWeil.RallisInner.SharpData`). Here only the
side of the squared norms is treated.
-/

noncomputable section

namespace New.Data

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.LValueData _root_.GRHReadable.New.LevelPlaces _root_.GRHReadable.New.Parameters _root_.Complex _root_.GRHReadable.Circle _root_.Circle _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Rows

variable {P : Parameters} {D : Data P} {p : CriticalPair (P := P) D} {n : Type} [Fintype n]
  [DecidableEq n] (H : p.HasLiftRank n) (ϑ : D.TameChar)

/-- `F` is an integral measure at the modulus `Q` of `ϑ`, that is, evaluation on a group ring
element that is integral away from `Q`: there are finitely many points `u a` of `U(1)(𝔸)` and
complex numbers `c a` such that (a) `‖j (c a)‖ ≤ 1` for every prime `l` prime to the norms of the
places in `Q` and every ring map `j : ℂ →+* ℂ_[l]`, and (b) `F ϑ' = ∑ a, c a * ϑ' (u a)` for all
tame `ϑ'` of modulus `Q`. -/
def TameChar.IsIntegralMeasure (F : D.TameChar → ℂ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (u : α → unitary (𝔸 D.E)) (c : α → ℂ),
    -- (a) the coefficients are integral at every prime that does not divide the norm `ϑ.normQ`
    (∀ a : α, c a ∈ Seesaw.integralAway ϑ.normQ) ∧
    -- (b) on characters of the same modulus, `F` is evaluation on `∑ a, c a [u a]`
    ∀ ϑ' : D.TameChar, ϑ'.Q = ϑ.Q → F ϑ' = ∑ a : α, c a * ϑ'.toAutChar.1 (u a)

namespace CriticalPair

/-- For a critical pair `p = (ν, z)`, a bound `D.t ≤ exp l` on the number `D.t`, which bounds `z`,
is also the bound `z ≤ exp l`. -/
instance instHasLogUpperCastRealZOfT {l : ℝ} [D.HasLogUpper D.t l] : D.HasLogUpper p.z l := D.hasLogUpper_of_le p.z_mem.2

/-! ### The lift as a sum of kernel values, and its integrality -/

/-- The point datum of the pair `p` at the modulus `Q` of `ϑ`, a Schwartz function on the finite
adelic points of `Hom(E, E^n)`. It is the vacuum off the chosen places (the places of the two level
primes of `D`) and the places of `Q`; at these places it is the indicator `identityBlockIndicator`,
taken modulo `levelModulus 1` (the product of all of them), of the columns that reduce to one fixed
basis vector at the chosen places and have the entry `1` in that position at the places of `Q`. The
factor `P.vacuumScale D.towerExp ^ card n` makes the vacuum integral; here `lValueData H ϑ` is the
lift data of `p` twisted by `ϑ`. -/
def pointDatum : ((stdSpace D.E Unit).hom (stdSpace D.E n)).finitePart :=
  P.vacuumScale D.towerExp ^ Fintype.card (n × Unit) •
    vacuumDatum (stdSpace D.E Unit) (stdSpace D.E n) ((lValueData H ϑ).descentPair.levelModulus 1)
      (lValueData H ϑ).descentPair.identityBlockIndicator

/-- The kernel of the pair `p` twisted by `ϑ`: for finite points `g` of `U(1)` and `h` of `U(2 z)`,
the vector of derivatives at zero (jet) of the theta function of `pointDatum H ϑ` at `(g, h)`, in
the weight `κ` of the lift, with one coordinate for each index in the basis `WeylIndexFamily` of
that weight. The variables are scaled by `star D.piMBar * P.jetScale D.towerExp`: the period scale
of the Taylor series at the exponent `D.towerExp` that picks the field `D.E` in its tower, times the
conjugate of `D.piMBar`, an integer of `P.K` of norm the product of the two level primes. -/
abbrev pointKernel :
    Gf D.E Unit → Gf D.E n → WeylIndexFamily (fun _ ↦ n) (lValueData H ϑ).descentPair.columnCount →
      ℂ :=
  (lValueData H ϑ).kernelValue (star ↑D.piMBar * P.jetScale D.towerExp) (pointDatum H ϑ)

/-! ### One group ring element for all twists -/

/-- The index set of the sum in `trivialLift_apply`: pairs of a class of `U(1)` at the principal
level at the chosen places and a family of units of the residue fields at the modulus of `ϑ`. -/
abbrev TrivialLiftIndex : Type :=
  StdClasses (n := Unit) D.chosenLevel × TwistGL (D.levelPlaces ϑ) Unit

/-- The finite point of `U(1)` attached to an index: the representative of the class times
`twistResidueLift` of the family of units, a lift of the inverse family. -/
abbrev liftPoint (a : TrivialLiftIndex ϑ) : Gf D.E Unit :=
  a.1.out * (D.levelPlaces ϑ).twistResidueLift a.2

/-- The class sum over `U(2 z)`, at the level of the lift, of the Gram pairing of the values at
`liftPoint ϑ b` and `liftPoint ϑ a` of the kernel of the trivial character of modulus `ϑ.Q`. A
single term of the lift need not have this level; the sum is taken at fixed representatives of the
classes. -/
def kernelPairing (a b : TrivialLiftIndex ϑ) : ℂ :=
  classSum stdRatPoints (lValueData H ϑ).descentPair.levelGroup fun k : Gf D.E n ↦
    gramForm (pointKernel H (ϑ.pow 0) (liftPoint ϑ b) k) (pointKernel H (ϑ.pow 0) (liftPoint ϑ a) k)

end CriticalPair

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.HeckeValues.TwistedRatio
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The algebraic part as a Hecke L-value, and products of L-values of twists

Let `p = (ν, z)` be a critical pair and `ϑ` a tame character of modulus `Q`. For the statements on
`algPart` and `integralAlgebraicPart` assume `z ≥ 2` and fix an index set with `2 z` elements
(`New.Data.CriticalPair.HasLiftRank`). The number `New.Data.CriticalPair.algPart` is the normalised
squared norm of the lift `New.Data.CriticalPair.trivialLift` of `ν ϑ`. It is positive and equals a
constant independent of `ϑ` times an `L`-value of `ν ϑ`, so the ratio of the absolute values of the
twisted and untwisted `L`-values, which is nonzero, is a ratio of values of `algPart`.

## Main definitions and results

* `New.Data.CriticalPair.algPart_pos`, `New.Data.CriticalPair.exists_ne_zero_algPart_eq_mul_L`: the
  number `New.Data.CriticalPair.algPart` is positive, and it is a nonzero constant independent of
  `ϑ` times an `L`-value of `ν ϑ`. `New.Data.CriticalPair.exists_algPart_eq_mul_L` states the value
  with the positivity.
* `New.Data.CriticalPair.ratio_eq_algPart_div`: the ratio `New.Data.CriticalPair.ratio` of the
  absolute values of twisted and untwisted `L`-values is a ratio of values of `algPart`.
* `New.Data.CriticalPair.exists_integralAlgebraicPart_eq_mul_L`,
  `New.Data.CriticalPair.ratio_eq_integralAlgebraicPart_div`: the same value and ratio for the
  multiple `New.Data.CriticalPair.integralAlgebraicPart`, with the `L`-value of `(ν ϑ)⁻¹`.
* `New.Data.CriticalPair.exists_ofAlgForm_trivialLift_eq_smul_lift`,
  `New.Data.CriticalPair.formAction_trivialLift`: the lift is a nonzero multiple of the theta lift
  of the constant function `1`, and the finite group of rank one at the chosen places fixes it.
* `New.Data.CriticalPair.lValueProd_eq_mul_prod_ratio_sq`: the product `New.Exchange.lValueProd` of
  squared L-values for the twist is the untwisted one times a power of the norm of `Q` and the
  squared ratios at `1, …, p.z`.

Notions from other files:
* `New.Data.CriticalPair`: a critical pair `p = (ν, z)`, of an integer `1 ≤ z ≤ D.t` and a character
  `ν` of U(1)(𝔸) of weight `-c` with `z ≤ c ≤ 4 D.b`, whose tame part is supported on the chosen
  places (`New.Data.IsChosen`).
* `New.Data.TameChar`: a character `ϑ` of U(1)(𝔸) of weight 0 with tame part supported on a finite
  set `Q` of places; `ϑ.normQ` is the product `N(Q)` of the norms of the places of `Q`.
* `New.AutChar.L`: `ν.L S` is the `L`-function of `x ↦ ν (x / x̄)` without the Euler factors at `S`
  and at the conjugates of the places of `S`, as an Euler product at real points `s > 1` and as
  its limit from the right at `s = 1`.
* `New.Data.CriticalPair.lValueData`: the data (`New.LValueData`) of the theta lift from U(1) to the
  definite `U(2 z)` for the character `ν ϑ`.
* `New.Data.CriticalPair.trivialLift`: the lift of `ν ϑ`, a nonzero multiple of the unscaled lift
  `New.LValueData.trivialLift`, which is the sum of the theta kernels over the classes of U(1).
* `New.Data.CriticalPair.algPart`: the number `‖φ‖ ^ 2 / N(Q) ^ (2 z - 1)`, where `φ` is the lift of
  `ν ϑ`; `integralAlgebraicPart` is a multiple of it by a natural number that does not depend on
  `ϑ`.

## Relation to the literature

Known; see `Lib.SiegelWeil.RallisInner.SharpData` for sources.
-/

/-!
## The algebraic part as a multiple of a Hecke L-value

Fix an index set `n` with `2 z` elements, where `z ≥ 2` (`New.Data.CriticalPair.HasLiftRank`).
`TameChar.one` is the trivial character, with `Q = ∅`.
-/

/-!
## Products of squared L-values of a twist

The section opens with `New.Data.IsRegularFamily.heightLe_of_eq_zpow_mul`: for a family of twists
with `IsRegularFamily`, a bound on the height of a family of numbers survives multiplication by
powers of the norms of the moduli, such as the power in
`New.Data.CriticalPair.lValueProd_eq_mul_prod_ratio_sq`.
-/

namespace New.Data

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Exchange

variable {P : Parameters} {D : Data P}

/-- The pair with the same character as `p` and the point `max 1 (min z p.z)`; for `1 ≤ z ≤ p.z`
this is `z`. Clamping makes the definition total. -/
def CriticalPair.lowerPoint (p : D.CriticalPair) (z : ℕ) : CriticalPair D :=
  { p with
    z := 1 ⊔ z ⊓ p.z
    z_mem :=
      ⟨le_sup_left,
        sup_le (p.z_mem.left.trans p.z_mem.right) (inf_le_right.trans p.z_mem.right)⟩
    le_negWeight := fun v ↦ sup_le (p.z_mem.left.trans (p.le_negWeight v))
      (inf_le_right.trans (p.le_negWeight v)) }

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.ClassSums
attribute [-instance] _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.AutChar.HasWeight end GRHReadable.New.AutChar.HasWeight
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.HeckeChar end GRHReadable.New.HeckeChar
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# L-values of a pair as integral measures, and avatars of tame characters

For a pair `p` (`New.Data.CriticalPair`: a character `ν` of U(1) and a point `z`) ramified at the
chosen places, ratios of the values `L(z, (ν ϑ)⁻¹)`, as `ϑ` runs over tame characters
(`New.Data.TameChar`), are interpolated over `ℂ` by integral measures. The `ℓ`-adic form is in
`New.Congruences.Selmer.LValueSystems`.

* `New.Data.CriticalPair.exists_isTwistMeasure`: a function `F` of `ϑ` that is an integral measure
  at every modulus (`New.Data.TameChar.IsIntegralMeasure`) and gives a power of the ratio of
  `L`-values `New.Data.CriticalPair.ratio` on twists (`New.Data.CriticalPair.IsTwistMeasure`); the
  cases `z ≥ 2` and `z = 1` are `New.Data.CriticalPair.isTwistMeasure_integralAlgebraicPart` and
  `New.Data.CriticalPair.exists_isTwistMeasure_of_z_eq_one`.
* `New.Selmer.exists_tameChar_invAvatar_eq`: an anticyclotomic Galois character of auxiliary
  modulus that is trivial above `ℓ` is the `ℓ`-adic avatar of the inverse of a tame character
  (`New.Data.TameChar.invAvatar`).

Notions from other files:
* `New.IsAuxiliary S I`: The places of `I` have prime norm, neither they nor their conjugates lie in
  the set `S` of places, and their conjugates lie outside `I`.
* `New.Data.CriticalPair`: A character `p.character` of U(1) of weight `-p.negWeight` with tame part
  `p.tamePart`, and an integer `p.z` with `1 ≤ z ≤ c` at every infinite place.
* `New.Data.TameChar`: A character of U(1) of weight 0, with modulus a finite set `Q` of places and
  tame part `ψ` supported on `Q`; `New.Data.Twist` is the type of those that are twists of `D`.
* `New.Data.IsChosen`: The places dividing a fixed element `D.piM` of `E`; they carry the
  tame part of a pair.
* `New.Data.CriticalPair.ratio`: The absolute value of `L(z, (ν ϑ)⁻¹) / L(z, ν⁻¹)`, without the
  Euler factors at the chosen places, in the numerator also at the modulus of `ϑ`, and their
  conjugates.
* `New.Data.CriticalPair.IsRamified`: The tame part of the pair is nontrivial exactly at the chosen
  places.

## Relation to the literature
Known result: Integral group-ring elements interpolating twisted Hecke L-values, with norm
relations. The form proved here concerns tame anticyclotomic twists of a fixed modulus, and the
elements are integral at every prime away from it at once. At integers from 2 on, the element is the
squared norm of a theta lift from U(1); at 1 it is a theta period on U(2) times its conjugate and
gives the squared value. Adding a place multiplies the element by Euler factors. Source: N. Katz,
p-adic L-functions for CM fields, Invent. Math. 49 (1978); construction as theta elements:
Bertolini, Darmon, Invent. Math. 126 (1996), adelic form Chida, Hsieh, J. reine angew. Math. 741
(2018); Euler factor: Tamagawa, Ann. of Math. 77 (1963).
-/

open _root_.GRHReadable.New _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.New.Rows _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.HeckeChar _root_.GRHReadable.New.Data _root_.GRHReadable.New.AlgHeckeChar _root_.GRHReadable.New.AutChar _root_.GRHReadable.New.AutChar.HasWeight _root_.Unitary

namespace New.Data.CriticalPair

variable {P : Parameters} {D : Data P}

open scoped _root_.Classical in
/-- The properties of a family `F` of values, one for each tame character, by which it interpolates
ratios of twisted and untwisted `L`-values (`p.ratio`). The set `I` holds the exponents of the
inverse Euler factors that a new place in the modulus contributes. At a twist the ratio occurs to
the power `m + 1`, times the `m`-th power of the norm of the modulus. -/
structure IsTwistMeasure (p : D.CriticalPair) (I : Finset ℕ) (m : ℕ) (F : D.TameChar → ℂ) :
  Prop where
  /-- The value at the trivial character is not zero. -/
  apply_one_ne_zero : F TameChar.one ≠ 0
  /-- At each modulus, `F` is evaluation on one combination of points whose coefficients are
  integral at every prime that does not divide the norm of the modulus. -/
  isIntegralMeasure : ∀ ϑ : D.TameChar, ϑ.IsIntegralMeasure F
  /-- Adding a place `v` to the modulus multiplies `F` by the inverse Euler factors at `v` with
  the exponents in `I`. -/
  apply_insert : ∀ (ϑ ϑ' : D.TameChar) (v : FinPlace D.E), v ∉ ϑ.Q → ϑ'.Q = insert v ϑ.Q →
    ϑ'.toAutChar = ϑ.toAutChar → ϑ'.tamePart = ϑ.tamePart →
    F ϑ' = F ϑ * ∏ l ∈ I, ∏ ε : ℤˣ,
      (1 - (p.character * ϑ.toAutChar).baseChange.atUniformizer v ^ ε.val / v.q ^ l)
  /-- At a twist, `F` is its value at the trivial character times the `m`-th power of the norm of
  the modulus and the `(m + 1)`-th power of the ratio. -/
  apply_twist : ∀ ϑ : D.Twist, F ϑ = F TameChar.one * (ϑ.normQ ^ m * p.ratio ϑ ^ (m + 1))

end New.Data.CriticalPair

namespace New.Selmer

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]

/-- If `I` is an auxiliary set of places avoiding `badPlaces D ℓ`, the places dividing `ℓ M N` (with
`M = D.M` and `N = D.N` the level), then the product of the norms of the places of `I` is prime to
`ℓ` and to `M N`. -/
lemma coprime_prod_q_of_isAuxiliary {I : Finset (FinPlace D.E)}
    (hI : IsAuxiliary (badPlaces D ℓ) I) :
    ℓ.Coprime (∏ w ∈ I, w.q) ∧ (D.M * D.N).Coprime (∏ w ∈ I, w.q) := by
  -- If the prime `w.q` divided `ℓ * (D.M * D.N)`, then `w`, which contains `w.q`, would lie in
  -- `badPlaces D ℓ`.
  have h_coprime : ∀ w ∈ I, w.q.Coprime (ℓ * (D.M * D.N)) := by
    intro w hw
    obtain ⟨h_notMem, h_prime, -⟩ := hI w hw
    refine h_prime.coprime_iff_not_dvd.2 fun h_dvd ↦ h_notMem ?_
    simpa [badPlaces] using w.asIdeal.mem_of_dvd h_dvd.natCast w.asIdeal.absNorm_mem
  exact Nat.coprime_mul_iff_left.1 (Nat.Coprime.prod_left h_coprime).symm

/-- The tame character of modulus `I` given by a member `χ = (μ, ψ)` of `tameChars I`, that is, a
character `μ` of U(1)(𝔸) of weight `0` whose tame part `ψ` is trivial outside `I`; here `I` is an
auxiliary set avoiding `badPlaces D ℓ`, the places dividing `ℓ`, `D.M` or `D.N`. -/
@[simp]
noncomputable def tameCharOfAuxiliary (I : Finset (FinPlace D.E))
    (hI : IsAuxiliary (badPlaces D ℓ) I) (χ : tameChars I) :
    D.TameChar where
  toAutChar := χ.1.1
  Q := I
  tamePart := χ.1.2
  hasWeight := χ.2.1
  tamePart_eq_one := χ.2.2
  star_notMem := by grind
  coprime := (coprime_prod_q_of_isAuxiliary hI).2

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.LValueSystems
attribute [-instance] _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.AutChar.HasWeight end GRHReadable.New.AutChar.HasWeight
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.HeckeChar end GRHReadable.New.HeckeChar
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Stickelberger systems of the L-values

The integral measure of a ramified pair is mapped to the group rings of the class groups `Cl_Q`. Its
Euler factors give the norm relation, and its values at twists give the ratios of `L`-values. In
this file `ϑ` is the character of the system, `τ` a tame character and `ξ` a twist.

* `New.Data.CriticalPair.stickelbergerChar`: the character `ϑ` of the system.
* `New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq`: the system of a ramified pair and a
  sign.

Notions from other files:
* `New.Selmer.StickelbergerSystem`: elements `Θ_Q` of the group rings of the class groups `Cl_Q`
  with a norm relation. Its number `β` is `v(1(Θ_∅)) + ∑_e 2 v(ϑ(g) - 1)`, over the exponents `e`,
  where `g` is the Galois element of the system and `v` is `ellVal`, the `ℓ`-adic valuation
  truncated below at `0`.
* `badPlaces D ℓ`: for the data `D` (a number field `E` and primes `p₀`, `p₁`, `N`), the finite
  set of places of `E` dividing `ℓ p₀ p₁ N`. A modulus is auxiliary if its places have prime norm
  and it is disjoint from this set, from the conjugate of this set and from its own conjugate.
* `New.Data.CriticalPair.ratio`: the ratio |L(z, (ντ^δ)⁻¹)| / |L(z, ν⁻¹)| for a tame character τ and
  a sign δ. Both L-functions omit the Euler factors at the chosen places and their conjugates; the
  numerator also omits those at the places of the modulus of τ and their conjugates.
* `New.IsFromU1`: a Galois character `ψ` is a character for `Q` if `ψ(Art x) = η(x / x̄)` for an
  idele class character `η` of modulus `Q` that is trivial at the places over `ℓ`.
* `New.Data.CriticalPair.IsTwistMeasure`: values, one for each tame character, that are an integral
  measure, take Euler factors when a place is added and give powers of the ratio at twists.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` for related work.
-/

open _root_.GRHReadable.New _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.HeckeChar _root_.GRHReadable.New.Data _root_.GRHReadable.New.AlgHeckeChar _root_.GRHReadable.New.AutChar _root_.GRHReadable.New.AutChar.HasWeight _root_.Unitary
open scoped _root_.NumberField

namespace New.Selmer

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]

/-- A pair `p = (ν, z)` consists of a character `ν` of `U(1)(𝔸)` and an integer `z`. For such a pair
and a sign `δ` this is `ϑ`: the `ℓ`-adic Galois character (avatar) that class field theory attaches
to the algebraic Hecke character of `E` given by the base change of `ν ^ (-δ)`. -/
noncomputable def _root_.GRHReadable.New.Data.CriticalPair.stickelbergerChar (p : D.CriticalPair) (δ : ℤˣ) :
    AbsGal D →* (PadicAlgCl ℓ)ˣ :=
  ((p.hasWeight.zpow (-δ : ℤˣ)).toAlgebraic 0 0).avatar

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.PathData
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Space end GRHReadable.New.Space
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

variable {P : Parameters} {D : Data P} (ϑ : D.MFoldTwist)

/-- `D.natB` is nonzero. -/
instance instNeZeroNatB : NeZero D.natB := .of_pos D.nat_le_of_hasLogBound

/-- The modulus `ϖ^{natB} Q` of the twist `ϑ`: the product of the chosen places to the power
`D.natB`, times the product of the places of `ϑ`. -/
abbrev gridModulus : Modulus D.E := D.twistModulus ϑ D.natB

/-- The twist whose places divide `New.Data.triangleModulus`: `ϑ` in the grid `false`, the trivial
twist in the grid `true`. -/
abbrev triangleTwist (ϑ : D.MFoldTwist) : Bool → D.MFoldTwist
  | false => ϑ
  | true => 1

variable (D) in
/-- The exponent of the chosen places in `New.Data.triangleModulus`: `1` in the grid `false`,
`D.natB` in the grid `true`. -/
abbrev triangleExponent : Bool → ℕ
  | false => 1
  | true => D.natB

/-- The modulus at the nodes `(0, b)` of grid `z` (the triangle of that grid), used for the
transposed lifts `New.Data.pointTransposedLift` between them: `𝔪₀ = ϖ Q`, with `Q` the product of
the places of `ϑ`, if `z` is false, and `𝔟 = ϖ ^ D.natB` if `z` is true. Here `ϖ = D.piM`. -/
abbrev triangleModulus (z : Bool) (ϑ : D.MFoldTwist) : Modulus D.E :=
  D.twistModulus (triangleTwist ϑ z) (D.triangleExponent z)

/-- Let `ϑ` be an `m`-fold twist, `Q` the product of its places, `ϖ = D.piM` the generator of the
product of the chosen places, and `b = D.natB ≥ 1`. The triangle modulus of grid `z`, which is
`ϖ Q` for `z = false` (grid `Y`) and `ϖ ^ b` for `z = true` (grid `Ỹ`), divides the grid modulus
`ϖ ^ b Q`; this is stated as an inclusion of ideals. -/
lemma gridModulus_ideal_le_triangleModulus_ideal (ϑ : D.MFoldTwist) (z : Bool) :
    (gridModulus ϑ).ideal ≤ (triangleModulus z ϑ).ideal := by
  let M : Ideal (NumberField.RingOfIntegers D.E) :=
    ∏ i : (k : Fin 2) × D.ChosenPlace k, (D.chosenPlace i).asIdeal
  let Q : Ideal (NumberField.RingOfIntegers D.E) := ∏ w : ϑ.Q, w.val.asIdeal
  cases z with
  | false =>
    change M ^ D.natB * Q ≤ M ^ 1 * Q
    exact mul_mono_left (pow_le_pow_right NeZero.one_le)
  | true =>
    -- the trivial twist has no places, so its factor is the empty product `1`
    change M ^ D.natB * Q ≤ M ^ D.natB * 1
    rw [mul_one]
    exact Ideal.mul_le_left

/-- Reduction from the residue ring of `New.Data.gridModulus` = ϖ^b Q to that of
`New.Data.triangleModulus`, which is ϖQ for z false and ϖ^b for z true, with b = `D.natB`. -/
abbrev reduceToTriangle (z : Bool) :
    NumberField.RingOfIntegers D.E ⧸ (gridModulus ϑ).ideal →+*
      NumberField.RingOfIntegers D.E ⧸ (triangleModulus z ϑ).ideal :=
  factor (gridModulus_ideal_le_triangleModulus_ideal ϑ z)

end GridModuli

/-!
## Spaces, characters, levels and moves of the two grids

The node `(false, a, b)` is `Y^a_b`, the node `(true, a, b)` is `Ỹ^b_a`, and `Y^0_j` is the space
`Y_j`. Throughout, `ϖ` generates the product of the chosen places, `𝔟 = ϖ ^ D.natB`, and Q is the
product of the places of the twist ϑ.
-/

section GridDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Space

variable {P : Parameters} {D : Data P} (ϑ : D.MFoldTwist) {z : Bool} {i j a b : ℕ} (c : Bool)
  (l : ℕ) (n : Type) [Fintype n]

/-! ### Spaces, types, characters and levels -/

/-- The hermitian spaces at the nodes `(z, i, j)` with offset `o`: the triangles are `i = 0` and the
grids `o = 0`. For `o = 0` they are `Y_j` along the first column of grid `Y` and `Y₀` plus a line
at the corner of grid `Ỹ`. At `i = j = 0` offset `o` multiplies the space by `(-1) ^ o`. All other
spaces are orthogonal sums of lines with the signs `gridSigns`. -/
def gridSpace : ∀ (o : ℕ) (z : Bool) (i j : ℕ), Space D.E (D.GridIndex z i j) (D.gridSigns z o i j)
  | 0, true, 0, 0 =>
    ((D.spaceY 0).sum (signedSpace D.E 1)).reindex (Equiv.refl (D.Y 0 ⊕ Unit))
      D.gridSigns_true_zero.symm
  | 0, false, 0, j => D.spaceY j
  | o + 1, z, 0, 0 => (gridSpace o z 0 0).neg
  | o, z, i, j => signedSpace D.E (D.gridSigns z o i j)

/-- The pair of kernels of the types at a node: at `false` that of the parameter `gridParam` and at
`true` that of its negative. -/
def gridKernel (z : Bool) (i j : ℕ) : Bool → GInf D.E (D.gridSigns z 0 i j) → ℂ :=
  kernelPair (D.gridParam z 0 i j) (D.gridSigns z 0 i j)

/-- The forms of the kernel `gridKernel` at `true` at a node, that is of the parameter `-gridParam`:
conjugate forms in grid `Y`, and forms in grid `Ỹ`, whose `gridParam` carries the opposite sign. -/
abbrev GridForm (z : Bool) (a b : ℕ) : Type := (D.gridSpace 0 z a b).Form (D.gridKernel z a b true)

/-- The tame part of `gridChar`: that of `liftChar` with the twist `ϑ ^ (l + 1)` if `c`, and with
the trivial twist otherwise. -/
abbrev gridTamePart : ∀ w : New.FinPlace D.E, MulChar (ResField w) ℂ :=
  D.liftTamePart (bif c then ϑ.pow (l + 1) else .one) (l + 1)

/-- The nodes of the two grids: `(false, i, j)` is the space `Y^i_j` of grid `Y`, and
`(true, i, j)` is the space `Ỹ^j_i` of grid `Ỹ`. -/
abbrev GridNode : Type := Bool × ℕ × ℕ

/-- The index set of a node. -/
abbrev NodeIndex (p : GridNode) : Type := D.GridIndex p.1 p.2.1 p.2.2

/-- The level at node p, a subgroup of GL over the residue ring of 𝔪 = 𝔟Q: trivial at the nodes
(false, 0, b), that is at Y_b = Y^{0}_{b}, and the kernel of reduction modulo 𝔟 elsewhere. -/
def nodeLevel (p : GridNode) :
    Subgroup (GL (NodeIndex (P := P) (D := D) p)
      (NumberField.RingOfIntegers D.E ⧸ (gridModulus ϑ).ideal)) :=
  if !p.1 ∧ p.2.1 = 0 then
    ⊥
  else
    (GeneralLinearGroup.map (n := D.NodeIndex p) (reduceToTriangle ϑ true)).ker

/-! ### Edges and identifications of spaces -/

/-- At a node with i, j ≤ m the two types with kernels `New.Data.gridKernel` are cuspidal and
complex conjugates of each other. -/
lemma isConjKernelPair_gridKernel (h_le : i ≤ D.m ∧ j ≤ D.m) :
    IsConjKernelPair (D.gridKernel z i j) := by
  refine isConjKernelPair_kernelPair (d := false) fun τ ↦ (D.hasGap_gridParam τ z 0 i j).mono ?_
  -- the parameter has gap `D.gap`, and the rank is at most `2 * D.n D.m`
  grw [gapThreshold, D.card_gridIndex_le h_le.1 h_le.2]
  simpa using D.nat_le_of_hasLogBound

/-- For j ≤ m, the space Ỹ^{j}_{j} equals the orthogonal sum of Y^{j}_{j} and the standard line of
sign (−1)^j, with the basis relabelled by the bijection `New.Data.gridDiagEquiv`. -/
lemma gridSpace_diag (hj : j ≤ D.m) :
    D.gridSpace 0 true j j =
      ((D.gridSpace 0 false j j).sum (signedSpace D.E fun _ : Unit ↦ (-1) ^ j)).reindex
        (D.gridDiagEquiv j) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm hj) := by
  cases j
  · rfl
  · -- a sum of two diagonal forms is the diagonal form of the combined signs
    refine signedSpace_eq_reindex _ (Units.ext ((fromBlocks_diagonal ..).trans ?_))
    exact congrArg diagonal (funext fun x ↦ by rcases x with _ | _ <;> rfl)

/-! ### Transposed lifts and lifts -/

end GridDefs

end New.Data

/-!
## Path data and periods on the two grids

Tuples of matrices modulo `𝔪` on the edges of a path, path data, the maps on forms along a path,
and periods with the relation `Ψ ∝ Ξ`. The groups of integral points act through their quotients,
the invertible matrices modulo `𝔪`.
-/

namespace New

open _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function

namespace Data

open _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Space

variable {P : Parameters} {D : Data P} (ϑ : D.MFoldTwist)

/-- A matrix modulo `𝔪` for each pair of nodes, where `𝔪` is `New.Data.gridModulus` of the twist
`ϑ`. -/
abbrev EdgeTuple : Type :=
  ∀ e : GridNode × GridNode, Matrix (D.NodeIndex e.2) (D.NodeIndex e.1) (gridModulus ϑ).ResidueRing

/-- An invertible matrix modulo `𝔪` for each node. -/
abbrev NodeFamily : Type := ∀ p : GridNode, GL (D.NodeIndex p) (gridModulus ϑ).ResidueRing

/-- The vertical edges, whose character carries the twist: from `p` to `q` the first index changes
if `p` is in the grid of the `Ỹ`, and stays if it is in that of the `Y`. -/
abbrev IsVerticalEdge (p q : GridNode) : Prop := p.1 ↔ p.2.1 ≠ q.2.1

/-- The character modulo `𝔪` of an edge `e = ((z, a, b), (z', a', b'))`: the character of the tame
part `New.Data.gridTamePart`, with the twist if the edge is vertical, at the index that changes
along the edge (`b` if `a = a'`, else `a`). -/
def edgeChar (e : GridNode × GridNode) : MulChar (gridModulus ϑ).ResidueRing ℂ :=
  (gridModulus ϑ).charOfTamePart
    (gridTamePart ϑ (IsVerticalEdge e.1 e.2) (if e.1.2.1 = e.2.2.1 then e.1.2.2 else e.1.2.1))

variable {ϑ}

variable {w : Finset (GridNode × GridNode)} {S : EdgeTuple ϑ}

/-- The families that must fix a path datum. At the ends `Y^0_m` and `Ỹ^m_0` the element lies in the
level of the node (which is trivial modulo `𝔪` at `Y^0_m`), at `Ỹ^a_a` it is `g ⊕ 1` for the element
`g` at `Y^a_a`, and elsewhere it is free. -/
def IsAdmissibleFamily (g : NodeFamily ϑ) : Prop :=
  (∀ z : Bool, g (z, 0, D.m) ∈ nodeLevel ϑ (z, 0, D.m)) ∧
    ∀ a : ℕ, g (true, a, a) = blockInlGL (D.gridDiagEquiv a) (g (false, a, a))

end Data

open _root_.GRHReadable.New.Data _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Space

variable {P : Parameters} {D : Data P} {ϑ : D.MFoldTwist} {S S' : EdgeTuple ϑ}
  {z : Bool} {a₀ b₀ a b a' b' m : ℕ}

namespace Data

/-- The period of a conjugate form on `Y^j_j` and a form on `Ỹ^j_j` along `U(Y^j_j) → U(Ỹ^j_j)`. The
second form is translated by a real point `g` of `U(Ỹ^j_j)` and, on the added line, by the `j`-th
power of `New.Modulus.flipScalar`, the finite idele `ū / u` with `u` a fixed multiple of the chosen
idele generating `𝔪 = gridModulus ϑ`. -/
@[simp] def diagonalPeriodForm (ϑ : D.MFoldTwist) {j : ℕ} (h : j ≤ D.m)
    (g : GInf D.E (D.gridSigns true 0 j j)) :
    D.GridForm false j j →ₗ[ℂ] D.GridForm true j j →ₗ[ℂ] ℂ :=
  periodPairing (isConjKernelPair_gridKernel ⟨h, h⟩)
    { weightFn := 1
      comparisonMap := ⟨fun x ↦ .reindex (D.gridDiagEquiv j)
        (D.sumElim_gridSigns_comp_gridDiagEquiv_symm h)
        (.sum (x, 1, (gridModulus ϑ).flipScalar ^ j)), by fun_prop⟩
      isModerate := ⟨1, 0, by simp⟩
      -- the space at Ỹ^j_j is the sum with a line (gridSpace_diag), and the line contributes a
      -- constant factor to the height of the orthogonal sum
      height_le := ⟨_, fun _ ↦ gridSpace_diag h ▸ (height_reindex ..).trans_le (height_sum_le ..)⟩ }
    g

end Data

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.EdgePairEvaluation
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Finite zero terms and the evaluation of pairs of edges in the tower of spaces `Y_k`

For a splitting `D` of a hermitian space `V`, the zero term `D.zeroTerm` along its isotropic frame
is split into a real and a finite part, `New.Seesaw.zeroTermFin D`. For spaces presented by
`New.Grading` as a definite part plus a string of basis vectors, the part of grade zero gives
splittings. On `V⁻ ⊕ V''` this leads to a splitting down to `Hom (X', X⁻ ⊕ X'')` and an evaluation
of finite data, and both are equivariant for `New.Seesaw.tripleWeil`. This evaluation is then
applied to the tower `New.Data.spaceY k`, `k ≤ m = 2 ϱ + 2`, two lifts at a time; here `m` and `ϱ`
are the natural numbers `New.Data.m` and `New.Data.ϱ`.

## Main definitions and results

Throughout, a *string* of a grading is the block of basis vectors outside the definite part, and
`DoubleLiftData` records two successive steps `Y → Y' → Y''` where the first step makes the string
one shorter and the second, unless the string is already empty, makes it shorter by one.

* `New.Seesaw.zeroTermFin`: the finite part of the zero term. It obeys the law of the zero term for
  finite points of the parabolic subgroup (`New.Seesaw.zeroTermFin_omega`) and is not zero at the
  vacuum (`New.Seesaw.zeroTermFin_vacElem_ne_zero`).
* `New.Seesaw.GradeZeroPart`, `New.Seesaw.GradeZeroPart.splitting`: the part of grade zero, and the
  splitting it gives.
* `New.Seesaw.DoubleLiftData`: the part of grade zero of `V⁻ ⊕ V''` is `X⁻ ⊕ X''` plus hyperbolic
  planes. `New.Seesaw.middleDoubleLift` (one plane) and `New.Seesaw.lastDoubleLift` (none) are the
  two instances.
* `New.Seesaw.DoubleLiftData.splitting`, `New.Seesaw.DoubleLiftData.finEval`: the splitting down to
  `Hom (X', X⁻ ⊕ X'')` and the evaluation of finite data.
  `New.Seesaw.DoubleLiftData.zeroTerm_splitting_tripleWeil` and
  `New.Seesaw.DoubleLiftData.finEval_arrowProduct_equivariant` show that both are equivariant.
* `New.Data.doubleLiftEvalY`: the evaluation of the pair `Y_{2i} → Y_{2i+1} → Y_{2i+2}`, by
  `New.Seesaw.middleDoubleLift` for `i < ϱ` and `New.Seesaw.lastDoubleLift` for `i = ϱ`.
* `New.Data.translatedPointDatumY`, `New.Data.evaluatedDatum`: the data `New.Data.pointDatumY` moved
  by finite adelic points of the unitary groups, and their evaluation.

Notions from other files:
* `New.Space E n s`: a hermitian space with a point, given by a matrix `J` over `E` and `x` in
  `GL_n(𝔸)` with `xᴴ J x` equal to `diag s` at the infinite places and `1` at the finite places.
  `𝒮 V` is its space of data, with the Weil operators `V.ω g` and the Heisenberg operators `V.ϱ y`.
* `New.Space.Splitting`: dual isotropic frames `l`, `k` with columns indexed by `p` and an isometry
  `i : V₀ → V` onto their orthogonal complement.
* `New.Space.Splitting.zeroTerm`: the bounded map `𝒮 V → 𝒮 V₀` that sends `f` to the function whose
  value at `y` is the mean of `f (i y + k b)` over `b` in `𝔸 ^ p` modulo `E ^ p`.
* `New.Space.finHeisenbergOp`: the Heisenberg operator of a finite adelic vector `x` on `𝒮 V`; it
  translates by `α x`, with `α` the finite idele of `New.WeilData`.
* `New.Data.spaceY`: the hermitian space `Y_k` with its adelic frame, chosen as in
  `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work. See `Lib.Weil.MixedModel.ZeroTerm` for
sources.
-/

noncomputable section

namespace New.Seesaw

/-!
## The finite part of the zero term and the support of its translates

* `New.Seesaw.zeroTermFin_mem_finitePart`, `New.Seesaw.exists_zeroTerm_rho_integrated_eq`:
  `zeroTermFin D` preserves the finite parts and computes `D.zeroTerm` on pure tensors.
* `New.Seesaw.exists_zeroTermFin_finHeisenbergOp_add`: its values on the finite translates of the
  vacuum.
* `New.Seesaw.mem_zeroTermLattice_iff_selfDualAddChar`,
  `New.Seesaw.exists_zeroTermFin_vacElem_eq_sum`: the lattice `New.Seesaw.zeroTermLattice D` is
  unimodular, and the value at the vacuum is a multiple of a sum of translates of the vacuum by
  vectors of this lattice.

`V.integrated v f` is the tensor of a real Fock vector `v` with `f`, `V.finHeisenbergOp x` the
Heisenberg operator of a finite adelic vector `x`, `V.finitePart` the span of the
`V.finHeisenbergOp x`-translates of the vacuum, and `New.stdLattice` the standard lattice `Ô ^ n`.
-/

section FiniteZeroTerm

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Prod _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.stdLattice _root_.GRHReadable.New.Fock

variable {E n n₀ p : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n₀]
  [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : Space E n s}
  {V₀ : Space E n₀ s₀} [WeilData E]

/-- The finite part of the zero term along the splitting `D` of `V` over `V₀`. It is the map
`f ↦ D.zeroTerm (v ⊗ f)`, where `⊗` is `V.integrated` and `v` is the Fock vacuum moved by the real
part of a chosen point `g` of the unitary group with `D.IsAdapted g 1` (the frame of `D` moved by
`g⁻¹` is orthonormal at the infinite places and integral at the finite places). -/
@[local simp]
noncomputable def zeroTermFin (D : V.Splitting V₀ p) : 𝒮 V →L[ℂ] 𝒮 V₀ :=
  D.zeroTerm ∘L
    V.integrated (realWeil (blockU (D.exists_isAdapted_and_frame_eq 1).choose.1) Fock.vacVector)

end FiniteZeroTerm

/-!
## Grade zero parts and equivariant splittings of the seesaw

Three hermitian spaces `V, V', V''` are each presented (`New.Grading`) as a definite part `X`, `X'`,
`X₀` plus a string of basis vectors. They are graded by `New.Grading.gradeOf`, which is zero on the
definite part. The three unitary groups act on data on `Hom (V', V⁻ ⊕ V'')` by
`New.Seesaw.tripleWeil`. For a splitting `D` of a space (`New.Space.Splitting`), `D.zeroTerm` is the
constant term along its isotropic frame, and `New.Seesaw.zeroTermFin D` is its finite part.
-/

end New.Seesaw

/-! ## Gradings of the Y_k and evaluation of consecutive pairs of edges -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.LastPath
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The branching pairing and the periods on the last path

On the last path all spaces are positive definite. Forms are read as algebraic forms on the groups
`New.stdSpace`, and theta lifts become algebraic. Branching from `GL (n + 1)` to `GL n` for
interlacing parameters is an integral pairing with explicit bounds, so a period over the smaller
definite group is a constant times an integral of this pairing over the finite points. This gives
the finite sum `Ξ = New.Data.lastPathPeriod` to which all periods on the last path are proportional.
This is part of the construction of spanning forms on `U(Y_0)` with integral twisted lifts and
bounded conjugates; the denominators and the conjugates of `Ξ` are bounded in
`New.Determinant.AuxiliaryForms.SpanningForms`. The prefix `lastPath` of a name refers to the
last path, which consists of the edges between the nodes `(z, j, m)`, `j ≤ m`.

## Main definitions and results

* `New.Exchange.IsBranchingPairing`: an integer matrix whose pairing is equivariant for block
  matrices, is bounded, and computes the period of two algebraic forms over the smaller definite
  group as a constant times the integral of the pairing of their values at finite points.
* `New.Exchange.exists_isBranchingPairing`: such a matrix exists. It is the branching matrix of
  `New.exists_branching_matrix` followed by the duality of `New.exists_isDualPairing_of_isHCParam`.
* `New.Data.exists_lastPathPeriod_mem_smul_norm_le`: for a path datum, `Ξ` is a sum of a controlled
  number of terms, each with the bound that holds for the pairings of the vectors reached by the
  lifts.
* `New.Data.isProportional_lastPathPeriod`: every period on the last path is a constant times `Ξ`
  divided by the index of the level `J(𝔪₀)` on `Y_m`, which differs from the index of `J(𝔪)` by a
  constant factor.

Notions from other files:
* `New.IsHCParam`: `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`, in some
  order; `κ` counts the columns of each height and `e` is the exponent of the determinant.
* `New.ofAlgForm`: the function g ↦ ⟨v⁺, ρ(g_∞⁻¹) φ(g_f)⟩ on the adelic group attached to an
  algebraic form φ, with v⁺ = `New.highestVector` for the parameter.
* `New.classIntegral`: the integral over Γ \ G of a smooth left Γ-invariant function, for the Haar
  measure that gives the level K volume 1, written as a sum over classes.
* `New.StdClasses`: the double cosets of G_f by its rational points on the left and a level K on
  the right.
* `New.Data`: the admissible data `D` for the fixed parameters `P`. They give the CM field `D.E`,
  its infinite places `D.Φ` and the number `m = D.m` of lifts in the chain.
* `New.Data.gridSpace`: the Hermitian space at the node `(z, i, j)`, for the offset `0`. It is
  `Y^i_j` if `z = false` and `Ỹ^j_i` if `z = true`, and `Y_j = Y^0_j`.
* Moduli of a twist `ϑ` with places `Q`, where `ϖ = D.piM` and `b = D.natB`: `𝔪 = ϖ ^ b Q`
  (`New.Data.gridModulus`), `𝔪₀ = ϖ Q` and `𝔟 = ϖ ^ b` (`New.Data.triangleModulus`). The level
  `J(𝔞)` consists of the integral finite points that reduce to `1` modulo `𝔞`.
-/

noncomputable section

/-! ## Branching pairing of interlacing weights of GL(n+1) and GL(n) -/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.New.«GL» _root_.GRHReadable.New.Space _root_.GRHReadable.New.Seesaw _root_.Real
open _root_.NumberField (InfinitePlace)

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [Fintype n']
  {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}

omit [CMType E] in
/-- Let the doubled parameters `l` and `l'` of definite groups (all signs `1`) of ranks `#n < #n'`
correspond under a theta lift with exponents `γ`, `γ'` (`ParamsCorrespond`). This includes that at
each place `w` the shifted entries `l' w j - 2 γ w + #n` are the shifted entries
`l w i - 2 γ' w + #n'` together with a block of `#n' - #n` numbers centred at `0`, and that the
sign of a common entry is determined by the signs of the spaces. Then
`γ' w ≤ l w i / 2 + #n / 2` for every entry of `l`, in integer division, since every shifted entry
of `l` exceeds `#n' - #n`. -/
lemma le_div_two_add_of_paramsCorrespond {γ γ' : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ}
    {l' : InfinitePlace E → n' → ℤ}
    (h_corr : ParamsCorrespond (n := n) (n' := n') γ γ' l l' 1 1)
    (h_lt : card n < card n') (w : InfinitePlace E) (i : n) :
    γ' w ≤ l w i / 2 + card n / 2 := by
  obtain ⟨r, h_eq, h_outside⟩ :=
    (isBlockRule_iff_isMatch.1 (h_corr w)).exists_row_of_le h_lt.le i
  have h_large : |(card n' : ℤ) - card n| < l w i - 2 * γ' w + card n' := by
    rw [h_eq] at h_outside
    simpa [shiftedEntry, toHCParam] using h_outside
  rw [abs_lt] at h_large
  omega

end New.Exchange

namespace New.Data

/-!
## The last path: weights, levels, kernels and the finite sum

On the last path all spaces are positive definite. Its two halves run through the nodes `(z, j, m)`,
`j ≤ m`, which are the spaces `Y^j_m` and `Ỹ^m_j`.
-/

section LastPathDefs

open _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Exchange _root_.GRHReadable.Matrix _root_.Matrix

variable {P : Parameters} (D : Data P) (z : Bool) (j : ℕ)

/-- The index type of the space at the node `(z, j, m)` of the last path, which is `Y^j_m` if
`z = false` and `Ỹ^m_j` if `z = true`. Here `D` is a choice of admissible data for the parameters
`P`, `m = D.m` is the number of lifts, and `GridIndex` indexes the coordinates at a node. -/
abbrev LastPathIndex : Type := D.GridIndex z j D.m

/-- Let `D` be admissible data, with `m = D.m` lifts and with `D.Φ` the infinite places of the CM
field `D.E`. Fix a half `z` of the last path, through the nodes `(z, i, m)`: the Hermitian spaces
`Y^i_m` for `z = false` and `Ỹ^m_i` for `z = true`. For the edge from `i` to `i + 1`, let
`gridWeight z i n` be the weight of its character at the end with index type `n`. Along this half
every new block of the parameter lies below all old entries. So there are column multiplicities
`κ` and exponents `e i` of the determinant with three properties.
* `IsLiftWeight`: the rank grows from `i` to `i + 1`, no column has height strictly between the two
  ranks, and `e i` is the weight at the upper end plus the number of columns whose height is the
  rank at `i`.
* The weight at the lower end is `e (i + 1)`.
* For `i ≤ m` the weight `(κ, e i)` has the doubled Harish-Chandra parameter `-gridParam z 0 i m`
  of the forms moved along this half (the offset `0` selects the grids): conjugate forms on `Y^i_m`
  and forms on `Ỹ^m_i`. -/
theorem exists_isLiftWeight_isHCParam :
    ∃ (κ : D.Φ → ℕ → ℕ) (e : ℕ → D.Φ → ℤ),
      (∀ i : ℕ, IsLiftWeight (D.LastPathIndex z i) (D.LastPathIndex z (i + 1)) κ
        (D.gridWeight z i (D.LastPathIndex z (i + 1))) (e i)) ∧
      (∀ i : ℕ, D.gridWeight z i (D.LastPathIndex z i) = e (i + 1)) ∧
      ∀ i ≤ D.m, IsHCParam κ (e i) (-D.gridParam z 0 i D.m) := by
  -- Choose `κ` to fit the parameter at `j = 0`, with `D.gap - D.t - z` columns of each height
  -- `card (ι j)`, `j ≥ 1`, and no other columns higher than `card (ι 0)`. The parameters at larger
  -- `j` follow by induction: across an edge where the weight lifts, parameters correspond exactly
  -- when the second is that of the new weight.
  let ι : ℕ → Type := D.LastPathIndex z
  have h_edge (j : ℕ) (hj : j + 1 ≤ D.m) :
      ParamsCorrespond (D.gridWeight z j (ι j)) (D.gridWeight z j (ι (j + 1)))
        (-D.gridParam z 0 j D.m) (-D.gridParam z 0 (j + 1) D.m) 1 1 := by
    simpa [gridSigns_eq_one] using D.paramsCorrespond_grid_succ_left z j D.m hj le_rfl
  have h_mono : StrictMono fun j ↦ card (ι j) :=
    strictMono_nat_of_lt_succ (by simp [ι, card_gridIndex, D.t_odd.pos])
  have hm : 1 ≤ D.m := D.nat_le_of_hasLogBound
  let κ₁ : ℕ → ℕ := (Set.range fun j ↦ card (ι j)).indicator fun _ ↦ D.gap - D.t - z.toNat
  obtain ⟨κ, h_param, h_above⟩ :
      ∃ κ : D.Φ → ℕ → ℕ,
        IsHCParam κ (fun w ↦ D.gridWeight z 0 (ι 1) w + κ w (card (ι 0)))
          (-D.gridParam z 0 0 D.m) ∧
        ∀ w : D.Φ, ∀ k > card (ι 0), κ w k = κ₁ k :=
    exists_isHCParam_of_le (fun _ ↦ κ₁) (fun w ↦ (D.hasGap_gridParam w z 0 0 D.m).neg)
      (le_div_two_add_of_paramsCorrespond (h_edge 0 hm) (h_mono one_pos))
  let e (j : ℕ) (τ : D.Φ) : ℤ := D.gridWeight z j (ι (j + 1)) τ + κ τ (card (ι j))
  have h_up (j : ℕ) :
      IsLiftWeight (ι j) (ι (j + 1)) κ (D.gridWeight z j (ι (j + 1))) (e j) := by
    refine ⟨fun τ ↦ ⟨(h_mono j.lt_add_one).le, fun k hk ↦ ?_⟩, h_mono j.lt_add_one, rfl⟩
    obtain ⟨h_lower, h_upper⟩ := Finset.mem_Ioo.1 hk
    have h_not_rank (i : ℕ) : card (ι i) ≠ k :=
      h_mono.monotone.ne_of_lt_of_lt_nat j h_lower h_upper i
    rw [h_above τ k ((h_mono.monotone j.zero_le).trans_lt h_lower)]
    simp [κ₁, h_not_rank]
  have h_next (j : ℕ) : D.gridWeight z j (ι j) = e (j + 1) := by
    ext τ
    have h_columns : κ τ (card (ι (j + 1))) = D.gap - D.t - z.toNat := by
      simp [h_above τ _ (h_mono j.succ_pos), κ₁]
    simp only [e, h_columns]
    -- `D.liftWeight` grows by `D.gap` from `j + 1` to `j + 2`, and half the rank by `D.t + z` in
    -- two steps.
    simp only [gridWeight, card_gridIndex, ι]
    cases z <;> grind
  refine ⟨κ, e, h_up, h_next, fun j hj ↦ ?_⟩
  induction j with
  | zero => exact h_param
  | succ j ih =>
    rw [← h_next j]
    exact ((ih (by lia)).paramsCorrespond_iff (h_up j)).1 (h_edge j hj)

/-- The column multiplicities of the weights along the half `z` of the last path. -/
def lastPathColumns : D.Φ → ℕ → ℕ := (D.exists_isLiftWeight_isHCParam z).choose

/-- The exponents of the determinant in the weights along the half `z` of the last path. -/
def lastPathDetExp : ℕ → D.Φ → ℤ := (D.exists_isLiftWeight_isHCParam z).choose_spec.choose

/-- For `j ≤ m`, the weight at the node `(z, j, m)` has the doubled Harish-Chandra parameter
`-gridParam z 0 j m`. -/
lemma isHCParam_lastPathColumns {j : ℕ} (hj : j ≤ D.m) :
    IsHCParam (D.lastPathColumns z) (D.lastPathDetExp z j) (-D.gridParam z 0 j D.m) := by
  obtain ⟨-, -, h_param⟩ := (D.exists_isLiftWeight_isHCParam z).choose_spec.choose_spec
  exact h_param j hj

/-- Algebraic forms at the node `(z, j, m)`, of the weight given by `lastPathColumns` and
`lastPathDetExp`. -/
abbrev LastPathForm : Type := AlgForm (D.LastPathIndex z j) (D.lastPathColumns z)
  (D.lastPathDetExp z j)

/-- The spaces of the last path are standard positive definite spaces. -/
instance isStd_gridSpace_last {D : Data P} {z : Bool} {i : ℕ} :
    (D.gridSpace 0 z i D.m).IsStd := by
  -- The space is `Y_m` at `z = false`, `i = 0`, and diagonal with all signs `1` at the other nodes.
  -- Writing `D.m` as a successor decides the case distinction in `gridSpace`.
  have hm : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
  obtain _ | i := i
  · cases z
    · exact D.isStd_spaceY_last
    · rw [hm]; exact isStd_signedSpace (D.gridSigns_eq_one hm.le)
  · rw [hm]; cases z <;> exact isStd_signedSpace (D.gridSigns_eq_one hm.le)

/-- Forms at the outer end `(z, 0, m)` of a half of the last path, as algebraic forms. -/
def lastPathToAlgForm : D.GridForm z 0 D.m ≃ₗ[ℂ] D.LastPathForm z 0 :=
  (D.gridSpace 0 z 0 D.m).toAlgForm (D.isHCParam_lastPathColumns z zero_le)

variable {D}

section Twist

variable (ϑ : D.MFoldTwist) (z : Bool) (j : ℕ)

/-- The level at the node `(z, j, m)` of the last path, inside `Gf D.E (D.LastPathIndex z j)`: the
integral points whose reduction modulo `𝔪 = gridModulus ϑ` lies in `nodeLevel`, which is trivial on
`Y_m` (the node `(false, 0, m)`) and elsewhere the kernel of the reduction modulo the part `𝔟` of
`𝔪` that does not depend on the twist `ϑ`. So it is `J(𝔪)` on `Y_m` and `J(𝔟)` on the other spaces,
where `J(𝔞)` consists of the integral points that reduce to `1` modulo `𝔞`. -/
def lastPathLevel : Subgroup (Gf D.E (D.LastPathIndex z j)) :=
  (gridModulus ϑ).levelOfSubgroup (n := D.LastPathIndex z j) (nodeLevel ϑ (z, j, D.m))
  deriving IsLevel

/-- The two forms have the levels at the outer ends of the last path: `J(𝔪)` for the conjugate form
`y false` on `Y_m` and `J(𝔟)` for the form `y true` on `Ỹ^m_0`. -/
abbrev FixedByOuterLevels (y : ∀ z : Bool, D.GridForm z 0 D.m) : Prop :=
  ∀ z : Bool, D.lastPathToAlgForm z (y z) ∈
    levelSpace (algFormRep (D.lastPathColumns z) (D.lastPathDetExp z 0)) (lastPathLevel ϑ z 0)

end Twist

end LastPathDefs

/-!
## The last path: the sum over classes

The invariance of a path datum makes the integrand of the sum `Ξ = lastPathPeriod` invariant under
the levels, in each variable. These levels are sufficiently small, so `Ξ` is a plain sum over tuples
of classes.
-/

/-!
## The last path: the periods

On the last path the lifts are multiples of algebraic lifts, and the period over `U(Y^m_m)` is a
multiple of the branching pairing.
-/

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.Turns
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Turning path data, and turns off the diagonal

A turn of a path replaces two sides of a square by the two other sides. The `m`-fold twist is `ϑ`,
the characters of the edges are built from `D.untwistedLiftChar j`, of weight `-D.liftWeight j`, and
the vertical edges, whose character carries a power of `ϑ`, go from `Y^i_j` to `Y^i_(j+1)` and from
`Ỹ^i_j` to `Ỹ^i_(j+1)`. The forms that move in the grid of the `Y` are conjugate forms.

## Main definitions and results

* `New.Data.Corner.IsTurn.exists_isPathDatum`: the match of a path datum, after a Fourier transform
  in the column of the line if the turn is on the diagonal, is a path datum.
* `New.Data.exists_squareLaw_grid_hasAbsUpToNormPower`: the exchange
  `New.Exchange.one_square_identity_of_isEdgeFamily` on a square of a grid, with a constant
  `κ / c ϑ` whose denominator has, up to a power of the norm, the absolute value
  `New.Data.turnRatio`.
* `New.Data.TransfersPeriods`: path data pass forwards, and proportionality of periods passes
  backwards.
* `New.Data.exists_transfersPeriods_off_diagonal`: a turn off the diagonal transfers periods.

Notions from other files:
* `New.Data.GridNode`: a triple `(z, a, b)`, the node `Y^a_b` if `z = false` and `Ỹ^b_a` if
  `z = true`. Its index set is `D.NodeIndex`, which is `D.GridIndex z a b`.
* `New.Data.EdgeTuple`: a matrix over the residue ring modulo `gridModulus ϑ` for each pair of
  nodes. The modulus is that of the twist `ϑ` times a power of the product of the chosen places. A
  `New.Data.NodeFamily` is an invertible matrix `g q` for each node `q`; it takes the matrix `S e`
  on an edge `e = (p, q)` to `(g q)⁻¹ * S e * g p`. It is admissible (`New.Data.IsAdmissibleFamily`)
  if at each of the two starting nodes it lies in the level of the node and at each node
  `(true, a, a)` it is `g ⊕ 1` for its element `g` at `(false, a, a)`.
* `New.Data.IsPathDatum N w`: a function of the matrices on the edges `w` that admissible families
  fix up to `edgeCharProd`, that vanishes unless the vertical edges carry split injective matrices,
  and whose values are sums of at most `N` roots of unity.
* `New.AreMatched`: matched functions, `Φ(x_γ) = χ(det γ) Ψ(y_γ)` with both supported on such
  matrices, `y_γ` being the first columns of `γ` and `x_γ` the last rows of `γ⁻¹`. The subring
  argument, here `⊤`, is where the entries of `γ` and `γ⁻¹` lie. `New.Exchange.matchOf` is the match
  of a function.
* `New.Exchange.SquareLaw` with constant `C`, for functions `L` and `L'` on matrices over a finite
  ring: `∑ Ψ L' = C ∑ Φ L` for all matched `Φ`, `Ψ`.
-/

noncomputable section

namespace New.Data

/-!
## Turning a path datum

A turn of a path replaces the edges `V' → W₁`, `Ṽ' → W₂` of a square by `W₁ → V`, `W₂ → Ṽ`, where
`Ṽ' = V'` and `Ṽ = V` unless the turn is on the diagonal, at which a line is added to both.

The form that crosses the square goes from `W₁` to `W₂`. For a turn at `V' = (i, j)` in the grid
of the `Y`, and on the diagonal, `W₁` is the corner `(i, j + 1)` and `W₂` the corner `(i + 1, j)`;
in the grid of the `Ỹ` it is the other way round. On the diagonal the line sits on the edges at
`W₂`. The blocks of `y` and `x` at `W₁`, `W₂` are `y₁`, `y₂` and `x₁`, `x₂`.
-/

section GridMove

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Exchange

variable {P : Parameters}

/-- The nodes at a turn of a path. The old path has the edges `V' → W₁` and `Ṽ' → W₂`, the new one
has `W₁ → V` and `W₂ → Ṽ`. A node (`GridNode`) is a place `(z, a, b)` in one of the two grids, and
`D.NodeIndex` is the index set of its basis. The type `T` indexes what `Ṽ'` has beyond `V'` and
`Ṽ` beyond `V`: in the use off the diagonal it is empty, and on the diagonal it indexes one line. -/
structure Corner (D : Data P) (B T : Type) where
  /-- The node `V'` that the turn removes. -/
  low : GridNode
  /-- The node `Ṽ' = V' ⊕ T`. -/
  lowExt : GridNode
  /-- The node `W₁`, kept by the turn and joined to `V'` and to `V`. -/
  fst : GridNode
  /-- The node `W₂`, kept by the turn and joined to `Ṽ'` and to `Ṽ`. -/
  snd : GridNode
  /-- The node `V` that the turn adds. -/
  high : GridNode
  /-- The node `Ṽ = V ⊕ T`. -/
  highExt : GridNode
  /-- The basis of `W₂` as it is numbered in the square. -/
  sndEquiv : B ≃ D.NodeIndex snd
  /-- The basis of `Ṽ'` is that of `V'` and `T`. -/
  lowEquiv : D.NodeIndex low ⊕ T ≃ D.NodeIndex lowExt
  /-- The basis of `Ṽ` is that of `V` and `T`. -/
  highEquiv : D.NodeIndex high ⊕ T ≃ D.NodeIndex highExt

namespace Corner

section Definitions

variable {D : Data P} {B T : Type} [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
  (c : D.Corner B T) {ϑ : D.MFoldTwist}

/-- The edges of the old path, `w` being those that the turn preserves. -/
abbrev oldEdges (w : Finset (GridNode × GridNode)) : Finset (GridNode × GridNode) :=
  insert (c.lowExt, c.snd) (insert (c.low, c.fst) w)

/-- The edges of the new path. -/
abbrev newEdges (w : Finset (GridNode × GridNode)) : Finset (GridNode × GridNode) :=
  insert (c.snd, c.highExt) (insert (c.fst, c.high) w)

/-- The character `χ` for which the data on the two sides of the square are matched: the inverse of
the product of the characters `edgeChar` of the two old edges. It lives on the residue ring modulo
`gridModulus ϑ`, the modulus of the twist `ϑ` times a power of the chosen places. -/
def char (ϑ : D.MFoldTwist) : MulChar (gridModulus ϑ).ResidueRing ℂ :=
  (edgeChar ϑ (c.low, c.fst) * edgeChar ϑ (c.lowExt, c.snd))⁻¹

/-- The conditions under which the corner is a turn of a path whose other edges are `w`, for the
twist `ϑ`. A family `g` of invertible matrices, one for each node, is admissible
(`IsAdmissibleFamily`) if it lies in the level at the two starting nodes and is `g ⊕ 1` on the
diagonal of the second grid, for its element `g` at the same place of the first. -/
structure IsTurn (ϑ : D.MFoldTwist) (w : Finset (GridNode × GridNode)) : Prop where
  /-- The two kept nodes differ. -/
  fst_ne_snd : c.fst ≠ c.snd
  /-- The removed nodes are not on the new edges. -/
  ne_low_and_ne_lowExt : ∀ q ∈ [c.fst, c.snd, c.high, c.highExt], q ≠ c.low ∧ q ≠ c.lowExt
  /-- The other edges avoid the removed nodes and do not end at the added ones. -/
  endpoints_notMem : ∀ e ∈ w, e.1 ∉ [c.low, c.lowExt] ∧ e.2 ∉ [c.low, c.lowExt, c.high, c.highExt]
  /-- One old edge is vertical, and the new edge at the same kept node is not. -/
  vertical : IsVerticalEdge c.low c.fst ∧ ¬IsVerticalEdge c.fst c.high ∨
    IsVerticalEdge c.lowExt c.snd ∧ ¬IsVerticalEdge c.snd c.highExt
  /-- Opposite edges have the same character. -/
  edgeChar_fst : edgeChar ϑ (c.fst, c.high) = edgeChar ϑ (c.lowExt, c.snd)
  /-- Opposite edges have the same character. -/
  edgeChar_snd : edgeChar ϑ (c.snd, c.highExt) = edgeChar ϑ (c.low, c.fst)
  /-- Only the group of `V` acts at `Ṽ`. -/
  apply_highExt (g : NodeFamily ϑ) (hg : IsAdmissibleFamily g) :
    g c.highExt = blockInlGL c.highEquiv (g c.high)
  /-- The node `V'` is inner: any element `k` may act there, through `k ⊕ 1` at `Ṽ'`. -/
  exists_eq_low (g : NodeFamily ϑ) (hg : IsAdmissibleFamily g)
      (k : GL (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing) :
    ∃ g' : NodeFamily ϑ, IsAdmissibleFamily g' ∧ g' c.low = k ∧
      g' c.lowExt = blockInlGL c.lowEquiv k ∧ ∀ q : GridNode, q ≠ c.low → q ≠ c.lowExt → g' q = g q

variable (S : EdgeTuple ϑ)

/-- The matrix `y : V' → W₁ ⊕ W₂` read on the old edges. -/
def oldMatrix : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing :=
  fromRows (S (c.low, c.fst)) ((S (c.lowExt, c.snd)).submatrix c.sndEquiv c.lowEquiv).toCols₁

/-- The column `v : T → W₂` read on the old edge at `Ṽ'`. -/
def oldColumn : Matrix B T (gridModulus ϑ).ResidueRing :=
  ((S (c.lowExt, c.snd)).submatrix c.sndEquiv c.lowEquiv).toCols₂

/-- The matrix `x : W₁ ⊕ W₂ → V` read on the new edges. -/
def newMatrix : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing :=
  fromCols (S (c.fst, c.high)) ((S (c.snd, c.highExt)).submatrix c.highEquiv c.sndEquiv).toRows₁

/-- The row `v' : W₂ → T` read on the new edge at `Ṽ`. -/
def newRow : Matrix T B (gridModulus ϑ).ResidueRing :=
  ((S (c.snd, c.highExt)).submatrix c.highEquiv c.sndEquiv).toRows₂

/-- The tuple with `y` and `v` on the old edges and the matrices of `S` elsewhere. -/
def oldTuple (y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing)
    (v : Matrix B T (gridModulus ϑ).ResidueRing) : EdgeTuple ϑ :=
  update (update S (c.low, c.fst) y.toRows₁) (c.lowExt, c.snd)
    ((fromCols y.toRows₂ v).submatrix c.sndEquiv.symm c.lowEquiv.symm)

/-- The tuple with `x` and `v'` on the new edges and the matrices of `S` elsewhere. -/
def newTuple (x : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing)
    (v' : Matrix T B (gridModulus ϑ).ResidueRing) : EdgeTuple ϑ :=
  update (update S (c.fst, c.high) x.toCols₁) (c.snd, c.highExt)
    ((fromRows x.toCols₂ v').submatrix c.highEquiv.symm c.sndEquiv.symm)

/-- The column Fourier transform `Ψ̂'(y, v') = ∑ v, ψ(v' v) Ψ'(y, v)` in the column `v` of the line,
where `ψ(v' v)` is the additive character `ψ` at the trace of `v' v` and the matrices on the other
edges are those of `S`. -/
def columnFourier (ψ : AddChar (gridModulus ϑ).ResidueRing ℂ) (Ψ' : EdgeTuple ϑ → ℂ)
    (S : EdgeTuple ϑ) (v' : Matrix T B (gridModulus ϑ).ResidueRing)
    (y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing) : ℂ :=
  ∑ v : Matrix B T (gridModulus ϑ).ResidueRing, ψ (v' * v).trace * Ψ' (c.oldTuple S y v)

/-- The datum on the new path: the match for the character `c.char ϑ` of the column Fourier
transform of `Ψ'`, taken at the row `v'` and the matrix `x` that are read on the new edges of `S`.
The bijection `ε` identifies the indices of `V'` and `V` with those of `W₁ ⊕ W₂`. -/
def turned (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B)
    (ψ : AddChar (gridModulus ϑ).ResidueRing ℂ) (Ψ' : EdgeTuple ϑ → ℂ) (S : EdgeTuple ϑ) : ℂ :=
  matchOf (c.char ϑ) ε (c.columnFourier ψ Ψ' S (c.newRow S)) (c.newMatrix S)

/-- The element of a family at `W₂`, in the basis of the square. -/
abbrev sndGL (g : NodeFamily ϑ) : GL B (gridModulus ϑ).ResidueRing :=
  reindexGL c.sndEquiv.symm (g c.snd)

/-- The element of a family on `W₁ ⊕ W₂`. -/
abbrev sumGL (g : NodeFamily ϑ) : GL (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing :=
  blockGL (g c.fst, c.sndGL g)

end Definitions

end Corner

end GridMove

/-! ## The exchange on a square of the grids -/

/-!
## Transfers of periods, and turns off the diagonal

The property that one turn provides, `New.Data.TransfersPeriods`, passes to composites of turns.
-/

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.RowChain
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The chain of theta lifts ι_μ along the spaces Y_j: level, character and 𝖦-equivariance

This file defines the theta lifts `New.Data.liftY` from forms on Y_j to forms on Y_{j+1} and their
composite, the chain ι_μ = `New.Data.lowerChain`, for a tame character ϑ with modulus Q. It
determines the level and character of the image on Y_m and shows that the chain commutes with
𝖦 = ∏ GL_r(𝔽_w). The basis of Y_j is indexed by `New.BlockIndex`, a block 0 of size r followed by
j blocks of size t; `New.blockNumber` is the number of the block.

## Main definitions and results

* `New.Data.lowerChain`, `New.Data.lowerChainAtLevel`: the chain; it lands in the level
  `New.Data.lastLevel`, cut out by `New.Data.lastResidueLevel`, with the character
  `New.Data.lastLevelChar`.
* `New.Data.algFormRep_lowerChain`: how block triangular elements act on the image;
  `New.Data.lowerChain_principalRep`: the chain commutes with 𝖦 = ∏ GL_r(𝔽_w) (`New.Data.chosenGL`).

Notions from other files:
* `New.Data.TameChar`: a character of U(1)(𝔸) of weight 0 with tame part supported on a finite set Q
  of places of norm prime to MN, Q disjoint from its conjugate.
* `New.algFormRep`: right translation by the finite adelic unitary group on algebraic forms of a
  given weight; the weight λ° on Y_m has column numbers `New.Data.columnsY` and determinant exponent
  `New.Data.lastEntry` m.
* `New.Data.spaceY`: the hermitian space Y_j with its lattice 𝖬_j.
* `New.Data.levelPlaces`: the chosen places above p₀, p₁ and the places of the modulus Q of ϑ.
* `New.Data.pointDatumY`: the finite datum on Hom(Y_j, Y_{j+1}), the indicator of the inclusion
  modulo the level places and the vacuum elsewhere.
-/

noncomputable section

section RowChain

open _root_.GRHReadable.New _root_.GRHReadable.New.Space _root_.GRHReadable.New.LevelPlaces _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.Units

namespace New.Data

variable {P : Parameters} {D : Data P}

/-- The forms on U(Y_j) of the type given by the parameter `New.Data.paramY` and the signs of Y_j,
with the Petersson product. -/
abbrev FormY (j : ℕ) : Type := (D.spaceY j).Form (typeKernel (D.paramY j) (D.signsY j))

end New.Data

end RowChain

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Chain.TriangleLifts
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta lifts as a triangle of arrows: spaces, lifts, descents and the first lift

This file arranges the theta lifts between the hermitian spaces `D.gridSpace i z 0 n` in a triangle
of positions `(i, n)`. The flag `z` selects one of two chains of spaces; see
`New.Determinant.Chain.ChainNorms`. The lift and the transposed lift of forms along an edge
(`New.Exchange.IsEdgeFamily`) with a finite datum modulo a modulus are `New.Exchange.modLift` and
`New.Exchange.modTransposedLift`, and this file writes them as integrals and treats the opposite
space. It defines the spaces and lifts of the triangle, and it proves, for `i < m`, the injectivity
and the norm of the first lift of row `i` on the subspace of fixed level. It also defines the left
and reversed pairs, the descents `New.Data.triangleTransposedLift` from `(i, n + 1)` to `(i + 1, n)`
along a left pair, and the ascents `New.Data.triangleReversedLift` from `(i + 1, n)` to `(i, n + 1)`
along the reversed pair.

## Main definitions and results

* `New.Data.TriangleForm`, `New.Data.triangleLift`, `New.Data.triangleNegEquiv`,
  `New.Data.triangleBase`, `New.Data.triangleEmbedding`: the forms at `(i, n)`, the lift to
  `(i, n + 1)`, the copies at `(i, 0)` of the forms at `(0, 0)`, the subspace of fixed level, and
  its embedding at `(i, 0)`.
* `New.Data.triangleFirstLift`, `New.Data.exists_hasSum_inner_triangleFirstLift`: the first lift of
  a row, read on forms at `(0, 0)`; for `i < m`, its injectivity and norm on the subspace of fixed
  level, by Rallis' formula `New.SiegelWeil.rallis_inner_product_cosetTerm`.

Notions from other files:
* `New.Data.gridSpace`: The hermitian space at the node (i, j) of grid z with offset o, for the
  signs `New.Data.gridSigns`.
* `New.Data.chosenLevel`: The level J_M consists of the elements of K₀ = `New.stdLevel` that are 1
  modulo the chosen places `New.Data.chosenPlace`.
* `New.Data.triangleModulus`, `New.Data.triangleGLCard`: the modulus 𝔪 of the triangle, and the
  order of the general linear group of a node modulo 𝔪. A lift times this order is the lift for the
  measure that gives the principal level of 𝔪 the volume 1.

## Relation to the literature

See `New.Determinant.Chain.ChainNorms` for related work.
-/

noncomputable section

section TriangleArrows

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.ComplexConjugate _root_.Fintype _root_.LinearMap

namespace New

open _root_.GRHReadable.New.Rows _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.GRHReadable.New.Modulus _root_.GRHReadable.New.SiegelWeil _root_.ComplexInnerProductSpace

variable {E N N' : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N] [Fintype N']
  [DecidableEq N'] {s : N → ℤˣ} {s' : N' → ℤˣ} (S : Space E N s) (T : Space E N' s') {I : Type*}

/-! ### The opposite space; lifts and transposed lifts as integrals -/

namespace Data

-- The index type of the node `(i, n + 1)` unfolds to a sum type, and `kernelPair l s false` to
-- `typeKernel l s`; rewriting below has to see through both.
attribute [local implicit_reducible] Data.GridIndex BlockIndex kernelPair

/-! ### Left and reversed pairs, descents and ascents -/

variable {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (i n : ℕ)

/-- Polynomial data at infinity for an edge from a node in column `n` to a node in column `n'`. -/
abbrev EdgePoly (n' : ℕ) : Type :=
  MvPolynomial (NumberField.InfinitePlace D.E × D.GridIndex z 0 n' × D.GridIndex z 0 n) ℂ

/-- Finite data for an edge from a node in column `n` to a node in column `n'`. -/
abbrev EdgeDatum (n' : ℕ) : Type :=
  Matrix (D.GridIndex z 0 n') (D.GridIndex z 0 n) (triangleModulus z ϑ).ResidueRing → ℂ

end Data

end New

end TriangleArrows

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.SpanningForms
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Denominators and sizes on the last path, and the auxiliary forms

Let `Ξ = New.Data.lastPathPeriod Ψ y` be the sum attached to the last path. Its denominators are
small at the primes that do not divide `Nm Q` and, for the trivial twist, its conjugates are small.
Going back through the turns to the first path, and reading the values of a form from its pairings
with delta forms, we get integrality and size for the chain of lifts from `Y₀` to `Y_m` on the
restrictions of short forms. Throughout, `ϑ` is an `m`-fold twist, `Q` is its finite set of places,
`ϑ.normQ` is `Nm Q`, and sizes are measured by the parameters `x = D.x` and `b = D.b`. The
modulus `𝔪 = gridModulus ϑ` of the twist is the product of the chosen places to the power
`D.natB` (the number `b` as a natural number), times `Q`. The other numbers of the data that occur
are the level `D.M`, the order `D.q₁` of the root of unity that generates `E` over
`K = ℚ(√-P.d)`, the prime `P.d`, the ranks `D.n j` and the parameter `D.r`; at most
`D.natB * D.r ^ 4` boxes occur in each diagram of a weight on the last path.

## Main definitions and results

* `New.Data.exists_mul_lastPathPeriod_mem_embValRing`, `New.Data.norm_lastPathPeriod_le`:
  denominators and conjugates of `Ξ`.
* `New.Data.exists_integral_lowerChainUpTo_eq_lastPathPeriod`: the index of the level times the
  pairing with the chain of lifts of a restriction is a constant multiple of `Ξ` divided by the
  constants of the turns.
* `New.Data.exists_dualPairing_eq_mul_lastPathPeriod`: the values of the chain of lifts, read by
  delta forms, with one constant for all twists, points and forms.
* `New.Data.exists_span_short_lifts_eq_top`: the space of forms on `Y₀` is spanned by forms with two
  properties: for every twist their scaled lifts are integral at the primes not dividing `Nm Q`, and
  for the trivial twist the conjugates of their lifts are small. The passage to target forms is
  `New.Data.exists_span_isAuxiliaryForm_eq_top`, in `New.Determinant.Twist.LongForms`.

Notions from other files:
* `New.Data.lastPathPeriod Ψ y`: the sum over the tuples of matrices `S` of `Ψ S` times the pairing
  of the lifts of the two forms `y` along the halves of the last path, integrated over the finite
  points of `Y^m_m`.
* `New.Data.gridLevelForms m`: the forms of level `J(𝔟)` on `Ỹ^m_0`, where the half `true` of the
  last path starts; `𝔟` is generated by `New.Data.gridLevelGen`.
* `New.Data.levelY ϑ m`: the level `J(𝔪₀)` on `Y_m`, where `𝔪₀` is the product of the chosen places
  and `Q`.
* `New.weylGauge κ e g v`: the largest `p`-adic absolute value of a coordinate of `g⁻¹ v`.
* `New.weylNormSq v`: the squared norm of `v` for the integral Gram matrix of the Weyl module.
* `New.Data.lowerChain ϑ`: the chain of lifts, that is the composite of the `m` theta lifts from
  `Y₀` to `Y_m`, with values in algebraic forms. `New.Data.lowerChainAtLevel ϑ` is the same map with
  values in the forms of the last level and its character; `levelY ϑ m` fixes these forms.
-/

noncomputable section

namespace New.Data

open _root_.Real _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Submodule _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.GRHReadable.New.Space _root_.GRHReadable.New.Rows _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function

variable {P : Parameters} (D : Data P)

/-! ### Denominators on the last path -/

/-! ### Sizes on the last path -/

/-! ### Going back through the turns -/

/-! ### Values of a form from its pairings -/

/-- The space of values of the algebraic forms on `Y_m` of the dual weight. -/
abbrev DualVector : Type := WeylIndex (D.Y D.m) (D.lastPathColumns false) → ℂ

/-! ### Integrality and size of the values -/

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.ThetaKernelEstimates
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Decay of Fock matrix coefficients, sparse theta sums and the isolation estimate

This file holds the estimates behind the theorem that products span. The Heisenberg matrix
coefficients of a homogeneous Fock vector decay faster than any power. So in a theta sum over a
sparse lattice the term of `0` dominates, and a mean over additive characters produces such a sum.
Bounds for integrals of matrix coefficients of holomorphic discrete series then give the isolation
estimate `New.Data.norm_apply_one_le_of_forall_isPeak`, the last step of the proof: the mean over a
circle of peaks.

## Main definitions and results

* `New.Fock.norm_fockInner_realHeisenbergOp_le`: the decay of the coefficient `⟨v, ϱ(y) ω(σ) v⟩` in
  `y`.
* `New.Rows.firstMinimum_mul_le_hom`: the first minimum of `Hom (S, T)` is bounded below by the
  product of the first minima of `S` and `T`, up to an explicit constant.
* `New.Rows.exists_norm_modKernel_sub_fockInner_le`: for a suitable finite datum `Ψ` modulo `𝔪`, the
  theta kernel at real translates of `(g, h)` differs from a Fock matrix coefficient by a small
  error if the lattice of `Hom (S, T)` has no short vectors.
* `New.Data.integral_norm_holMinorsPi_mul_pow_le`: the integral of the basic function of a weight
  with a large gap against a power of the norm, compared with a squared `L²` norm.
* `New.Data.norm_apply_one_le_of_forall_isPeak`: let a bounded function `K₀` be close, for every
  peak of a holomorphic `F`, to a holomorphic `K` whose weighted integral against the translate of
  `F` vanishes. Then `K₀ 1` is small.

Notions from other files:
* `New.Fock.fockSpace`: The Fock space: integrable functions c on ℂ^ι with c(x) = ∫ c(y)β(y,x)e(x−y)
  dy, β the Heisenberg bicharacter, e the Gaussian exp(−|x|²/2), under the L¹ norm.
* `New.Fock.fockInner`: The bounded sesquilinear form on the Fock space, conjugate-linear in the
  first variable, (c, c′) ↦ ∫ c̄ c′.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.GInf`: The archimedean unitary group G_∞ for signs s: one copy of the complex unitary group
  U(diag s) for each infinite place of E.
* `New.IsPosFirstOrder`: The order o has distinct values and puts every index of sign +1 before
  every index of sign −1.
* `New.Space.vecAtPoint`: the adelic vector x⁻¹y of a rational vector y at the point x of a space;
  the lattice `New.Space.baseLattice` consists of the y for which it has integral finite part.
* `New.realCoord`: the Fock coordinates of an adelic vector: its components at the infinite places
  τ, times √(2π Im τ(j)), with j the element fixed by the Weil data.

## Relation to the literature

See `New.OneLift.ComparisonOperator.ProductsSpan` for related work. See
`Lib.Weil.DualPair.ThetaLiftConvergence` and `Lib.Adelic.Reduction.FiniteVolume` for sources.
-/

/-!
## Decay of Heisenberg matrix coefficients of homogeneous Fock vectors

One estimate, `New.Fock.norm_fockInner_realHeisenbergOp_le`: for a homogeneous polynomial P and v =
v_P in the Fock space, the coefficient ⟨v, ϱ(y)ω(σ)v⟩ decays faster than any power of |y|, with
explicit constants and polynomial growth in ‖σ‖. Here ϱ = `New.Fock.realHeisenbergOp` is the
Heisenberg action, ω = `New.Fock.realWeil` the Weil representation of U(ε), and v_P =
`New.Fock.polyVector` ε P.
-/

/-!
## First minimum of Hom(S, T) and sparse theta sums

`New.Space.firstMinimum V` is the length of a shortest nonzero vector of the lattice of `V`, cut off
at `1`. A point `g` enters by moving the space, as in `V.move g`. `New.modKernel S T a b 𝔪 Ψ Q` is
the theta kernel of `(S, T)` for the characters `a`, `b`, the function `Ψ` on matrices modulo `𝔪`
and the polynomial `Q`.
-/

/-!
## Integrals of holomorphic discrete series coefficients and isolation

Archimedean estimates on `New.GInf E s`, the product of the groups `U(diag s)` over the `f`
infinite places. `New.holMinorsPi s k` is the basic function `Min^hol` of weight `k`, a product of
quotients of principal minors, written `m_k`. For dominant `k` (`New.IsKDominant`) with a large gap
between the two sign blocks (`New.HasHolGap`) it is a matrix coefficient of a holomorphic discrete
series. Below, `u`, `u'` are two such weights, the entries of `u` at most `5 b` in modulus, and
`b = D.b`, `n_* = New.Data.nStar D` for admissible data `D`.

* `New.Data.integral_norm_holMinorsPi_mul_pow_le`: `∫ |m_u|²` is positive, and
  `∫ |m_u'(h)| |h| ^ (6 n_*) dh ≤ b ^ n_* ∫ |m_u|²`.
* `New.Data.integrable_mul_holMinorsPi`: a continuous function of growth at most
  `C |h| ^ (6 n_*)` is integrable against `m_u'`, with integral at most `C b ^ n_* ∫ |m_u|²`.
* `New.Data.integrable_holMinorsPi`: `m_u` is integrable; the bound on its entries is not needed.
-/

section Isolation

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.AddCircle _root_.NumberField

namespace New.Rows

/-- A point of the archimedean unitary group has operator norm at least `1` at every place, so the
largest of these norms is at least `1`. -/
@[bound] theorem one_le_maxOpNorm {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n]
    [DecidableEq n] [Nonempty n] {s : n → ℤˣ} (h : GInf E s) : 1 ≤ maxOpNorm h := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  exact (U.one_le_norm (h w)).trans (norm_le_pi_norm (fun w ↦ (h w : Matrix n n ℂ)) w)

end New.Rows

namespace New.Data

open _root_.GRHReadable.New.Rows _root_.GRHReadable.New.DiscreteSeries

attribute [fun_prop] IsHolOfWeight IsHolOfWeight.continuous

end New.Data

end Isolation
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.PoincareSeries
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Poincaré series of fitting spaces, unfolding, Petersson products and source form coordinates

This file builds Poincaré series from the Bessel functions of filling data S (`New.Filling`) on a
hermitian space V that fits S, and computes their Petersson products.

K = `New.Filling.latticeStabilizer` and K(M) = `New.Filling.principalLevel` are levels in the
lattice basis of S. Here K(M) is the kernel of reduction at the chosen places, and M in this
notation is the product of the two level primes, not an adelic point. For a graded space Y on V that
fits S, the groups attached to Y correspond to those of S under `New.Filling.Fits.adelicEquiv` and
`New.Filling.Fits.finiteEquiv`, and algebraic forms of level `S.sourceLevel` get coordinates indexed
by classes and indices.

## Main definitions and results

* `New.Filling.Fits`: V matches S; this gives the identifications `New.Filling.Fits.ratEquiv`
  (rational points), `New.Filling.Fits.realHomeomorph` (infinite places) and
  `New.Filling.Fits.finiteEquiv` (finite places).
* `New.Filling.Fits.cutBessel`, `New.Filling.Fits.poincareSeries`: a coordinate i of the Bessel
  function, cut off and supported on the coset of a class c, and the series ∑_a φ_a ∑_γ of these,
  a = (c, i).
* `New.Filling.Fits.petersson_poincare`: the Petersson products of translated series are the
  amplitude sums `New.Filling.amplitudeSum` times the volume of the level.
* `New.Filling.Fits.poincareMap`, `New.Filling.Fits.coe_poincareMap`: the series are forms of level
  `New.Filling.stdPrincipalLevel`, linear in φ.
* `New.Filling.Fits.sourceFormCoords`: algebraic forms of level `S.sourceLevel` as vectors of the
  Euclidean space on classes times indices.
* `New.Filling.Fits.finrank_levelSpace_eq_sourceDim`: the dimension of the space of these forms is
  the number of classes times the dimension of the weight, and it is positive.

Notions from other files:
* `New.Filling.besselFn`: W_i(y), the product over the infinite places v of the i_v-th coordinate of
  the local Bessel function W_v at y_v. Only the full (not the cut) function is used: `.full`.
* `New.Filling.classRep`, `New.Filling.classUnipotent`, `New.Filling.classCutoff`: for a class c,
  its representative h_c, the group 𝖴_c(M) of rational unipotent u with h_c⁻¹ u h_c ∈ K(M), and a
  cutoff β_c at the infinite places whose translates under 𝖴_c(M) sum to 1.
* `New.Filling.termsOver`: the rational γ such that h_c⁻¹ γ h_c' lies in K and has reduction s.
* `New.Shape.Form.besselU`: the Bessel unipotent group 𝖴: the isometries of
  `New.Shape.Form.splitGram` T that are block upper unitriangular for the levels
  `New.BesselIndex.level`, so trivial on the middle block.
* X₀ is the hermitian space on κ with the standard form, all signs +1; U(X₀) is its unitary group.

## Relation to the literature

The file also contains known results stated on this proof's data: Poincaré series along a Bessel
subgroup and their unfolding. See `Lib.DiscreteSeries.Bruhat.FloorGroups`.
-/

noncomputable section

section PoincareSeries

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.GRHReadable.Finset _root_.Finset _root_.PiLp

namespace New.Filling

variable {E : Type} {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ}
  [Field E] [CMType E] [HasPrimitiveRoot5040 E] [p : DiscreteSeries.UnitarySignFrame 𝔰 ε]

/-- The hermitian space V, with grading Y, fits the filling data S: the Bessel system of S at each
infinite place v has type (l v, kw v), Y is standardly indexed, and `typeKernel l ε` is an
idempotent kernel. The finite part of the point of V is a finite idele times `toBesselH 𝔰 ↑S.N η`
times `S.latticeBasis` times an integral matrix that reduces to 1 at the chosen places. The element
η is central. -/
structure Fits (S : Filling E 𝔰) (V : Space E 𝔰.BesselIndex ε)
    (l : NumberField.InfinitePlace E → HCParam ε)
    (kw : NumberField.InfinitePlace E → ℕ → ℕ) (Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1))
    (η : Gf E 𝔰.κ) : Prop where
  /-- The Bessel system at each infinite place `v` has type `(l v, kw v)`. -/
  isDiscreteSeriesBessel (v : NumberField.InfinitePlace E) :
    IsDiscreteSeriesBessel (S.besselSystem v) (l v) (kw v)
  /-- The grading `Y` labels the basis of `V` in the standard way, by `besselIndexEquiv`. -/
  index_eq : Y.indexEquiv = 𝔰.besselIndexEquiv
  /-- The kernel `typeKernel l ε` is idempotent. -/
  isIdempotentKernel : IsIdempotentKernel (typeKernel l ε)
  /-- The finite part of the point of `V` is a finite idele times `toBesselH _ ↑S.N η` times
  `S.latticeBasis` times an integral matrix that reduces to 1 at the chosen places. -/
  exists_point_eq : ∃ k : intGL 𝔰.BesselIndex (Ô E),
    (∀ (i : Fin 2) (w : S.chosenPlaces i), intGL.map (reduceAt w) k = 1) ∧
    ∃ u : (𝔸f E)ˣ, V.xFin = u • (toBesselH 𝔰 ↑S.N η).1 * S.latticeBasis * k.1
  /-- The element η commutes with every element of the finite adelic unitary group on κ. -/
  central (a : Gf E 𝔰.κ) : Commute η a

/-- The principal level at the chosen places of S (integral matrices that reduce to 1 there), as an
open subgroup of the finite adelic unitary group in orthonormal local bases. -/
def stdPrincipalLevel (S : Filling E 𝔰) : OpenSubgroup (Gf E 𝔰.BesselIndex) :=
  ⟨levelOf (fun w : Σ i : Fin 2, S.chosenPlaces i ↦ (w.2 : FinPlace E)) ⊥, isOpen_levelOf⟩

namespace Fits

section Series

variable {S : Filling E 𝔰} {V : Space E 𝔰.BesselIndex ε}
  {l : NumberField.InfinitePlace E → HCParam ε} {kw : NumberField.InfinitePlace E → ℕ → ℕ}
  {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ}

variable (X : S.Fits V l kw Y η) (a : S.Classes × S.BesselCoord)
  (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (g : New.G E ε)

/-! ### Identifying the groups of `V` and of `S` -/

section

omit [HasPrimitiveRoot5040 E]

/-- If V fits S, the Gram matrix of V is the rational Gram matrix of S. -/
theorem J_eq_ratGram (X : S.Fits V l kw Y η) : V.J = S.ratGram := by
  -- Compare the two block matrices entry by entry; what is left is arithmetic of the indices.
  simp [Y.gram_eq, X.index_eq, ← ext_iff, gradedGram, Shape.besselIndexEquiv, splitGram, middleGram,
    Fin.rev, Matrix.one_apply, Nat.Prime.ne_zero]
  lia

/-- Let the hermitian space V fit the filling data S, and let x_v be the component of the point
`V.x` at an infinite place v. Then x_vᴴ J x_v is the diagonal matrix of the signs ε, where J is the
Gram matrix of S over ℂ: ϱ hyperbolic pairs around the middle block `S.ratMiddle ℂ`. -/
theorem gram_map_evalInf_point (X : S.Fits V l kw Y η) (v : NumberField.InfinitePlace E) :
    (GeneralLinearGroup.map (evalInf v) V.x).valᴴ * (S.ratMiddle ℂ).splitGram *
      (GeneralLinearGroup.map (evalInf v) V.x).val = signMatrix ε := by
  have h_map : (V.x.valᴴ * V.J.map toAdele * V.x.val).map (evalInf v) =
      (stdForm E ε).map (evalInf v) := by rw [V.gram_point]
  have h_star : V.x.valᴴ.map (evalInf v) = (V.x.val.map (evalInf v))ᴴ :=
    conjTranspose_map _ (by simp [Function.Semiconj])
  simpa [X.J_eq_ratGram, stdForm, signMatrix, mul_assoc, map_splitGram_ratMiddle, h_star]
    using h_map

/-- The homeomorphism from G_∞ onto ∏_v G₁, g_v ↦ d_v⁻¹x_v g_v p⁻¹, with x the point of V,
d_v = `New.Filling.basisScaleGL` and p the chosen unitary sign frame. -/
def realHomeomorph : (NumberField.InfinitePlace E → USign ε) ≃ₜ
    (NumberField.InfinitePlace E → U (𝔰.middleGram (1 : ℂ)).splitGram) :=
  -- At each place `v`, pass to `𝔰.G₁` by the frame `p`, then multiply on the left by
  -- `(S.basisScaleGL v)⁻¹ * V.x * p⁻¹`. Its three factors carry the form of `𝔰.G₁` in turn to that
  -- of `S`, to the diagonal form of signs `ε`, and back.
  Homeomorph.piCongrRight fun v ↦ DiscreteSeries.frameEquiv.symm.toHomeomorph.trans <|
    Homeomorph.mulLeft ⟨(S.basisScaleGL v)⁻¹ * GeneralLinearGroup.map (evalInf v) V.x * p.matrix⁻¹,
      gram_mul_of_gram_eq
        (gram_mul_of_gram_eq (gram_inv_of_gram_eq
          (S.conjTranspose_basisScaleGL_mul_splitGram_mul v))
          (X.gram_map_evalInf_point v))
        (gram_inv_of_gram_eq p.gram_eq)⟩

/-- The isomorphism from the standard finite adelic unitary group onto that of S in the lattice
basis: conjugate by the finite point of V, change to the lattice basis, then conjugate by the
inverse of the image `New.Filling.inclHFin` of η, that is x ↦ ι(η)⁻¹ x ι(η). -/
def finiteEquiv : Gf E 𝔰.BesselIndex ≃* S.GFin :=
  (U.conj V.xFin (by simpa [X.J_eq_ratGram, mul_assoc, map_splitGram_ratMiddle] using
    V.gram_xFin)).trans (S.toLatticeBasis.trans (MulAut.conj (S.inclHFin η)⁻¹))

/-! ### The Poincaré series -/

open scoped _root_.Classical in
/-- For a = (c, i), the function of adelic g equal to β_c(y) W_i(y), y the image of g_∞ under
`New.Filling.Fits.realHomeomorph`, if ψ⁻¹(h_c⁻¹ ι(η)) g_f lies in `New.Filling.stdPrincipalLevel`,
and 0 otherwise; here ψ = `New.Filling.Fits.finiteEquiv`, ι = `New.Filling.inclHFin`, and β_c is the
cutoff of c. -/
def cutBessel (a : S.Classes × S.BesselCoord) (g : New.G E ε) : ℂ :=
  if X.finiteEquiv.symm ((S.classRep a.1)⁻¹ * S.inclHFin η) * g.2 ∈ S.stdPrincipalLevel then
    (S.classCutoff a.1 (X.realHomeomorph g.1)).toReal • S.besselFn .full (X.realHomeomorph g.1) a.2
  else 0

end

/-- The Poincaré series of φ: g ↦ ∑_a φ_a ∑_{γ∈Γ} `New.Filling.Fits.cutBessel` a (γg), where
Γ = `V.Γ` is the group of rational points and a runs over pairs (class, coordinate). -/
@[local simp]
def poincareSeries (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (g : New.G E ε) : ℂ :=
  ∑ a : S.Classes × S.BesselCoord, φ a * ∑' γ : V.Γ, X.cutBessel a (γ * g)

variable {X} [S.IsAdmissible]

/-- For admissible filling data, the cut-off Bessel function of a is measurable on the adelic
group. -/
@[fun_prop]
theorem measurable_cutBessel : Measurable (X.cutBessel a) :=
  .indicator (by fun_prop) S.stdPrincipalLevel.isOpen'.preimage_of_continuous.measurableSet

/-! ### Unfolding and Petersson products -/

variable (X) in
/-- The point ψ⁻¹(ι(η)⁻¹ h_c) of the finite adelic group of V that represents the class c. Here
h_c = `S.classRep c`, ψ = `New.Filling.Fits.finiteEquiv`, ι = `New.Filling.inclHFin`, and η is the
central element of the fit. -/
def classPoint (c : S.Classes) : Gf E 𝔰.BesselIndex :=
  X.finiteEquiv.symm ((S.inclHFin η)⁻¹ * S.classRep c)

end Series

end Fits

end New.Filling

end PoincareSeries

/-!
## Groups of a graded fitting space and source forms in Bessel coordinates

* `New.Filling.Fits.adelicToFin_adelicEquiv_inclX`, `New.Filling.Fits.finiteEquiv_inclX`,
  `New.Filling.Fits.adelicToInf_inclX`: the embeddings of U(X₀) agree.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.SeriesPeriod
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Poincaré map as a Poincaré series of the Bessel function

There are a real point `g₀` and a linear form `t` for which the form `D.poincareAt g₀ t φ`, which
represents the Bessel period of `φ`, is the Poincaré series of the Bessel function; the map
`D.poincare` is defined by such a choice. Pair the series with a form `y` of the conjugate type.
Unfolding gives a sum over the classes `c` of integrals over `U_c \ G(F_∞)`. Insert the integral
formula of the Bessel function, an integral over `R(F_∞)`, and move the quotient by `U_c` to that
variable; the conjugate kernel reproduces `y`, and the sum
`∑_c ∫_{U_c \ R(F_∞)} 𝒲 (s, h_c) y (s g₀, h_c) ds` remains. The period is a multiple of the same
sum, because `[R] / J'` is the disjoint union of the `U_c \ R(F_∞)`.

Notions from other files:
* `S.Fits V l kw Y η`: the space `V` with the grading `Y` and the central element `η` fits the
  filling data `S`; it identifies the adelic group of `V` with that of `S`.
* `h.poincareSeries φ`: the series `g ↦ ∑_a φ_a ∑_{γ ∈ G(F)} h.cutBessel a (γ g)`, where `a` runs
  over the pairs `(c, i)` of a class and a coordinate, and `h.cutBessel (c, i)` is `β_c` times the
  `i`-th coordinate of the Bessel function on `G(F_∞) × h_c J` and zero elsewhere.
* `Y.besselGroup`, `Y.unipotent`, `Y.inclX`: the group `R(𝔸)`, its unipotent radical and the
  inclusion of `H(𝔸)`, the unitary group of the form on the part `𝔰.κ` of the basis;
  `Y.ratBessel` is `R(F)`, `Y.besselReal` is `R(F_∞)`, `Y.besselFin` is `R(𝔸_fin)`, and
  `Y.besselMeasure` computes integrals over `[R] = R(F) \ R(𝔸)`.
* `J = S.stdPrincipalLevel` is the principal level, and `J' = R(𝔸_fin) ∩ J`.
* `h_c = h.classPoint c`, `U_c = S.classUnipotent c`, `β_c = S.classCutoff c`: the image in
  `R(𝔸_fin)` of `c.out * η⁻¹`, with `c.out` the representative of the class `c`; the group of
  rational unipotents `u` with `h_c⁻¹ u h_c ∈ J`; and a weight at the infinite places whose
  translates under `U_c` add up to one. An integral over a quotient by `U_c` is written as an
  integral against `β_c`.
* `h.besselChar`: the character of `R(𝔸)` given by the entries at the simple roots. The hypothesis
  `hj_genericConst` is `ȷ Y.genericConst = -(M ϖ)⁻¹`, with `ȷ = WeilData.j`, `M = S.M`,
  `ϖ = S.deltaE` and `Y.genericConst` the constant of `ψ_U = Y.unipotentChar`; it makes
  `h.besselChar` equal to `ψ_U` on `U(𝔸)`.
* `Y.sourceFn t φ`: the function `𝒲 (u a) = ψ_U (u) t (ǎ_∞⁻¹ φ (a_fin))` on `R(𝔸)`, where `ǎ_∞`
  is the action `conjWeylRep` of the real component `a_∞` of `a`.

## Relation to the literature

Unfolding a Poincaré series against an automorphic form is standard.
-/

noncomputable section

section Fits

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.Function _root_.Function _root_.Fin _root_.Matrix.Fin

namespace New.Filling.Fits

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {ε : 𝔰.BesselIndex → ℤˣ} {l : NumberField.InfinitePlace E → HCParam ε}
  {kw : NumberField.InfinitePlace E → ℕ → ℕ} {V : Space E 𝔰.BesselIndex ε}
  {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ} [DiscreteSeries.UnitarySignFrame 𝔰 ε]

/-! ### Rational points and the character of `R(𝔸)` -/

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ComplexConjugate

/-! ### The points `h_c` and the groups `U_c` -/

/-! ### The Bessel function as an integral over `R(F_∞)` -/

/-! ### The period, class by class -/

variable [WeilData E]

open scoped _root_.Classical in
/-- The weight on `R(𝔸)` that is `β_c (r_∞)` if `r_fin` lies in `h_c J` and zero otherwise, where
`β_c` is the cutoff of the class `c`. -/
def classWeight (h : S.Fits V l kw Y η) (c : S.Classes) (r : Y.besselGroup) : ENNReal :=
  if (h.classPoint c)⁻¹ * (r : New.G E ε).2 ∈ S.stdPrincipalLevel then
    S.classCutoff c (h.realHomeomorph (r : New.G E ε).1)
  else
    0

/-- For each class `c`, the weight `h.classWeight c` on the Bessel group `Y.besselGroup` is a
measurable function. -/
@[fun_prop]
lemma measurable_classWeight (h : S.Fits V l kw Y η) [S.IsAdmissible] (c : S.Classes) :
    Measurable (h.classWeight c) :=
  .indicator (by fun_prop) S.stdPrincipalLevel.isOpen'.preimage_of_continuous.measurableSet

/-! ### The series represents the period -/

end New.Filling.Fits

end Fits

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.GluingMaps
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.DescentPair end GRHReadable.New.DescentPair
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The first factors and the gluing maps

The first factors `φ″_{ϑ,i}` on `V″` are integral away from `Q` and small for `ϑ = 1`, and their
theta series satisfy `c′_ϑ Ξ_{ϑ,i} = c″ 𝖥_i` with functions `𝖥_i` that do not depend on the twist.
Gluing them to forms on `V°` gives the map `glue_ϑ` to forms on `V_j`. Its adjoint, the period,
satisfies `c′_ϑ glue_ϑ* Θ_{j,ϑ} = Θ°`, where `Θ°` does not depend on the twist and is injective,
because products span. The map `glue_ϑ` keeps integrality away from `Q`, is short for `ϑ = 1`, and
takes the image of `Θ°` to forms orthogonal to the false lifts. The comparison operator, an integer
multiple of `glue_ϑ glue_ϑ*`, is built from it in `New.OneLift.LiftVolumeHeight`.

In the code `φ″` is `firstFactor`, `Ξ` is `firstFactorPairing`, `𝖥` is `choiceFn`, `glue_ϑ` is
`glue j ϑ` and `Θ°` is `periodLift`. The integer `M` is `D.M`, its factor `ϖ` is `D.piM`, and `Q` is
the set of places of the twist `ϑ`.

Notions from other files:
* `descentPair ϑ j`: the spaces `W_j` and `V_j` with the characters and levels for the twist `ϑ`;
  `untwistedDescentPair j` is its untwisted form. The diagram of the values of the forms on `V″` is
  `μ⁺` (`colsPlus`), that on `V°` is `μ⁻` (`colsMinus`).
* `ChoiceIndex j`: the choices `i`, each a matrix `Λ` with a class `h♭` and constant rows.
* `FirstFactorIndex j` indexes the basis of `V″`, `D.SecondFactorIndex` that of `V°`, and
  `D.SecondFactorClasses` is the set of classes of `U(V°)` at the level `J (ϖ²)`.
* `goodLift ϑ j`: the theta lift `Θ_{j,ϑ}` from good forms on `W_j` to forms on `V_j`.
* `normalizedDescent`: the descent, which sends a form on `V_j` to a function on `U(W_j)` by pairing
  it with the theta kernel over the classes of `U(V_j)`.
* `weylGauge`, `weylNormSq`: the gauge at a place over `l` and the squared norm of a vector in a
  representation given by a diagram.

## Relation to the literature

Integral forms pairing with a lift to an explicit L-value (pullback, seesaw) are known in the
literature in low rank.

Related work: Böcherer–Dummigan–Schulze-Pillot, Yoshida lifts and Selmer groups, 2012; Y.-S. Lee,
Hida family of theta lift from U(1) to definite U(2), 2024; Prasanna, Integrality of a ratio of
Petersson norms and level-lowering congruences, 2006.
-/

noncomputable section

namespace New.Rows

open _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.ComplexConjugate _root_.GRHReadable.New.Data _root_.GRHReadable.New.WeilData _root_.Submodule _root_.Function.Embedding _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

open _root_.LinearMap _root_.Fintype _root_.GRHReadable.New.LevelPlaces _root_.GRHReadable.New.DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

/-! ### Tuples of forms on `V°`, the splitting and the lattices -/

/-- The values of the forms on `V°`, with the invariant metric. -/
@[implicit_reducible] def SecondFactorFormValues : Type :=
  WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℂ

/-! ### The first factors -/

/-! ### The gluing map and the slices of lifts -/

/-! ### Integrality and size of the gluing map -/

/-! ### Periods of false lifts -/

/-! ### The map `Θ°`, the seesaw identity and the false lifts -/

/-! ### Injectivity of `Θ°` -/

end New.Rows

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.HeckeValues.AlgebraicPartSize
attribute [-instance] _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.Data.CriticalPair end GRHReadable.New.Data.CriticalPair
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Archimedean bounds and heights of squared norms of rank-one theta lifts

This file bounds the absolute values of the conjugates under `Aut(ℂ/K)` of the squared norm `‖φ‖²`
of the lift `φ = New.Data.CriticalPair.trivialLift` of a critical pair for the trivial twist. It
also bounds the conjugates of `New.Data.CriticalPair.integralAlgebraicPart` for flat pairs
(`New.Data.CriticalPair.HasEmptyRow`, `c = z`). A conjugate of the squared norm is a multiple of the
squared norm of the lift for the conjugate character, and this is an `L`-value times explicit
factors. The file shows that flat pairs exist over a given character of weight zero and bounds the
range of the jet degrees of a main pair (`New.Data.CriticalPair.IsMainPair`). It bounds the height
(`New.HeightLe`) of the squared norm of the untwisted lift of a main pair.

## Main definitions and results

* `New.Data.heightLe_norm_trivialLift_sq`: for a main pair, a bound for the height of the squared
  norm of the untwisted lift.
* `New.Data.CriticalPair.norm_map_integralAlgebraicPart_le`: for a flat pair, every conjugate under
  `Aut ℂ` of `integralAlgebraicPart` at the trivial twist has absolute value at most
  `exp (x ^ 34)`.

Notions from other files:
* `New.Data.CriticalPair`: An integer 1 ≤ z ≤ t and a character ν of U(1)(𝔸) of weight −c, z ≤ c(v)
  ≤ 4b, with tame part supported on the chosen places.
* `New.Data.CriticalPair.integralAlgebraicPart`: The product of
  `n_L = chosenGroupOrder * denomBound ^ 2` and the algebraic part `‖φ‖² / N(Q) ^ (2 z - 1)`
  (`New.Data.CriticalPair.algPart`); the first factor of `n_L` clears the orders of automorphism
  groups, the second the denominators of `φ`.

## Relation to the literature

Critical Hecke L-values of CM fields as squared norms of theta lifts from U(1). See
`Lib.SiegelWeil.RallisInner.SharpData` for sources.
-/

noncomputable section

/-! ## Archimedean bounds for the algebraic part of flat pairs -/

/-!
## Galois conjugates of the squared norm of the lift

`New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize` estimates the
absolute values of the conjugates under `Aut(ℂ/K)` of the squared norm of the lift for the trivial
twist. A conjugate of the squared norm is a multiple of the squared norm of the lift for the
conjugate character, and this is an `L`-value times explicit factors.
-/

/-!
## Critical pairs with an empty row and the height of the squared norm of the lift

* `New.Data.exists_hasEmptyRow`: critical pairs with an empty row over a given character of weight
  zero.
* `New.Data.heightLe_norm_trivialLift_sq`: the height of the untwisted value of a main pair.
* `New.Data.CriticalPair.IsMainPair.negWeight_sub_z_mem_Icc`: the range of the jet degrees of a main
  pair.
-/

namespace New.Data

variable {P : Parameters} {D : Data P}

open _root_.Fintype _root_.Real _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Data.CriticalPair _root_.GRHReadable.New.AutChar

lemma CriticalPair.HasEmptyRow.hasLiftRank {p : D.CriticalPair} {n : Type} [Fintype n]
    (h_flat : p.HasEmptyRow n) :
    p.HasLiftRank n :=
  h_flat.2

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.HeckeValues.TwistedValueHeights
attribute [-instance] _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.Data.CriticalPair end GRHReadable.New.Data.CriticalPair
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.LValueData end GRHReadable.New.LValueData
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Heights of ratios of twisted to untwisted Hecke values via rank-one theta lifts

This file builds a test form (`New.DescentPair.IsTestForm`: integral above `ℓ` and orthogonal to the
false lifts) from class sums on four blocks of indices. Its pairing with the lift of a main pair has
small valuation at `ℓ`. With the bound for the denominators of the projections to the line of the
lift, this bounds the valuation of the squared norm of the twisted lift from above. Here
`New.HeightLe c y` says that the family `y ι`, one number for each `ι : ℂ ≃ ℚ̄_ℓ`, has height at
most `c`; the file bounds the heights of inverse ratios of twisted to untwisted Hecke values, with
twists along a family `θ` with `New.Data.IsRegularFamily`.

## Main definitions and results

* `New.Data.exists_isTestForm_le_norm_inner_trivialLift`: at every prime `l` coprime to `ϑ.normQ` of
  a twist `ϑ`, some test form has a pairing of small valuation with the lift
  `New.Data.CriticalPair.trivialLift` of a main pair.
* `New.Data.heightLe_inv_ratio`: the inverse ratios of a main pair have height at most
  `6 denominatorBudget - directionAmount`.
* `New.Data.exists_heckeValueProd_eq_mul_prod_ratio`: the quotient of the Hecke values
  `New.Data.heckeValueProd j` at a twist and at `1` as a product of ratios of L-values.
* `New.Data.heightLe_inv_heckeValueProd_div`: a bound for the height of the inverse of this
  quotient.

Notions from other files:
* `New.Data.CriticalPair`: An integer 1 ≤ z ≤ t and a character ν of U(1)(𝔸) of weight −c,
  z ≤ c(v) ≤ 4b, with tame part supported on the chosen places.
* `New.Data.CriticalPair.integralAlgebraicPart`: The product of
  `n_L = chosenGroupOrder * denomBound ^ 2` and the algebraic part `‖φ‖² / N(Q) ^ (2 z - 1)`
  (`New.Data.CriticalPair.algPart`); the first factor of `n_L` clears the orders of automorphism
  groups, the second the denominators of `φ`.
* `New.Data.CriticalPair.ratio`: The ratio |L(z, (νϑ^s)⁻¹)| / |L(z, ν⁻¹)| for a sign s (by default
  1), without the Euler factors at the level.

The data `D` over the parameters `P` supply the CM field `D.E`, with `f` infinite places and
`D.towerExp` its index in the tower over `K = ℚ(i√d)`, the natural numbers `m`, `k`, `r`, `t`, `M`
and `a`, and the reals `b`, `x`, `x₁` of the bounds. Here `M ^ f` is the norm of the product of the
chosen places, `x` the length of the prime sum, `denominatorBudget = f a log³ b / (m k)` and
`directionAmount` the sum over the infinite places `σ` of `jetSize (κ σ) - primeSum (κ σ) σ`, where
`κ = D.weight`, `jetSize` is the size of a derivative and `primeSum` measures its guaranteed
divisibility.

`P.vacuumScale D.towerExp` scales the vacuum of rank one to integral values, `P.jetScale D.towerExp`
scales Taylor series of theta functions, `modKernel` is the theta kernel given by a function on
matrices modulo an ideal and a polynomial, and `p.rowLengthSum` is `∑ τ, (p.negWeight τ - p.z)`.

## Relation to the literature

Norms of lifts of Hecke characters as L-values, their divisibility via congruences, and divisibility
at inert primes are known from the literature. Related work: Prasanna, Integrality of a ratio of
Petersson norms, 2006; Coates–Liang–Sujatha, Tate–Shafarevich group for elliptic curves with CM II,
2010 (after Katz, 1977); Y.-S. Lee, Hida family of theta lift from U(1) to definite U(2), 2024.
-/

noncomputable section

namespace New.Data

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.IsUltrametricDist _root_.GRHReadable.New.Rows _root_.GRHReadable.New.LValueData _root_.Submodule _root_.GRHReadable.New.Data.CriticalPair _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.AutChar

variable {P : Parameters} {D : Data P}

section ClassSum

variable {n : Type} [Fintype n] [DecidableEq n]
  {X : LValueData D.E n} {m : ℕ} {q : D.CriticalPair}

/-- For a pair `q = (ν, z)` that is flat (`HasEmptyRow`: the character has weight `-z` at every
infinite place, and the index type has `2 z ≥ 4` elements) on `Fin m` and a function `F` on
`U(m)(𝔸_f)` with values in the forms for `X`, this is `D.chosenGroupOrder` times the class sum over
`h` of `d / N(Q) ^ (m - 1) * ⟨1, d • Ξ h⟩ • F h`. Here `Ξ = trivialLift H.hasLiftRank ϑ` is the
normalised lift of `ν ϑ`, `d = q.denomBound`, `N(Q) = ϑ.normQ` is the norm of the modulus of `ϑ`,
and `⟨ , ⟩` is the pairing `gramForm`. -/
def CriticalPair.trivialLiftClassSum (H : q.HasEmptyRow (Fin m)) (ϑ : D.TameChar)
    (F : Gf D.E (Fin m) → X.descentPair.FormV) : X.descentPair.FormV :=
  D.chosenGroupOrder •
    stdClassSum (lValueData H.hasLiftRank ϑ).descentPair.levelGroup fun h ↦
      (q.denomBound / ϑ.normQ ^ (m - 1) *
        gramForm 1 ((q.denomBound : ℂ) • trivialLift H.hasLiftRank ϑ h)) • F h

end ClassSum

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.SeesawIdentity
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.TensorChain end GRHReadable.New.TensorChain
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The seesaw identity and the top of the chain

On the definite space `Y_m`, the integral of a matrix coefficient of a form on `X_m` against a form
on `Y_m` is a multiple of the inner product with the restricted form. To prove the seesaw identity,
we pair `Θ_ξ 𝒫 φ` with a form on `Y_m` and move the Bessel period up the lower chain, one lift at a
time. Each outer integral is a real integral times a weighted sum over the classes `Ω_j`. What
remains is the upper chain for the tensor `φ_ξ`, a multiple of which is the glued tensor of a chain
datum.

Notions from other files:
* `D.spaceY j`, `D.FormY j`: the space `Y_j` of the lower chain and the forms on its unitary group.
* `liftY ϑ j`, `lowerChainUpTo ϑ j`: the theta lift from `Y_j` to `Y_(j+1)` with twist `ϑ`,
  normalised by the index of its level, and the composite of the first `j` lifts.
* `D.poincareAt g t`: the Poincaré map `𝒫` from forms on `X_0` to forms on `Y_0`.
* `Grading`, `unfoldStage`: a grading of a space, with its Bessel group `R`, and the function `𝒲`
  that is left after some steps of unfolding.
* `cutPoints ϑ j`, `cutSum`: the classes `Ω_j` of the finite variables and the weighted sum over
  them.

In the notation of the comments the subscript `ξ` of `Θ_ξ`, `J_ξ` and `φ_ξ` stands for the twist
`ϑ`: `Θ_ξ = lowerChainUpTo ϑ`, `J_ξ(Y_j) = levelY ϑ j`. A `ξ` by itself is the tuple of real parts
of the outer variables. The lattice stabiliser `stdLevel` is written `J°`, and the index
`stdLevelIndex J` is `[J° : J]`. A tame character `ϑ` is an automorphic character of `U(1)` of
weight `0` with a finite set `ϑ.Q` of places (its modulus) outside which its tame part is trivial;
it is a twist if the tame part is nontrivial at every place of `ϑ.Q`. The chosen places, those
dividing `D.piM`, are fixed by the data `D` and do not depend on `ϑ`.

## Relation to the literature

For ramified source forms φ and every twist, the restricted definite chain of lifts of φ, with data
of controlled support and denominators, is a non-zero constant, free of φ and the twist, times the
indefinite chain of lifts of the Poincaré series of φ. The transfer of a Bessel or Fourier–Jacobi
period under one theta lift is known, locally and globally. Related work: B. Wang, Global theta
lifting and periods associated to nilpotent orbits, 2025; Gomez–Zhu, Local theta lifting of
generalized Whittaker models, 2014; Gan–Ichino, The Gross–Prasad conjecture and local theta
correspondence, 2016.

Each period in the seesaw unfolding is a constant times a finite sum over cosets of a small level,
weighted by reciprocals of stabiliser indices that divide powers of the norm of the twist's
conductor. So the coefficients of the definite chain get no new denominators away from the
conductor. Related work: Gross, Algebraic modular forms, 1999; Hsieh–Namikawa, Bessel periods and
non-vanishing of Yoshida lifts modulo a prime, 2015; X. Zhang, Non-vanishing mod p of theta lifts
for (O(2n+1), Mp(4n)), 2022.
-/

noncomputable section

/-! ## Restriction to the definite space `Y_m` at the top of the chain -/

section SeesawTheorem

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.MulAction
namespace New.Data
open _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.Space _root_.GRHReadable.New.TensorChain

section Unfolding

variable {P : Parameters} {D : Data P}

/-! ### Iterated unfolding -/

/-- Forms on `Y_j` of the conjugate type; they are paired with the forms of the lower chain. -/
abbrev ConjFormY (D : Data P) (j : ℕ) : Type :=
  (D.spaceY j).Form (star (typeKernel (D.paramY j) (D.signsY j)))

/-! ### The tensor `φ_ξ` and the seesaw identity -/

end Unfolding

end New.Data

end SeesawTheorem

end
end GRHReadable
end


