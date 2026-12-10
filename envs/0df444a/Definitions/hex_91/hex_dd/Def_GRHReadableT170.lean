-- Prove2me | Definitions.hex_91.hex_dd.Def_GRHReadableT170
-- name    : GRHReadableT170
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:52:23.368912+00:00
-- url     : https://prove2.me/theorems/91dd79e7-21e8-5cb3-84b2-d4e8b5663131
-- title:
--   Definitions bundle GRHReadableT170 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 84 declarations of that development: 40 definitions, 2 inductive types or structures, 2 instances and 40 theorems. The definitions and types are `GRHReadable.New.Data.IsLeftPair`, `GRHReadable.New.Data.IsPathDatum`, `GRHReadable.New.Data.IsProportional`, `GRHReadable.New.Data.IsRamifiedRatio`, `GRHReadable.New.Data.IsReversedPair`, `GRHReadable.New.Data.IsStageCut`, `GRHReadable.New.Data.LastPathFiniteDatum`, `GRHReadable.New.Data.LastPathVector`, `GRHReadable.New.Data.LevelCosets`, `GRHReadable.New.Data.LevelCosets.family`, `GRHReadable.New.Data.LevelCosets.out`, `GRHReadable.New.Data.PeriodTriple`, `GRHReadable.New.Data.TameChar.invAvatar`, `GRHReadable.New.Data.TameChar.zpowOfAuxiliary`, `GRHReadable.New.Data.TransfersPeriods`, `GRHReadable.New.Data.TriangleCoset`, `GRHReadable.New.Data.TriangleForm`, `GRHReadable.New.Data.allowedLoss`, `GRHReadable.New.Data.columnEdge`, `GRHReadable.New.Data.denominatorBudget`, `GRHReadable.New.Data.edgeCharProd`, `GRHReadable.New.Data.filling`, `GRHReadable.New.Data.gradingY`, `GRHReadable.New.Data.gridChar`, `GRHReadable.New.Data.gridHarmonic`, `GRHReadable.New.Data.gridLevelForms`, `GRHReadable.New.Data.gridPeriod`, `GRHReadable.New.Data.leftPairChar`, `GRHReadable.New.Data.liftMove`, `GRHReadable.New.Data.mainPairPoint`, `GRHReadable.New.Data.residueMatrixCount`, `GRHReadable.New.Data.rowEdge`, `GRHReadable.New.Data.signPoint`, `GRHReadable.New.Data.transposedMove`, `GRHReadable.New.Data.triangleKernel`, `GRHReadable.New.Data.tupleAction`, `GRHReadable.New.Data.tuplesOn`, `GRHReadable.New.Data.twistIdele`, `GRHReadable.New.GridPath.edges`, `GRHReadable.New.GridPath.formMap` and 2 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `New.Congruences.GaloisRepresentations.SelmerHypotheses`, `New.Congruences.Selmer.LValueSystems`, `New.Determinant.AuxiliaryForms.DeepLevelPoincarePeriod`, `New.Determinant.AuxiliaryForms.GridFirstColumns`, `New.Determinant.AuxiliaryForms.LastPath`, `New.Determinant.AuxiliaryForms.PathData`, `New.Determinant.AuxiliaryForms.Turns`, `New.Determinant.Chain.Moduli`, `New.Determinant.Chain.TriangleLifts`, `New.Determinant.Twist.FitTwists`, `New.OneLift.ComparisonOperator.ThreeExchanges`, `New.Reduction.Data.LevelAndTwists`, `New.Spanning.Bessel.CutTailBound`, `New.Spanning.Bessel.FillingData`, `New.Spanning.Unfolding.FillingAdmissible`, `New.Spanning.Unfolding.FrameMass`, `New.UpperBound.Divisibility.MarkOperator`, `New.UpperBound.Divisibility.MarkedPrimes`, `New.UpperBound.Divisibility.ValuationAtNonSplitPrimes`, `New.UpperBound.Objects.Columns`, `New.UpperBound.Objects.Parameters`, `New.UpperBound.Objects.Rows`, `New.UpperBound.Seesaw.Cut`, `New.UpperBound.Seesaw.EdgePairEvaluation`, `New.UpperBound.Seesaw.GoodDatum`, `New.UpperBound.Seesaw.LevelIdeles`, `New.UpperBound.Seesaw.NeighbourLattice`, `New.UpperBound.Seesaw.UnfoldingStages`, `New.UpperBound.Size.Estimates`.
--
--   **Imports.** It imports the bundles `GRHReadableT158`, `GRHReadableT159`, `GRHReadableT160`, `GRHReadableT161` and `GRHReadableT162` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT177`, `GRHReadableT178`, `GRHReadableT179`, `GRHReadableT180`, `GRHReadableT181`, `GRHReadableT182`, `GRHReadableT183`, `GRHReadableT184` and `GRHReadableT185`; the statements `GRHReadable.New.Data.HasSmallRatios.heightLe_inv_rpow_mul_prod`, `GRHReadable.New.Data.exists_lowerChain_integral_and_weylNormSq_le`, `GRHReadable.New.Data.exists_transfersPeriods_first_last`, `GRHReadable.New.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt`, `GRHReadable.New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le` and `GRHReadable.New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le`; the proofs of `GRHReadable.New.Data.HasSmallRatios.heightLe_inv_rpow_mul_prod`, `GRHReadable.New.Data.HasSmallRatios.heightLe_inv_rpow_mul_prod_quotientRatio` and `GRHReadable.New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_b8.hex_cc.Def_GRHReadableT158
import Definitions.hex_4a.hex_f4.Def_GRHReadableT159
import Definitions.hex_2a.hex_51.Def_GRHReadableT160
import Definitions.hex_51.hex_f7.Def_GRHReadableT161
import Definitions.hex_1b.hex_4f.Def_GRHReadableT162

section
-- module Solutions.GRHReadable.New.Reduction.Data.LevelAndTwists
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundCastRealCardRowIndexOfR _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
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

/-- For `i ≤ 4 m` one has `log (D.shiftedWeight i σ) ≤ log κ + 1 / x`. -/
lemma log_shiftedWeight_le {i : ℕ} (hi : i ≤ 4 * D.m) (σ : D.Φ) :
    log (D.shiftedWeight i σ) ≤ log (D.weight σ) + D.x⁻¹ := by
  have h_pos : (0 : ℝ) < D.weight σ := HasLogBound.pos D
  have h_pow : D.x ^ 42 ≤ D.weight σ * D.x⁻¹ := D.le_of_hasLogBound
  obtain ⟨h_lower, h_upper⟩ := D.shiftedWeight_mem_Icc hi σ
  rw [log_le_iff_le_exp (h_pos.trans_le h_lower), exp_add, exp_log h_pos]
  calc (D.shiftedWeight i σ : ℝ) ≤ D.weight σ + D.x ^ 42 := h_upper
    _ ≤ D.weight σ * (D.x⁻¹ + 1) := by linarith
    _ ≤ D.weight σ * exp D.x⁻¹ := by grw [add_one_le_exp]

/-- For `j ≤ 2 m` the shifted weight `κ_j = D.liftWeight j σ` is at most `2 b`. -/
lemma liftWeight_le_two_mul_b {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ) :
    (D.liftWeight j σ : ℝ) ≤ 2 * D.b :=
  (D.liftWeight_le_weight_add hj σ).trans (D.weight_add_x_pow_le_two_mul_b σ)

/-- The size of `κ₀ = D.liftWeight 0 σ`: it is at most `2 b`, so at most `exp (2 + log b)`. -/
instance instHasLogUpperCastRealLiftWeightOfNatNatHAddLogB : D.HasLogUpper (D.liftWeight 0 σ) (2 + D.logB) :=
  hasLogUpper_of_le_of_nonneg (D.liftWeight_le_two_mul_b (Nat.zero_le (2 * D.m)) σ)
    (D.liftWeight 0 σ).cast_nonneg

/-- For `j ≤ 2 m` the shifted weight `κ_j = D.liftWeight j σ` has `log κ_j ≤ log κ + 1 / x`, with
`κ = D.weight σ`. -/
lemma log_liftWeight_le {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ) :
    log (D.liftWeight j σ) ≤ log (D.weight σ) + D.x⁻¹ :=
  D.log_shiftedWeight_le (by omega) σ

end New.Data

end Weights

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Columns
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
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

namespace New.Data

/-!
## Kernels of the lifts of source forms, translated data and combinations of chains

* `New.Data.liftKernel`: the kernel of lift j + 1, built from `New.thetaKernel`.
* `New.Data.Translations`, `New.Data.translateDatum`: tuples of translations, and the translated
  vacua they define.
* `New.Data.restrictedChain`: a combination of chains with such data, restricted to `Y_m`.
-/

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

/-- The translations in the support of a chain datum for `ϑ` are admissible for the norm of its
set `Q` of places: times the conjugate of `D.piM` they are integral away from that norm. -/
lemma IsChainDatum.mem_admissibleTranslations {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
    (hΨ : IsChainDatum ϑ Ψ) {x : D.Translations} (hx : x ∈ Ψ.support) :
    x ∈ D.admissibleTranslations ϑ.normQ :=
  Set.inter_subset_left (hΨ.support_subset x hx)

end GoodDatumDefs

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Parameters
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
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

variable {z o i}

/-- The product over the infinite places of the field `D.E` of the chosen joint harmonic
polynomials (`New.jointHarmonic`) for the nodes `(a, b)` and `(i, j)` of grid `z` with offset `o`.
The weights are `D.gridWeight c l`, where `l` gives the centre `±w_{l+1}` of the step and `c` the
rounding. The parameters are negated (`negIf`) if `d` is true, as for the step from `(i, j)` to
`(i + 1, j)` (see `paramsCorrespond_grid`). -/
def gridHarmonic (o : ℕ) (d c : Bool) (l : ℕ) (z : Bool) (a b i j : ℕ) :
    MvPolynomial (NumberField.InfinitePlace D.E × D.GridIndex z i j × D.GridIndex z a b) ℂ :=
  jointHarmonic (D.gridWeight c l (D.GridIndex z a b)) (D.gridWeight c l (D.GridIndex z i j))
    (negIf d (D.gridParam z o a b)) (negIf d (D.gridParam z o i j)) (D.gridSigns z o a b)
    (D.gridSigns z o i j)

/-! ### Ranks and numbers of negative signs -/

/-! ### Gaps, interlacing and sizes of the parameters -/

local grind_pattern liftWeight_add_gap_le => D.liftWeight a τ, D.liftWeight b τ

/-- For `i, j ≤ m` and offset `0`, all entries of the doubled parameter at the node `(i, j)` have
absolute value at most `⌈20 b⌉`, where `b = D.b = exp D.logB`. -/
lemma abs_gridParam_le (hi : i ≤ D.m) (hj : j ≤ D.m) (x : D.GridIndex z i j) :
    |D.gridParam z 0 i j τ x| ≤ ⌈20 * D.b⌉₊ := by
  -- each entry is bounded by `10 * w (2 * m)`
  have h_top : 10 * D.liftWeight (2 * D.m) τ ≤ ⌈20 * D.b⌉₊ := by
    rify
    linarith [D.liftWeight_le_two_mul_b (le_refl (2 * D.m)) τ, Nat.le_ceil (20 * D.b)]
  grw [← h_top, gridParam]
  rcases D.gridBlockEquiv x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind [targetParameter_eq]

/-! ### The centres of a grid and the blocks of its nodes -/

end Nodes

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Rows
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instTraceOne𝔸f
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

namespace New.Data

open _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Seesaw

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-! ### Sizes and places -/

/-! ### Ideles, lattices and spaces -/

/-- For `j < D.m` the Gram matrix of `Y_j` is `gradedGram`: the identity on `X_j` and antidiagonal
on a string of `2 ϱ + 1 - j` further vectors, with entries `1` except for `-N` at the middle vector
if there is one. -/
lemma spaceY_gram_eq (hj : j < D.m) :
    (D.spaceY j).J = gradedGram (D.indexEquivY j hj) (D.N : D.E) :=
  ((D.exists_space_isStd_of_le_and_gram_eq_of_lt j).choose_spec.right hj).left

/-- For `j < D.m` the lattice basis `xFin` of `Y_j` is `gradedLatticeBasis` times a matrix `k` in
`intGL`, invertible over the integral finite adeles `Ô`, whose reduction (`reduceAt`) at each chosen
place is `1`. -/
lemma exists_spaceY_xFin_eq (hj : j < D.m) :
    ∃ k : intGL (D.Y j) (Ô D.E),
      (∀ x : Σ i : Fin 2, D.ChosenPlace i, intGL.map (reduceAt (D.chosenPlace x)) k = 1) ∧
      (D.spaceY j).xFin.val =
        gradedLatticeBasis (D.indexEquivY j hj) D.ideleA D.piNIdele (D.latticeScale j) *
          (k : GL (D.Y j) (𝔸f D.E)).val :=
  ((D.exists_space_isStd_of_le_and_gram_eq_of_lt j).choose_spec.right hj).right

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

/-!
## Harish-Chandra parameters on the seesaw spaces and descent pairs

* `New.Data.isHCParam_paramY`: the parameters on Y_m are those of the weight of the algebraic forms
  on this space.

Parameters are doubled so as to be integers.
-/

section Parameters

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Fintype _root_.GRHReadable.New.Exchange

attribute [-grind] m_even

end Parameters

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.GaloisRepresentations.SelmerHypotheses
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.instTraceOne𝔸f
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

lemma _root_.GRHReadable.New.Data.algebraMap_mem_cycloField (x : D.E) :
    algebraMap D.E Ω x ∈ cycloField D.cyclotomicConductor :=
  Subtype.prop (P.toCycloField x)

/-! ### The Galois group and the bad places -/

variable {D ℓ}

variable [PadicIso ℓ]

/-! ### Avatars and the cyclotomic character -/

/-- The ℓ-adic avatar, through ι, of the base change to E of ϑ⁻¹: a character of the absolute
Galois group of E with values in ℚ̄_ℓ. Here ι is the isomorphism of ℂ with ℚ̄_ℓ that the instance
`New.PadicIso ℓ` fixes. -/
noncomputable def _root_.GRHReadable.New.Data.TameChar.invAvatar (ϑ : D.TameChar) : AbsGal D →* PadicAlgCl ℓ :=
  (coeHom (PadicAlgCl ℓ)).comp (ϑ.hasWeight.inv.toAlgebraic 0 0).avatar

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
-- module Solutions.GRHReadable.New.Determinant.Twist.FitTwists
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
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

/-!
## Lifts, ramified pairs, main pairs and regular families

Valuations at `ι : ℂ ≃ ℚ̄_ℓ` are written as norms: `v_ι (y) ≥ -β_ℓ` reads `‖ι y‖ ≤ exp β` with
`β = β_ℓ log ℓ`.
-/

section FitTwists

open _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Selmer

variable {P : Parameters} (D : Data P)

/-- The bound `denominatorBudget = f a log³ b / (m k)` for the sum over all primes of the
logarithmic denominator bounds. The numerator is `D.errorUnit`, with `f` the number of infinite
places of `E`, `b` the weight scale of the data and `a = x b` for `x` the length of the prime sum;
`m` is the number of lifts and `k = r + 1 - m`. -/
noncomputable abbrev denominatorBudget : ℝ := D.errorUnit / (D.m * D.k)

end FitTwists

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Size.Estimates
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Numerical inequalities between the parameters of the data

This file proves explicit identities and inequalities between the parameters of the data `D`,
which are used to bound heights and indices. It groups the von Mangoldt sum prime by prime,
bounds the rows of the diagrams and the size of jets, computes the norm of `D.piMBar`, bounds the
number of classes at levels that contain a principal level, and bounds the sum of the allowed
losses. Here `s_p(y, σ)` is `New.Data.localPrimeSum p y σ`, and `κ(τ)` is the weight `D.weight τ`
of an infinite place `τ` (not the column count `D.columnCount τ h`).

## Main definitions and results

* `New.Data.localPrimeSum_eq_tsum`, `New.Data.primeSum_eq_sum_localPrimeSum`: the local sum at `p`
  as a sum over the powers of `p`, and the von Mangoldt sum `New.Data.primeSum` grouped prime by
  prime.
* `New.Data.card_stdClasses_le_exp_mul_log`, `New.Data.card_stdClasses_le_exp`: bounds for the
  number of classes of the definite unitary group at a level `K` that contains a given principal
  level.
* `New.Data.sum_allowedLoss_mul_log_le`: the losses `New.Data.allowedLoss p`, weighted by `log p`,
  add up to at most `New.Data.errorUnit`.

Notions from other files:
* `New.StdClasses K`: the double cosets `Γ \ G_f / K` of the finite adelic unitary group `G_f` of
  the form `∑ x_i \bar x_i` by its rational points `Γ` and a subgroup `K`.
* `New.Data`: the parameters `x`, `x₁`, `a`, `b`, `m`, `N`, … of the construction; `D.E` is its CM
  field, which contains `P.K = ℚ(√-d)` and has `D.f` infinite places.
* `New.Data.loss`: `f a (log b)² / p`, times `m` if `p ≡ ±1` mod `m`.

## Relation to the literature

See `Lib.Adelic.Reduction.FiniteVolume` for sources. See
`New.UpperBound.Divisibility.LocalDivisibility` for related work.
-/

noncomputable section

section SizeEstimates

namespace New.Data

open _root_.GRHReadable.Nat _root_.Nat _root_.ArithmeticFunction _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.NumberField _root_.GRHReadable.New.Space _root_.NeZero _root_.GRHReadable.Subgroup _root_.Subgroup

variable {P : Parameters} (D : Data P)

/-! ### The von Mangoldt sum, prime by prime -/

/-! ### Rows of the diagrams, the norm of `piMBar` and the size of jets -/

/-! ### Class counts -/

/-! ### The sum of the allowed losses -/

/-- The allowed loss at `p`: it is `2 · D.loss p` for a non-split prime `p < x₁`, else `2 m f b` if
`p` is the level `N`, and `0` otherwise. -/
def allowedLoss (p : ℕ) : ℝ :=
  if p ∈ D.smallNonsplitPrimes then 2 * D.loss p else if p = D.N then (2 * D.m * D.f * D.b : ℝ) else
    0

lemma allowedLoss_nonneg (p : ℕ) : 0 ≤ D.allowedLoss p := by
  unfold allowedLoss loss
  positivity

end New.Data

end SizeEstimates

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.ThreeExchanges
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Three exchanges: the carrier, the third exchange and its left side as a theta series

The exchange identity (`New.Rows.exists_mul_stdClassSum_eq_integral_modKernel`) is applied three
times, until only a number is left of the twist. The first two exchanges evaluate a class sum of
twisted square kernels on the space S of signature (2m, m) as a multiple of the carrier φ° =
`New.Rows.carrierForm`, the theta lift of the constant function 1 from the definite group U(0, m) to
U(S). The third exchange equates a multiple of a double class sum of kernels with 𝖥_i =
`New.Data.choiceFn j i`, the function on U(W_j) given by the integral of the carrier against a theta
kernel. The modulus of the product of the three constants is given by the product Γ_j of Hecke
values at three pairs (ν, z) of a character and an integer.

Letters: the twist is ϑ, υ = `upsilonU1` is the splitting character on U(1), and I_m = E^m is the
standard definite space of rank m.

## Main definitions and results

* `New.Data.exchangePair`: three pairs for each `1 ≤ j ≤ m`, indexed by `none` and the two signs.
* `New.Data.heckeValueProd`: the product `Γ_j` of the values `Exchange.lValueProd` at the inverses
  of the characters of these pairs, twisted by a tame character or its inverse. It is not divided by
  its value at the trivial twist.
* `New.Rows.exists_mul_stdClassSum_eq_carrierForm`, from the first two exchanges: for even `m` and a
  character c of weight 0 that is tame for (𝔪, χ), the carrier is a constant γ of known size times a
  class sum of `New.Rows.carrierCoeff` times a theta kernel twisted by χ∘det.
* `New.Rows.carrierForm_mem_rapidOfLevel_and_isAdelicHol`: for even `m`, if there is a tame
  character of weight 0, the carrier lies in `New.Rows.rapidOfLevel` for every level. So it has full
  level and is rapidly decreasing. It is also holomorphic.
* `New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn`,
  `New.Data.thirdExchangeLeftSide_eq_kernelClassSum`: a number times a double class sum of kernels
  is 𝖥_i, and this double sum is a theta series on U(W_j).

Notions from other files:
* `New.Data.chiM`, `New.Data.chiMLocal`: a fixed character χ of U(1)(𝔸) of weight 0 and its tame
  part ω, which is trivial off the chosen places and has order greater than 8m at each of them.
* `New.Data.goodForms`: The good forms on V: the image of the idempotent e₀ of ℂ[𝖦] acting on forms
  of principal level at the chosen places above p₀ and p₁.
* `New.Data.signsW`: Signs ±1 on the indices i in `New.Data.RowIndex` for W_j: −1 when
  `New.Data.basisNumber`(i) ≥ `New.Data.posRank` j, and +1 otherwise.
* `New.Rows.IsAdelicHol`: For every adelic g, the function h ↦ F(g·(h,1)) on the archimedean group
  is holomorphic of the given weight for the given order (`New.IsHolOfWeight`).
* `New.Data.kernelWeight`: The weight `New.staircaseWeight` on W_j for the pair (W_j, V°).

## Relation to the literature

The twisted theta kernel of an indefinite and a definite unitary group of equal rank, summed against
an explicit form, is a non-zero multiple of one fixed non-zero holomorphic, rapidly decreasing form
of level one, for even m. The factor has modulus given by Hecke L-values, so the twist survives only
as a number. Non-vanishing and holomorphy of the stable-range theta lift of a character are known in
the literature. Related work: J.-S. Li, Non-vanishing theorems for the cohomology of certain
arithmetic quotients, 1992; Gan–Qiu–Takeda, The regularized Siegel–Weil formula, 2014; T. Yang,
Theta liftings and Hecke L-functions, 1997.

The theta kernel of two definite unitary groups of the same even rank 2e with determinant data,
summed over the classes of one group, is a non-zero constant whose modulus, up to a fixed factor and
conductor norms, is a product of Hecke L-values at 1,…,e. This is the first step in turning the
twist into a number. It is Rallis's formula at equal rank 2e for a character, whose central value
folds by the functional equation into Hecke L-values at 1,…,e and a conductor power, with the
ramified local data computed explicitly. Related work: Yamana, L-functions and theta correspondence
for classical groups, 2014; C. Li, Geometric and arithmetic theta correspondences (§2.4–2.5), 2024;
Yang, Theta liftings and Hecke L-functions, 1997.

See `New.OneLift.ComparisonOperator.FirstFactors` and `New.OneLift.ComparisonOperator.ProductsSpan`
for related work.
-/

noncomputable section

/-!
## Pairs (ν, z) of the three exchanges and the products Γ_j of Hecke values

A pair (`New.Data.CriticalPair`) consists of a character `ν` of `U(1)(𝔸)` of weight `-c` whose tame
part `ψ` is trivial off the chosen places, and an integer `1 ≤ z ≤ t`, with `z ≤ c v ≤ 4 b` at every
infinite place `v`.
-/

namespace New.Data

open _root_.GRHReadable.New.WeilData

variable {P : Parameters} (D : Data P)

/-- The point `z_±` of the pair of sign `s`: it is `m` for `s = 1` and `m / 2` for `s = -1`. -/
def signPoint (s : ℤˣ) : ℕ := if s = 1 then D.m else D.m / 2

/-- The number `z_* = 7 (m / 2) + k / 2`, the point of the pair of the third exchange. Here
`k = r + 1 - m` is the rank of the source. -/
def mainPairPoint : ℕ := 7 * (D.m / 2) + D.k / 2

/-- The rank `k` of the source satisfies `k + 6 ≤ t`, for `t = 5 r`. -/
lemma k_add_six_le_t : D.k + 6 ≤ D.t :=
  (Nat.add_le_add_right D.k_le_r 6).trans D.r_add_six_le_t

lemma signPoint_mem_Icc (s : ℤˣ) : D.signPoint s ∈ Set.Icc 1 D.t := by
  grind [signPoint, D.ten_thousand_le_m, D.hundred_mul_m_le_k, D.k_add_six_le_t]

/-- The point `z_* = D.mainPairPoint`, the point of the pair of the third exchange, lies in the
closed interval from `1` to `t = 5 r`. -/
lemma mainPairPoint_mem_Icc : D.mainPairPoint ∈ Set.Icc 1 D.t := by
  grind [mainPairPoint, D.ten_thousand_le_m, D.hundred_mul_m_le_k, D.k_add_six_le_t]

variable {D} (j : D.LiftIndex)

/-- For a lift index `j`, that is `1 ≤ j ≤ m`, the weight `D.liftWeight j v` of the character of
the `j`-th lift at an infinite place `v` is at most `4 b`, where `b = D.b` is the real number
`exp D.logB` of the data. -/
lemma liftWeight_le_four_mul_b (v : D.Φ) : D.liftWeight j v ≤ 4 * D.b := by
  have hb_pos : 0 < D.b := Real.exp_pos D.logB
  linarith [D.liftWeight_le_two_mul_b (j := j) (by grind) v]

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.MarkedPrimes
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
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

/-! ## Existence and properties of marked sets above a non-split prime -/

section MarkedPrimes

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Parameters _root_.Real _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

variable {P : Parameters} {D : Data P} {p : ℕ} [hq : Fact p.Prime]

variable (D) [PadicPlace p]

/-! ### Induced primes and the existence of a marked set -/

variable {D} {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

/-- Let `p` be an exceptional prime: `(p/d) = -1`, `p ≢ ±1` modulo `m`, and the order `o₀` of `-p`
modulo `q₀` is odd and at most `r = ceilLogLifts p`, the least number with `m ≤ p ^ r`. Then the
properties of `New.Data.HasExceptionalOrbits` hold: `o₀ ≤ r ≤ l₀`, the least power of `3` above
`27 s` with `2 ^ s = m ^ 22`. The order `o` of the place named by `-p` is a multiple of `m`. The
prime `w_τ = inducedPlace τ` of `E` above `p` induced by an infinite place `τ` has absolute norm
`p ^ o` and differs from its conjugate, which is induced by `(-p ^ e) τ` for odd `e`. The places
that induce `w_τ` or its conjugate are the `(-p) ^ i τ`. -/
theorem IsExceptional.hasExceptionalOrbits (h : D.IsExceptional p) :
    D.HasExceptionalOrbits p where
  odd_o₀ := h.odd_o₀
  o₀_le_ceilLogLifts := by grind [IsExceptional]
  ceilLogLifts_le_l₀ := ceilLogLifts_le_l₀
  m_dvd_orderOf := h.m_dvd_orderOf
  q_inducedPlace τ := h.q_eq_pow_orderOf (D.p_mem_inducedPlace τ)
  inducedPlace_neg_pow_mul τ _ he := D.inducedPlace_neg_pow_mul_of_odd h.chiK_eq_neg_one he τ
  star_ne τ := h.star_ne (D.p_mem_inducedPlace τ)
  eq_or_star_iff := inducedPlace_eq_or_star_iff h.chiK_eq_neg_one

/-! ### Properties of marked sets -/

/-! ### Collisions and full marks -/

end MarkedPrimes

/-! ## The cost of the low columns at the places inducing `Λ` -/

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.LValueSystems
attribute [-instance] _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.instTraceOne𝔸f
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

omit [PadicIso ℓ] in
/-- The power `τ ^ δ` of a tame character `τ`, as a tame character of modulus `I`, where `I` is an
auxiliary set outside which the residue characters of `τ` are trivial. -/
noncomputable abbrev _root_.GRHReadable.New.Data.TameChar.zpowOfAuxiliary (τ : D.TameChar) (δ : ℤˣ)
    {I : Finset (FinPlace D.E)} (hI : IsAuxiliary (badPlaces D ℓ) I)
    (hτ : ∀ v : FinPlace D.E, v ∉ I → τ.tamePart v = 1) : D.TameChar :=
  tameCharOfAuxiliary I hI (⟨(τ.toAutChar, τ.tamePart), τ.hasWeight, hτ⟩ ^ δ.1)

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.DeepLevelPoincarePeriod
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDecidablePredNatMemSetPartnerExponents _root_.GRHReadable.New.instDecidablePredNatMemSetPositivePartnerExponents _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Steep parameters of Y₀ and Ỹ^0_0; periods of Poincaré series of deep level

At every infinite place, the parameter of `Y₀` and minus the parameter of `Ỹ^0_0 = Y₀ ⊕ E ẽ` are
steep in the sense of `New.DiscreteSeries.IsSteep`. Separately, at deep level the period over `V`
of a Poincaré series on `V ⊕ ⟨1⟩` is approximated by the term of the identity coset.

## Main definitions and results

* `New.Data.exists_isSteep`: for one numbering of the indices, the parameter of `Y₀` (`z = false`)
  and minus that of `Ỹ^0_0` (`z = true`) satisfy `New.DiscreteSeries.IsSteep` at every infinite
  place `τ`. That is, the highest weight `New.HCParam.lowestKType` of the lowest `K`-type vanishes
  on a block of indices of sign `+`. On the other indices the signs alternate and it decreases
  strictly within `[-3B, -B]`, `B = D.liftWeight 0 τ`. `New.Data.gridSigns` gives the signs and
  `New.Data.gridParam` twice these parameters.
* `New.Exchange.poincareKernel`: the function whose translates a Poincaré series sums. Its real
  factor here is `New.Exchange.translatedCoeff`, a translated product of matrix coefficients.
* `New.Space.IsLastColumn`: a rational vector of `V ⊕ ⟨1⟩` is the last column of a group element
  `γ`, that is, the vector `γ ẽ` for the last basis vector `ẽ`. Last columns index the cosets, and
  `New.Space.IsLastColumn.le_norm_archCoords_sub` separates them.
* `New.Exchange.norm_poincare_period_sub_le`: at deep level the period equals the term of the
  identity coset up to a small error.

Notions from other files:
* `New.Data.Φ`: the set of infinite places of the field `E` of the data `D`. Also, `D.ϱ` is the
  number of hyperbolic planes of `Y₀`, `D.InitIndex 0` the set of basis indices of `X₀` other than
  the last and `D.GridIndex z 0 0` the index set of `Y₀` or `Ỹ^0_0`.
* `Φ w` in the bounds `R ≤ ‖Φ w a‖`: the complex embedding of `E` at the infinite place `w`.
* `V.move x`, `vecAtPoint`, `archCoords`: the space `V` at the point `x` of the adelic group, the
  adelic coordinates of a rational vector there, and their infinite part as a Euclidean vector.
* `New.Data.liftWeight`: the number `κ_j(σ) = κ(σ) + (j + 1/2) Δ` at the infinite place `σ`, where
  `κ` is `D.weight`, `Δ = D.gap` the gap and `D.halfGap` half the gap.
* `New.GInf E s`: the product of one copy `New.USign s` of the complex unitary group `U(diag s)`
  for each infinite place of `E`. For an integer vector `l : New.HCParam s`, read as twice a
  Harish-Chandra parameter, `l.dsCoeff` is the Flensted-Jensen matrix coefficient on `U(diag s)`,
  and `l.HasLargeGap A` says that `l` has gap at least `500 n ^ 3 + A`, for `n` the rank.
* `New.signedSpace E s`: the standard space with matrix `diag(s)`; it needs a primitive root of
  unity of order `5040` in `E` (`New.HasPrimitiveRoot5040`).
* `New.Space.Γ`, `New.Space.quotMeasure`: the rational points of a hermitian space `V` inside the
  adelic unitary group `G E s`, and the measure on a fundamental domain for them.
* `New.principalLevel`: the finite adelic integral points congruent to `1` modulo an element `a`
  of the ring of integers of `E`.
-/

/-! ## Steepness of the discrete series parameters at infinite places -/

section SteepParameters

local grind_pattern New.Data.liftWeight_add_gap_le => D.liftWeight a τ, D.liftWeight b τ

/-- At an infinite place `τ`, let `ν` number the indices `D.GridIndex z 0 0` of the node `(0, 0)` of
the grid `Y` (`z = false`) or `Ỹ`, sending an index `y` to `i = ν y`. Assume its doubled parameter
`D.gridParam z 0 0 0 τ y` is `2 (D.targetParameter τ i) + z.toNat`. Assume its sign
`D.gridSigns z 0 0 0 y` is `entrySign 0 0 (i + 1 - k)`: `+` on the first `k - 1` entries (the near
entries, `i + 1 < k`; `k = D.k` is the rank of the source) and alternating on the others. Let `L` be
`2 (D.targetParameter τ i) + z.toNat` minus twice the weight of the lowest `K`-type at `y`, and let
`N = D.r + z.toNat` be the number of indices. Then `|L| ≤ N`. At a near entry,
`L + N = N + min N k - 1 - 2 i - (N - k) % 2`. -/
lemma New.Data.abs_targetParameter_sub_lowestKType_le_and_eq {P : Parameters} (D : Data P)
    {z : Bool} {τ : D.Φ} {ν : D.GridIndex z 0 0 ≃ Fin (D.r + z.toNat)}
    (h_entry : ∀ x : D.GridIndex z 0 0,
      D.gridSigns z 0 0 0 x = entrySign 0 0 (ν x + 1 - D.k) ∧
      D.gridParam z 0 0 0 τ x = 2 * D.targetParameter τ (ν x) + z.toNat)
    (y : D.GridIndex z 0 0) :
    let L : ℤ := 2 * D.targetParameter τ (ν y) + z.toNat - 2 * (D.gridParam z 0 0 0 τ).lowestKType y
    let N : ℕ := D.r + z.toNat
    |L| ≤ N ∧ (ν y + 1 < D.k → L + N = ↑(N + N ⊓ D.k - 1 - 2 * ν y - (N - D.k) % 2)) := by
  -- `L` counts the entries below entry `ν y` minus those above, with the opposite count for the
  -- entries of the opposite sign. Induction on `N` computes it: a far entry lies below every near
  -- one, as `D.liftWeight 0 τ` is large against the gap, and far signs alternate.
  intro L N
  let count (a i : ℕ) : ℤ :=
    (if D.targetParameter τ i < D.targetParameter τ a then 1
      else if D.targetParameter τ a < D.targetParameter τ i then -1 else 0) *
    (if (i + 1 - D.k) % 2 = (a + 1 - D.k) % 2 then 1 else -1)
  have h_sq_le : D.gap ^ 2 ≤ D.liftWeight 0 τ := D.nat_le_of_hasLogBound
  have h_count (M a : ℕ) : |∑ i ∈ Finset.range M, count a i| ≤ M ∧ (a + 1 < D.k →
      ∑ i ∈ Finset.range M, count a i + M = ↑(M + M ⊓ D.k - 1 - 2 * a - (M - D.k) % 2)) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      grind (splits := 20) [targetParameter_eq]
  -- `entrySign 0 0 i` depends only on the parity of `i`
  have h_sign (i i' : ℕ) : entrySign 0 0 i = entrySign 0 0 i' ↔ i % 2 = i' % 2 := by
    have h_ne : (-1 : ℤˣ) ≠ 1 := by decide
    rw [entrySign_eq_ite, entrySign_eq_ite]
    grind
  have h_L : L = ∑ i ∈ Finset.range N, count (ν y) i := by
    simp only [L, two_mul_lowestKType (hasGap_gridParam ..), twoRho, Finset.card_filter,
      reindex_equiv ν.symm, h_entry, ν.apply_symm_apply, Nat.cast_sum, ← Finset.sum_sub_distrib]
    simp only [ne_eq, h_sign]
    rw [← Fin.sum_univ_eq_sum_range, sub_sub_eq_add_sub, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by grind
  rw [h_L]
  exact h_count N (ν y)

/-- Let `D` be admissible data for the fixed parameters `P`. The parameter of the object `Y₀`
(`z = false`), of rank `D.r`, and minus that of `Ỹ^0_0 = Y₀ ⊕ E ẽ` (`z = true`, one more index),
whose doubles are `D.gridParam z 0 0 0 τ` (offset `0` at the node `(0, 0)`, lift number `0`), are
steep: for one numbering `e` of their indices, at every infinite place `τ`, the sign is `+` and the
weight of the lowest `K`-type is `0` on the block `D.InitIndex 0` of the basis indices of `X₀`
other than the last. On the other `2 ϱ + 2` (and for `Ỹ^0_0` one more) indices, `ϱ = D.ϱ` being the
number of hyperbolic planes of `Y₀`, the signs alternate and the weight decreases strictly within
`[-3 B, -B]`, where `B = D.liftWeight 0 τ` is the weight `κ + Δ / 2` for the weight `κ` and gap
`Δ` of the data. -/
lemma New.Data.exists_isSteep {P : Parameters} (D : Data P) (z : Bool) :
    ∃ e : D.InitIndex 0 ⊕ Fin (2 * D.ϱ + 2 + z.toNat) ≃ D.GridIndex z 0 0,
      ∀ τ : D.Φ, DiscreteSeries.IsSteep (D.gridParam z 0 0 0 τ) (D.liftWeight 0 τ) e := by
  -- Number the indices by `ν`. By `two_mul_lowestKType`, `2 * lowestKType` is the doubled parameter
  -- minus a signed count `L` of the entries below and above. The size of `L` is at most the number
  -- `N` of indices, small against the gaps of the far entries, and `L` cancels the doubled
  -- parameter on the first `k - 1` (near) entries.
  let ν : D.GridIndex z 0 0 ≃ Fin (D.r + z.toNat) := D.gridNumber z
  let e : D.InitIndex 0 ⊕ Fin (2 * D.ϱ + 2 + z.toNat) ≃ D.GridIndex z 0 0 :=
    finSumFinEquiv.trans ((finCongr (by grind [n])).trans ν.symm)
  have he_inl (x : D.InitIndex 0) : (ν (e (.inl x)) : ℕ) = x := by simp [e]
  have he_inr (i : Fin (2 * D.ϱ + 2 + z.toNat)) : (ν (e (.inr i)) : ℕ) = D.n 0 - 1 + i := by
    simp [e]
  refine ⟨e, fun τ ↦ ?_⟩
  have h_entry (x : D.GridIndex z 0 0) :
      D.gridSigns z 0 0 0 x = entrySign 0 0 (ν x + 1 - D.k) ∧
      D.gridParam z 0 0 0 τ x = 2 * D.targetParameter τ (ν x) + z.toNat := by
    cases z <;> aesop (add simp [gridSigns, gridParam, gridNumber])
  -- The far entries of `D.targetParameter τ` are `Δ / 2 - κ_j` with `j ≤ Δ`, and `κ_j` lies between
  -- `B = D.liftWeight 0 τ` and `D.liftWeight D.gap τ ≤ 2 * B`.
  have h_sq_le : D.gap ^ 2 ≤ D.liftWeight 0 τ := D.nat_le_of_hasLogBound
  have h_far : D.liftWeight D.gap τ ≤ 2 * D.liftWeight 0 τ := by grind
  have h_count (y : D.GridIndex z 0 0) :
      let L : ℤ :=
        2 * D.targetParameter τ (ν y) + z.toNat - 2 * (D.gridParam z 0 0 0 τ).lowestKType y
      let N : ℕ := D.r + z.toNat
      |L| ≤ N ∧ (ν y + 1 < D.k → L + N = ↑(N + N ⊓ D.k - 1 - 2 * ν y - (N - D.k) % 2)) :=
    D.abs_targetParameter_sub_lowestKType_le_and_eq h_entry y
  -- The signs come from `h_entry`. Then `h_count` gives `lowestKType = 0` on the near entries, and
  -- on the far entries `lowestKType` strictly decreasing and within `[-3 * B, -B]`.
  refine ⟨fun x ↦ ?_, fun i ↦ ?_, fun x ↦ ?_, fun i i' h_lt ↦ ?_, fun i ↦ ?_⟩
  · grind [entrySign_eq_ite]
  · rw [neg_one_pow_eq_ite]
    grind [entrySign_eq_ite]
  · grind [targetParameter_eq, Bool]
  · grind [targetParameter_eq, Bool]
  · have h_mem : -(3 * D.liftWeight 0 τ : ℤ) ≤ (D.gridParam z 0 0 0 τ).lowestKType (e (.inr i)) ∧
        (D.gridParam z 0 0 0 τ).lowestKType (e (.inr i)) ≤ -(D.liftWeight 0 τ : ℤ) := by
      grind [targetParameter_eq, Bool]
    rw [Set.mem_Icc, neg_mul]
    exact_mod_cast h_mem

end SteepParameters

/-!
## Periods of Poincaré series of deep level

The cosets are indexed by their last columns. The last columns of those that meet the level
condition are well separated, so a packing bound controls the sum of the terms other than that of
the identity.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.PathData
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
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

/-- The character of U(1)(𝔸) of an edge of index `l` at an end of index type `n`. Write
`μ = D.untwistedLiftChar (l + 1)`, so that `D.liftChar ξ (l + 1) = μ ξ` for a tame character `ξ`,
and `υ = WeilData.upsilonU1` for the splitting character restricted to the norm-one ideles. For a
vertical edge (`c = true`) the character is `μ ϑ ^ (l + 1) υ ^ ⌊card n / 2⌋`. For a horizontal edge
(`c = false`) it is `μ υ ^ ⌈card n / 2⌉`, without twist. -/
def gridChar : AutChar D.E :=
  D.liftChar (bif c then ϑ.pow (l + 1) else TameChar.one) (l + 1) *
    WeilData.upsilonU1 ^ ((card n + (!c).toNat) / 2)

/-- The forms of level `𝔟`, the principal level of `New.Data.gridLevelGen`, at the node
`(true, 0, i)`, the space `Ỹ^i_0`. For `i = m` these are the forms at the start of every path. -/
abbrev gridLevelForms (i : ℕ) :
    Submodule ℂ (Form (E := D.E) (gridSpace 0 true 0 i) (gridKernel true 0 i true)) :=
  levelSpace ((D.gridSpace 0 true 0 i).formRep (D.gridKernel true 0 i true))
    (principalLevel (D.GridIndex true 0 i) D.gridLevelGen)

/-! ### Edges and identifications of spaces -/

/-! ### Transposed lifts and lifts -/

variable {ϑ}

/-- The transposed theta lift (`New.Exchange.modTransposedLift`) from forms at `(a, b + 1)` to forms
at `(a, b)` in grid `z`, for the characters `gridChar ϑ (!z) b`. Its Schwartz datum is the indicator
of the matrix `y` modulo `𝔪` at the finite places, and at the infinite places it is given by the
joint harmonic polynomial `gridHarmonic` of the two nodes. -/
def transposedMove
    (y : Matrix (D.GridIndex z a (b + 1)) (D.GridIndex z a b) (gridModulus ϑ).ResidueRing) :
    D.GridForm z a (b + 1) →ₗ[ℂ] D.GridForm z a b :=
  modTransposedLift (D.gridSpace 0 z a b) (D.gridSpace 0 z a (b + 1)) (gridChar ϑ (!z) b)
    (D.gridHarmonic 0 false (!z) b z a b a (b + 1))
    (Pi.single y 1) (D.gridKernel z a (b + 1) true) (D.gridKernel z a b true)

/-- The theta lift (`New.Exchange.modLift`) from forms at `(a, b)` to forms at `(a + 1, b)` in grid
`z`, for the characters `gridChar ϑ z a`. Its Schwartz datum is the indicator of the matrix `y`
modulo `𝔪` at the finite places, and at the infinite places it is given by the joint harmonic
polynomial `gridHarmonic` of the two nodes. -/
def liftMove
    (y : Matrix (D.GridIndex z (a + 1) b) (D.GridIndex z a b) (gridModulus ϑ).ResidueRing) :
    D.GridForm z a b →ₗ[ℂ] D.GridForm z (a + 1) b :=
  modLift (D.gridSpace 0 z a b) (D.gridSpace 0 z (a + 1) b) (gridChar ϑ z a)
    (D.gridHarmonic 0 true z a z a b (a + 1) b)
    (Pi.single y 1) (D.gridKernel z a b true) (D.gridKernel z (a + 1) b true)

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

open scoped _root_.Classical in
/-- The tuples of matrices, one for each edge in `w`, extended by zero to the other pairs. -/
def tuplesOn (w : Finset (GridNode × GridNode)) : Finset (EdgeTuple ϑ) :=
  univ.image (updateFinset (0 : EdgeTuple ϑ) w)

variable {ϑ}

variable {w : Finset (GridNode × GridNode)} {S : EdgeTuple ϑ}

/-- The action of a family `g` of invertible matrices at the nodes on tuples: the matrix at the edge
from `p` to `q` becomes `(g q)⁻¹ * S (p, q) * g p`. -/
def tupleAction (g : NodeFamily ϑ) (S : EdgeTuple ϑ) : EdgeTuple ϑ :=
  fun e : GridNode × GridNode ↦ ((g e.2)⁻¹).val * S e * (g e.1).val

/-- The factor in the action on functions of the matrices of the edges `w`: the product over the
edges from `p` to `q` of the characters `New.Data.edgeChar` at `det (g q) / det (g p)`. -/
def edgeCharProd (g : NodeFamily ϑ) (w : Finset (GridNode × GridNode)) : ℂ :=
  ∏ e ∈ w, (edgeChar ϑ e).toUnitHom ((g e.2).det / (g e.1).det)

/-- A function `Ψ` of tuples of matrices is a path datum for a set `w` of edges if it depends on the
matrices at `w` only, is fixed by the action of admissible families twisted by the characters of the
edges (`New.Data.edgeCharProd`), vanishes unless the vertical edges carry matrices with left
inverses, and has as values sums of at most `N` roots of unity. -/
structure IsPathDatum (N : ℕ) (w : Finset (GridNode × GridNode)) (Ψ : EdgeTuple ϑ → ℂ) : Prop where
  /-- `Ψ` is a function of the matrices of the edges in `w`. -/
  dependsOn : DependsOn Ψ w
  /-- (i) Admissible families fix `Ψ`, up to the factor `New.Data.edgeCharProd`. -/
  invariant (g : NodeFamily ϑ) (hg : IsAdmissibleFamily g) (S : EdgeTuple ϑ) :
    edgeCharProd g w * Ψ (tupleAction g S) = Ψ S
  /-- (ii) `Ψ` vanishes unless the matrices of the vertical edges are split injective. -/
  hasLeftInv (S : EdgeTuple ϑ) (hS : Ψ S ≠ 0) :
    ∀ e ∈ w, IsVerticalEdge e.1 e.2 → HasLeftInv (S e)
  /-- (iii) The values of `Ψ` are sums of at most `N` roots of unity. -/
  isSumOfRootsOfUnity (S : EdgeTuple ϑ) : IsSumOfRootsOfUnity N (Ψ S)

/-- The edge from `(a, b)` to `(a, b + 1)` in the grid `z`: the vertical edge `Y^a_b → Y^a_(b+1)`
or the horizontal edge `Ỹ^b_a → Ỹ^(b+1)_a`. -/
abbrev columnEdge (z : Bool) (a b : ℕ) : GridNode × GridNode := ((z, a, b), z, a, b + 1)

/-- The edge from `(a, b)` to `(a + 1, b)` in the grid `z`: the horizontal edge `Y^a_b → Y^(a+1)_b`
or the vertical edge `Ỹ^b_a → Ỹ^b_(a+1)`. -/
abbrev rowEdge (z : Bool) (a b : ℕ) : GridNode × GridNode := ((z, a, b), z, a + 1, b)

end Data

open _root_.GRHReadable.New.Data _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Space

variable {P : Parameters} {D : Data P} {ϑ : D.MFoldTwist} {S S' : EdgeTuple ϑ}
  {z : Bool} {a₀ b₀ a b a' b' m : ℕ}

namespace GridPath

/-- The edges in the grid `z` of a monotone path from the node `(a₀, b₀)` to `(a, b)`: a step `down`
from `(a, b + 1)` to `(a, b)` gives `columnEdge z a b`, and a step `right` from `(a, b)` to
`(a + 1, b)` gives `rowEdge z a b`. -/
def edges (z : Bool) : ∀ {a b : ℕ}, GridPath a₀ b₀ a b → Finset (GridNode × GridNode)
  | _, _, nil => ∅
  | a, b, down p => insert (columnEdge z a b) (p.edges z)
  | _, b, right (a := a) p => insert (rowEdge z a b) (p.edges z)

/-- The composite of the maps by the matrices of `S` along a path in the grid `z`: a transposed lift
when the second index drops, a lift when the first index grows. It moves conjugate forms in the grid
of the `Y` and forms in the grid of the `Ỹ`. -/
def formMap (S : EdgeTuple ϑ) (z : Bool) :
    ∀ {a b : ℕ}, GridPath a₀ b₀ a b → D.GridForm z a₀ b₀ →ₗ[ℂ] D.GridForm z a b
  | _, _, nil => .id
  | a, b, down p => transposedMove (S (columnEdge z a b)) ∘ₗ p.formMap S z
  | _, b, right (a := a) p => liftMove (S (rowEdge z a b)) ∘ₗ p.formMap S z

end GridPath

/-- The edges of a path `Γ` through the two grids: those of its halves `Γ.half z`, each a path in
the grid `z` from the node `(0, m)` to the diagonal node `(Γ.diagonalIndex, Γ.diagonalIndex)`. -/
def TwoGridPath.edges (Γ : TwoGridPath m) : Finset (GridNode × GridNode) :=
  (Γ.half false).edges false ∪ (Γ.half true).edges true

namespace Data

variable (D) in
/-- A twist, a conjugate form on `Y_m` and a form on `Ỹ^m_0`, of any levels. -/
abbrev PeriodTriple : Type := D.MFoldTwist × D.GridForm false 0 D.m × D.GridForm true 0 D.m

/-- The period `I(Ψ; g)` on the path `Γ`, as a function of a triple `x = (ϑ, y', φ)` of a twist, a
conjugate form on `Y_m` and a form on `Ỹ^m_0`: the sum over the tuples `S` on `Γ` of `Ψ_ϑ(S)` times
the pairing of the images of `y'` and `φ` along the two halves of `Γ`, which end at the diagonal
nodes `(l, l)`, `l = Γ.diagonalIndex`. Here `g` is a real point of `U(Ỹ^l_l)`. -/
def gridPeriod (Γ : TwoGridPath D.m) (Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ)
    (g : GInf D.E (D.gridSigns true 0 Γ.diagonalIndex Γ.diagonalIndex)) (x : D.PeriodTriple) : ℂ :=
  ∑ S ∈ tuplesOn x.1 Γ.edges, Ψ x.1 S * diagonalPeriodForm x.1 Γ.diagonalIndex_le g
    ((Γ.half false).formMap S false x.2.1)
    ((Γ.half true).formMap S true x.2.2)

/-- The relation `Ψ ∝ Ξ`: at each real point `g` the period `New.Data.gridPeriod` of `Ψ` is a
multiple of `Ξ` by a number that depends neither on the twist nor on the forms. -/
def IsProportional (Γ : TwoGridPath D.m) (Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ)
    (Ξ : D.PeriodTriple → ℂ) : Prop :=
  ∀ g : GInf D.E (D.gridSigns true 0 Γ.diagonalIndex Γ.diagonalIndex), ∃ β : ℂ,
    ∀ x : D.PeriodTriple, gridPeriod Γ Ψ g x = β * Ξ x

end Data

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Chain.Moduli
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Ratios of Hecke values and heights of functions of the twist

This file treats functions of an `m`-fold twist `ϑ` with modulus Q. Here `ϖ` generates the product
of the chosen places, and `D.twistModulus ϑ e` is the modulus `ϖ ^ e Q`, with exponent e at the
chosen places and 1 at the places of Q. It defines the ratios of Hecke values and the absolute
value of a function of the twist up to a constant and a power of the norm of Q. Heights are
stated with `New.HeightLe c y`: the family y, indexed by the ι : ℂ ≅ ℚ̄_l, has height at most c.

## Main definitions and results

* `New.Data.lRatioProd`, `New.Data.HasAbsUpToNormPower`: ratios of Hecke values, and the absolute
  value of a function of the twist up to a constant and a power of the norm of Q.
* `New.Data.CriticalPair.isTameFor_mul_and_lValueProd_eq`: for a ramified pair with character ν and
  a twist ξ, the character νξ and its inverse are tame, and their products of `L`-values are
  expressed by the ratios of Hecke values.

Notions from other files:
* `New.Data.MFoldTwist`: a twist ϑ whose tame part has ψ_wⁿ non-trivial for all w in Q and
  1 ≤ n ≤ m.
* `New.Data.CriticalPair`: an integer 1 ≤ z ≤ t and a character ν of weight −c, z ≤ c ≤ 4b, with
  tame part supported on the chosen places.
-/

noncomputable section

namespace New.Data

open _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Rows _root_.GRHReadable.New.Modulus _root_.MulChar

variable {P : Parameters} {D : Data P} {c c' : D.MFoldTwist → ℂ}

section Moduli

variable {f f' : D.MFoldTwist → ℝ}

variable (D) in
/-- `F` is the product of the ratios of Hecke values of a ramified pair at the `n`-th powers of the
twists, for some `1 ≤ n ≤ m`. -/
def IsRamifiedRatio (F : D.MFoldTwist → ℝ) : Prop :=
  ∃ (p : D.CriticalPair) (n : D.LiftIndex), p.IsRamified ∧
    ∀ ϑ : D.MFoldTwist, F ϑ = D.lRatioProd p.character p.z (ϑ.pow n)

end Moduli

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.EdgePairEvaluation
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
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

/-! ## Gradings of the Y_k and evaluation of consecutive pairs of edges -/

namespace New.Data

open _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.WeilData _root_.NeZero

variable {P : Parameters} {D : Data P}

/-- The grading of `Y_k` as `X_k` plus a string of length `2 ϱ + 1 - k`, indexed by
`D.indexEquivY k`. As `D.m = 2 ϱ + 2`, the hypothesis says `k < D.m` and the length is
`D.m - 1 - k`. The constant of the generic character, `-(j * (D.M * P.deltaE D.towerExp))⁻¹` with
`j` the purely imaginary element of `New.WeilData`, does not depend on `k`. -/
def gradingY (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1 := by omega) :
    Grading (D.spaceY k) D.N (D.X k) (2 * D.ϱ + 1 - k) where
  indexEquiv := D.indexEquivY k (by grind)
  gram_eq := D.spaceY_gram_eq k (by grind)
  N_ne_zero_and_star_eq := by simp [ne]
  -- `genericConst` is nonzero as `P.deltaE D.towerExp` generates the different, and fixed by
  -- conjugation as `j` and `P.deltaE D.towerExp` are both purely imaginary
  genericConst := ⟨-(j * (D.M * P.deltaE D.towerExp) : D.E)⁻¹, by
               simp [ne, ne_zero_of_differentIdeal_eq_span P.differentIdeal_eq_span_deltaE,
                 ← coe_star_ringOfIntegers, P.star_deltaE, j_ne_zero]⟩

/-- The natural number `M ^ (f n²)`, with `M = p₀ p₁`, `f` the number of infinite places of `E` and
`n = n_m` the rank `D.n D.m`. -/
abbrev residueMatrixCount : ℕ := D.M ^ (D.f * D.n D.m ^ 2)

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.LevelIdeles
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Valuations of the chosen ideles, and lattices and levels at the chosen places

Facts at the finite places about the chosen data `D : New.Data P` and a tame character `ϑ`. The
notions used:
* `New.Data.piM` is the integer `π̄₀ π̄₁` of `E`, whose product with its conjugate is `M = p₀ p₁`
  (`New.Data.M`). The chosen places are the prime divisors of `π̄₀ π̄₁`.
* `New.Data.chosenIdele` is a finite idele that generates the ideal `(π̄₀ π̄₁)` and is `1` away from
  the chosen places.
* `New.Data.ideleA` is the idele `a = α / star chosenIdele`, with `α` the idele of the Weil data.
* `New.Data.gradingY k` presents the hermitian space `Y_k = New.Data.spaceY k` as an orthonormal
  part plus a string of `2 ϱ + 1 - k` vectors.
* `New.levelOf w H` is the group of integral elements of the finite adelic unitary group whose
  reductions at the places `w i` form an element of `H`.

## Main definitions and results

* `New.Data.v_chosenIdele`: `New.Data.chosenIdele` has the valuations of `π̄₀ π̄₁` at every finite
  place.
* `New.Data.v_gradingY_genericConst_eq_ideleA_mul_star`: the constant of the grading
  `New.Data.gradingY` has the valuations of `a ā`.
* `New.Data.spansLattice_gradingY`: the graded space `Y_k` carries the lattice with basis
  `New.gradedLatticeBasis`.
* `New.Data.chosenLevel_inf_trivialOn_le`: elements of principal level `π̄₀ π̄₁` that are `1` at the
  places `ϑ.Q` lie in the trivial level at the places `New.Data.levelPlaces`.

## Relation to the literature

These are auxiliary facts about the data `New.Data`; no external source is cited.
-/

namespace New.Data

open _root_.GRHReadable.New.Rows _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.WeilData _root_.Valued _root_.GRHReadable.New.Parameters _root_.GRHReadable.New.Gf _root_.GRHReadable.New.stdLevel
open scoped _root_.NumberField

variable {P : Parameters} (D : Data P)

/-- The ideal of `E` spanned by `D.piM`, an integer of `K` of norm `p₀ p₁` viewed in `E`, has norm
`M ^ f`, where `M = D.M = p₀ p₁` and `f = D.f` is the number of infinite places of `E`. -/
lemma absNorm_piM : absNorm (span {D.piM}) = D.M ^ D.f := by
  simp [span_piM, prod_q_chosenPlace]

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.GridFirstColumns
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Periods on the diagonal and path data on the first path

The first path goes from `Ỹ^m_0` to `Ỹ^0_0 = Y₀ ⊕ E ẽ₀` and from `Y₀` to `Y_m`. Its spaces are the
nodes `(z, 0, i)`, the first columns of the two grids: `(false, 0, i)` is `Y_i` and `(true, 0, i)`
is `Ỹ^i_0`. A form on `Ỹ^m_0` and a conjugate form on `Y_m` move down these columns by transposed
lifts and meet at `i = 0`. The product `Ψ¹` of the point data of the edges computes the period of
the two iterated transposed lifts `New.Data.transposedChain`. The sum `Ψ⁰` of the translates of
`Ψ¹`, weighted by the characters of the edges, is a path datum, and its period is the number of
translates times that of `Ψ¹`.

## Main definitions and results

* `New.Data.exists_petersson_eq_diagonalPeriodForm`: the period with a form on `Ỹ^0_0`, as a
  functional of the form on `Y₀`, is a Petersson product.
* `New.Data.diagonalPeriodForm_tupleAction`: translating the matrices by a family that is `1` at
  the ends and `diag(g, 1)` at `(0, 0)` of the `Ỹ`, `g` being its member at `(0, 0)` of the `Y`,
  multiplies the period by the characters of the edges.
* `New.Data.firstPointDatum`, `New.Data.firstPathDatum`: the functions `Ψ¹` and `Ψ⁰`.
* `New.Data.exists_isPathDatum_diagonalPeriodForm_eq`: the period of the iterated transposed lifts
  is a constant times the period of path data on the first path.

Notions from other files:
* `New.Data.triangleModulus`: the modulus `𝔪₀ = π_M Q` for the chain of the `Y` and `𝔟 = π_M ^ b`
  for that of the `Ỹ`, with `π_M = D.piM`. `New.Data.gridModulus` is `𝔪 = 𝔟Q`, where `Q` comes
  from the twist `ϑ`. `New.Data.triangleGLCard` is the index `n_𝔪₀(Y_i)` or `n_𝔟(Ỹ^i_0)`.
* `New.Data.levelIndex`: the index of the level `New.Data.nodeLevel` at a node, which is the level
  `𝔪` at the `Y_i` and the level `𝔟` elsewhere.
* `New.Data.diagonalPeriodForm`: the period of a conjugate form on `Y^j_j` and a form on `Ỹ^j_j`
  along the embedding of unitary groups, shifted on the line by a scalar from the twist, at a real
  point.
* `New.Data.EdgeTuple`: a matrix modulo `𝔪` for each pair of nodes. A `NodeFamily` of invertible
  matrices acts on it by `New.Data.tupleAction`; `New.Data.edgeCharProd` is the product of the
  characters of the edges at the determinants of such a family.
* `New.GridPath.formMap`: the composite of the maps by the matrices of a tuple along a path.
-/

noncomputable section

namespace New.Data

/-!
## Periods on the diagonal and translates along the first column

The period of a conjugate form on `Y^j_j` and a form on `Ỹ^j_j` does not see a common translation.
-/
section GridStart

open _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Rows _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.GRHReadable.New.Space _root_.GRHReadable.New.Gf _root_.GRHReadable.New.LevelPlaces

variable {P : Parameters}

/-- At the node `Y^0_0` of grid `Y`, the kernel `gridKernel false 0 0 true`, that of the conjugate
forms `GridForm false 0 0`, is the complex conjugate (`star`) of `gridKernel false 0 0 false`, the
kernel of the forms on `Y^0_0`. -/
lemma gridKernel_zero_true_eq_star (D : Data P) :
    D.gridKernel false 0 0 true = star (D.gridKernel false 0 0 false) :=
  (isConjKernelPair_gridKernel ⟨D.m.zero_le, D.m.zero_le⟩ false).right

end GridStart

/-!
## Path data on the first path

The product `Ψ¹` of the point data of the edges is symmetrized to the path datum `Ψ⁰`, the sum of
its translates.
-/

section GridFirstColumns

open _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Rows _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MulAction _root_.Equiv

variable {P : Parameters} {D : Data P}

/-! ### The point data -/

/-! ### The period -/

/-! ### Invariance -/

/-- A coset of the level `nodeLevel` for each of the spaces `Y_i` and `Ỹ^i_0` with `i < m`: of the
level `𝔪` at `Y_i` and of the level `𝔟` at `Ỹ^i_0`. -/
abbrev LevelCosets (ϑ : D.MFoldTwist) : Type :=
  ∀ p : Bool × Fin D.m,
    GL (D.NodeIndex (p.1, 0, p.2)) (gridModulus ϑ).ResidueRing ⧸ nodeLevel ϑ (p.1, 0, p.2)

/-- Representatives of the cosets `x`, extended by `1` to the other spaces. -/
def LevelCosets.out {ϑ : D.MFoldTwist} (x : LevelCosets ϑ) : NodeFamily ϑ
  | (z, 0, i) => if h : i < D.m then (x (z, ⟨i, h⟩)).out else 1
  | _ => 1

/-- The family by which the cosets `x` translate: the representatives, except that `Ỹ^0_0`
moves with `Y^0_0`. -/
def LevelCosets.family {ϑ : D.MFoldTwist} (x : LevelCosets ϑ) : NodeFamily ϑ :=
  update x.out (true, 0, 0) (blockInlGL (D.gridDiagEquiv 0) (x.out (false, 0, 0)))

end GridFirstColumns

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.LastPath
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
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

namespace New.Data

/-!
## The last path: weights, levels, kernels and the finite sum

On the last path all spaces are positive definite. Its two halves run through the nodes `(z, j, m)`,
`j ≤ m`, which are the spaces `Y^j_m` and `Ỹ^m_j`.
-/

section LastPathDefs

open _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Exchange _root_.GRHReadable.Matrix _root_.Matrix

variable {P : Parameters} (D : Data P) (z : Bool) (j : ℕ)

/-- The space of values of the algebraic forms at the node `(z, j, m)`. -/
abbrev LastPathVector : Type := WeylIndex (D.LastPathIndex z j) (D.lastPathColumns z) → ℂ

/-- Finite data for the theta lift along the edge from `(z, j, m)` to `(z, j + 1, m)`. In the space
of data on the matrices (`hom`) between the standard spaces of the two ranks, this is the span
(`finitePart`) of the translates of the vacuum under the finite Heisenberg operators. -/
abbrev LastPathFiniteDatum : Type :=
  ((stdSpace D.E (D.LastPathIndex z j)).hom (stdSpace D.E (D.LastPathIndex z (j + 1)))).finitePart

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
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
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

/-! ## The exchange on a square of the grids -/

/-!
## Transfers of periods, and turns off the diagonal

The property that one turn provides, `New.Data.TransfersPeriods`, passes to composites of turns.
-/

section RowLadder

open _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Exchange

variable {P : Parameters} {D : Data P} {a b : ℕ}

/-- The property of turns and their composites, for any two paths `Γ'`, `Γ`: path data `Ψ'` on `Γ'`
give path data `Ψ` on `Γ` with the bound for the number of roots of unity in a value multiplied by
`k`, and if `Ψ` is proportional to `Ξ`, then `Ψ'` is proportional to `Ξ / c`. A triple
(`D.PeriodTriple`) is a twist and two forms, one at the start of each half of a path; `Ψ` is
proportional to `Ξ` (`IsProportional`) if at each real point its period, a function of the
triples, is a multiple of `Ξ` by a number independent of the triple. -/
def TransfersPeriods (Γ' Γ : TwoGridPath D.m) (k : D.MFoldTwist → ℕ) (c : D.MFoldTwist → ℂˣ) :
    Prop :=
  ∀ (N : D.MFoldTwist → ℕ) (Ψ' : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ),
    (∀ ϑ : D.MFoldTwist, IsPathDatum (N ϑ) Γ'.edges (Ψ' ϑ)) →
    ∃ Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ,
      (∀ ϑ : D.MFoldTwist, IsPathDatum (k ϑ * N ϑ) Γ.edges (Ψ ϑ)) ∧
      ∀ Ξ : D.PeriodTriple → ℂ, IsProportional Γ Ψ Ξ →
        IsProportional Γ' Ψ' fun x : D.PeriodTriple ↦ Ξ x / c x.1

end RowLadder

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Chain.TriangleLifts
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instTraceOne𝔸f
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

section Nodes

variable {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (i n : ℕ)

/-! ### The spaces and lifts of the triangle -/

/-- The space of forms on the hermitian space `D.gridSpace i z 0 n` at position `(i, n)` of the
triangle. Their type at infinity is `typeKernel`, the product over the infinite places of the
discrete series kernels, for `D.gridParam z i 0 n`, which is twice the discrete series parameter. -/
abbrev TriangleForm : Type :=
  (D.gridSpace i z 0 n).Form (typeKernel (D.gridParam z i 0 n) (D.gridSigns z i 0 n))

/-! ### The first lift -/

end Nodes

/-- The cosets, in the finite adelic group at the base corner, of the points that are integral off
the places of `New.Data.triangleModulus z ϑ` and their conjugates. -/
abbrev TriangleCoset {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) : Type :=
  Gf D.E (D.GridIndex z 0 0) ⧸
    localLevel (D.GridIndex z 0 0) (triangleModulus z ϑ).places.conjClosureᶜ

-- The index type of the node `(i, n + 1)` unfolds to a sum type, and `kernelPair l s false` to
-- `typeKernel l s`; rewriting below has to see through both.
attribute [local implicit_reducible] Data.GridIndex BlockIndex kernelPair

/-! ### Left and reversed pairs, descents and ascents -/

variable {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (i n : ℕ)

/-- The kernels at infinity of the node `(i, n)` of the triangle: that of the parameter `gridParam`
for `b = false`, and that of its negative for `b = true`. -/
abbrev triangleKernel (b : Bool) : GInf D.E (D.gridSigns z i 0 n) → ℂ :=
  kernelPair (D.gridParam z i 0 n) (D.gridSigns z i 0 n) b

/-- The character of the left pairs that add the block `i + 1`, on a space with index type `M`: the
inverse of the character `gridChar ϑ (!z) (0 + i)` of the first lift `triangleLift z ϑ i 0` of row
`i`, times `upsilonU1` (the splitting character on the norm-one ideles) to the rank of the space. -/
abbrev leftPairChar (M : Type) [Fintype M] : AutChar D.E :=
  (D.gridChar ϑ (!z) (0 + i) M)⁻¹ * upsilonU1 ^ card M

/-- The polynomial `Φ` makes an edge (`IsEdgeFamily`) along the left pair, from the node
`(i + 1, n)` to the node `(i, n + 1)`, with the characters `leftPairChar` of row `i`. -/
abbrev IsLeftPair (Φ : D.EdgePoly z n (n + 1)) : Prop :=
  IsEdgeFamily (fun ϑ : D.MFoldTwist ↦ D.leftPairChar z ϑ i) (D.triangleKernel z (i + 1) n)
    (D.triangleKernel z i (n + 1)) true Φ

/-- The polynomial `Φ` makes an edge along the reversed pair, from the node `(i, n + 1)` to the
node `(i + 1, n)`, each space with its character in `IsLeftPair`. -/
abbrev IsReversedPair (Φ : D.EdgePoly z (n + 1) n) : Prop :=
  IsEdgeFamily (fun ϑ : D.MFoldTwist ↦ D.leftPairChar z ϑ i) (D.triangleKernel z i (n + 1))
    (D.triangleKernel z (i + 1) n) true Φ

end Data

end New

end TriangleArrows

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.CutTailBound
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Bessel function at a real place: decay and cut

The file concerns Bessel functions (`New.IsBesselFunction`) on the real unitary group
G₁ = `New.Shape.G₁`: bounded functions to ℂ^I that transform on the left by a character of the
unipotent group 𝖴 = `New.Shape.Form.besselU` and by `rep` under H = U(κ). Throughout, p is a unitary
frame that diagonalises the form, c_λ = `New.HCParam.dsCoeffInFrame` is the discrete series
coefficient of a parameter l = 2λ with large gap (`New.HCParam.HasLargeGap`), v is a unit vector of
ℂ^I, and e = deg·c_λ with deg = `New.HCParam.formalDegree`. F is reproduced by e if F * e = F for
the convolution `New.convolve`: (F * e)(y) = ∫ e(a⁻¹) F(ya) da. The measure of 𝖴∖G₁ is
`New.besselQuotMeasure`. G₁ consists of r × r matrices with r = `𝔰.r`, ‖g‖ is the operator norm, and
n = `𝔰.n` = ϱ + 1 with ϱ the number of hyperbolic planes of the form.
* `New.exists_isDecayMajorant_besselAverage`: the normalised average of c_λ over the Bessel subgroup
  decays in the length, below a bounded integrable weight (`New.IsDecayMajorant`).
* `New.besselCut`: the cut of a function at length b^(6n+2); it is close to the function in L²
  (`New.IsDecayMajorant.lintegral_sq_besselCut_sub_le`).
* `New.exists_isCutPair_besselAverage`: a multiple of the average is reproduced by e and forms a cut
  pair (`New.IsCutPair`) with its cut.

Notions from other files:
* `New.besselLength`: for y in G₁, the infimum of ‖sy‖ + 1 over s in the Bessel subgroup S = 𝖴H
  (`New.Shape.Form.besselS`).
* `New.Shape.besselGraph`: the group 𝖴H as a graph, the pairs (g, k) in G₁ × U(κ) with k⁻¹g in 𝖴.
* `New.DiscreteSeries.besselAverage`: the function y ↦ ∫_S c_λ(x⁻¹ s y) π(s)⁻¹ v ds, where π is the
  character on 𝖴 and `rep` on H.
* `New.scaledBesselLength`: the larger of 1 and the length divided by b^(6n).

## Relation to the literature

A Bessel function at a real place, an average of a discrete series coefficient with a large period
integral, inherits the coefficient's decay. Normalised and multiplied by a scalar cut-off, it gives
a continuous approximant, close in L² and compactly supported modulo the unipotent group, with an
explicit tail bound. Related work: Muić, Fourier coefficients of automorphic forms and integrable
discrete series, 2015; Miličić, Asymptotic behavior of matrix coefficients of the discrete series,
1977; Wallach, Real Reductive Groups II, 1992.

See `New.Spanning.Bessel.FillingData` for related work.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.Matrix.Norms.L2Operator _root_.Fintype _root_.CStarRing _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.DiscreteSeries

variable {𝔰 : Shape} {I : Type} {ε : 𝔰.BesselIndex → ℤˣ} [Fintype I] [DecidableEq I]
  [p : UnitarySignFrame 𝔰 ε] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {l : HCParam ε}
  {A L : ℕ}

/-- The Bessel function and its cut. Fix a unitary matrix that takes the form of G₁ to the diagonal
form with signs `ε` (the instance `UnitarySignFrame 𝔰 ε`). Let `l = 2λ` be a parameter for `ε` of
gap `500 r ^ 3 + A` with entries bounded by `L`. Let `c_λ = l.dsCoeffInFrame` be its discrete series
coefficient in this frame, and `deg = l.formalDegree`. Let `rep` be a continuous unitary
representation of U(κ) on ℂ^I, where κ indexes the summand X₀. Let `W = besselAverage l rep x v` be
the average of `c_λ` over the Bessel subgroup at a unit vector `v` and a point `x` with
`besselLength x ≤ b ^ (5 n)`. Assume `deg ‖W‖₂ ^ 2` is at least `b ^ (-m)` times
`besselBallVolume x`. Suppose `b ≥ 2000`, `r + L + 1 ≤ b ^ 4`, `r ≥ 100`, `f ≠ 0`, `m ≤ 301 r ^ 2`
and `3 r ^ 3 f ≤ A`. Then a real multiple `F` of `W` is fixed by convolution with `deg * c_λ`. It
also forms a cut pair with its cut `besselCut b F`. Here `IsCutPair` means Bessel functions, the
first normalised, close in L², with a decay majorant. Here `r` is the size of the matrices of G₁,
`n = ϱ + 1` with ϱ the number of hyperbolic planes, and `‖·‖₂` is the norm of L²(𝖴∖G₁), 𝖴 the Bessel
unipotent group. -/
lemma exists_isCutPair_besselAverage {m : ℕ} {b : ℝ} {x : 𝔰.G₁} {v : EuclideanSpace ℂ I}
    (h_gap : l.HasLargeGap A) (hL : ∀ a : 𝔰.BesselIndex, |l a| ≤ L) (f : ℕ) [NeZero f]
    (h_cont : Continuous rep) (hv : ‖v‖ = 1)
    (h_volume : besselBallVolume (ε := ε) x ≤ ENNReal.ofReal (b ^ m) *
      (ENNReal.ofReal l.formalDegree *
        ∫⁻ y : 𝔰.G₁, ‖besselAverage l rep x v y‖ₑ ^ 2 ∂besselQuotMeasure))
    (hx : besselLength x ≤ b ^ (5 * 𝔰.n)) (hb_large : 2000 ≤ b) (hr : 100 ≤ 𝔰.r)
    (hm : m + 99 * 𝔰.r ^ 2 ≤ 400 * 𝔰.r ^ 2) (hL_le : 𝔰.r + L + 1 ≤ b ^ 4)
    (hf : 3 * 𝔰.r ^ 3 * f ≤ A) :
    ∃ (c : ℝ) (F : C(𝔰.G₁, EuclideanSpace ℂ I)),
      (∀ y : 𝔰.G₁, F y = c • besselAverage l rep x v y) ∧
      convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F ∧
      IsCutPair b f rep (FullOrCut.select F (besselCut b F)) := by
  set W : 𝔰.G₁ → EuclideanSpace ℂ I := besselAverage l rep x v
  set e : 𝔰.G₁ → ℂ := fun g ↦ l.formalDegree * l.dsCoeffInFrame g
  have hW : IsBesselFunction rep W := isBesselFunction_besselAverage x h_cont hv h_gap
  have h_repr : convolve W e = W := convolve_besselAverage x h_cont hv h_gap
  have hW_cont : Continuous W := by
    rw [← h_repr]
    exact hW.continuous_convolve (isIdempotentKernel_dsCoeffInFrame h_gap).integrable
  have hW_int : Integrable W besselQuotMeasure := integrable_besselAverage x h_cont hv h_gap
  -- Normalisation: `W` is not zero in L², because the ball has positive volume.
  have h_ne_zero : ∫⁻ y, ‖W y‖ₑ ^ 2 ∂besselQuotMeasure ≠ 0 :=
    fun h ↦ besselBallVolume_ne_zero x (by simpa [h] using h_volume)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ‖c‖ₑ ^ 2 * ∫⁻ y, ‖W y‖ₑ ^ 2 ∂besselQuotMeasure = card I :=
    exists_enorm_sq_mul_eq h_ne_zero
      ((lintegral_enorm_sq hW_int hW.memLp_top).trans_ne ofReal_ne_top) (card I)
  let F : C(𝔰.G₁, EuclideanSpace ℂ I) := .mk fun y ↦ c • W y
  have hF : IsBesselFunction rep F :=
    hW.smul_of_invariant hW_cont continuous_const (K := |c|) (fun _ ↦ le_rfl) fun _ _ _ ↦ rfl
  have hF_norm : ∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure = card I := by
    simp [F, enorm_smul, mul_pow, lintegral_const_mul', ← hc]
  have hF_repr : convolve F e = F := by
    funext y
    calc convolve F e y = c • convolve W e y := by
          simp [F, convolve, smul_comm _ c, integral_smul]
      _ = c • W y := by rw [h_repr]
  obtain ⟨w, a, hw⟩ : ∃ (w : 𝔰.G₁ → ℝ≥0∞) (a : ℝ≥0∞),
      IsDecayMajorant b f (FullOrCut.select F (besselCut b F)) w a :=
    exists_isDecayMajorant_besselAverage h_gap hL hv h_volume hx hb_large hm hL_le hf
      (fun _ ↦ rfl) hc
  exact ⟨c, F, fun _ ↦ rfl, hF_repr,
    { isBesselFunction
        | .full => hF
        | .cut => hF.besselCut
      integrable := hW_int.smul c
      lintegral_sq_full_eq := hF_norm
      lintegral_sq_cut_le :=
        (lintegral_mono fun y ↦ pow_le_pow_left' (enorm_besselCut_le y) 2).trans_eq hF_norm
      inCut_of_ne_zero y := inCut_of_besselCut_ne_zero (by positivity)
      lintegral_sq_sub_le := hw.lintegral_sq_besselCut_sub_le (by linarith) hr
      lt_besselLength_of_ne y := lt_besselLength_of_besselCut_ne (by positivity)
      exists_majorant := ⟨w, a, hw⟩ }⟩

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.FillingData
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Filling data from admissible data, with Bessel systems at the real places

The filling theorem is stated for abstract data (`New.Filling`). This file builds such data from
admissible data D (`New.Data`). At each real place it constructs a Bessel system of the type fixed
by D. It then assembles these systems, the relevant primes and places, and the level `D.levelX 0`
into the filling data. It identifies that level with the preimage of the level K(M) of
`New.Filling.principalLevel`: here M = p₀ p₁, and K(M) includes a congruence modulo π.

## Main definitions and results

* `New.Data.exists_besselSystem`: the Bessel function at a real place, with its normalisation,
  Schur's bound, decay, cut and local bounds. That its coordinates are orthonormal is
  `New.BesselSystem.orthonormal`, in `New.Spanning.Bessel.Orthonormality`.
* `New.Data.filling`: the prime `New.Data.N`, the primes p₀, p₁ (field `levelPrime`) with their
  chosen places, the level `D.levelX 0` and a Bessel system at each infinite place.
* `New.Data.levelX_zero_eq_comap`: the level `D.levelX 0` is the preimage of the principal
  congruence subgroup K(M), that is `New.Filling.principalLevel`.

Notions from other files:
* `New.Data.piNIdele`: the principal finite idele of `π`, where `N = π π̄`; `New.Data.piNPlaces` is
  the set of places dividing `π`.
* `New.Data.piM`: the conjugate of the integer `D.piMBar` of norm `p₀ p₁`; the chosen places are its
  prime divisors.

## Relation to the literature

At a real place, integrals of a Bessel function on an indefinite unitary group against its
translates have Fourier transforms decaying beyond a band; the bounds themselves are proved in the
imported files. These integrals replace Petersson's J-Bessel kernel in showing that few translates
almost span the target forms. Rank one is classical, and Bessel kernels are studied for GL(n) and
GSp(4).

Related work: Petersson, Über die Entwicklungskoeffizienten der automorphen Formen, 1932; NIST DLMF
§10.22; Baruch, Bessel distributions on the open cell, 2001–2004; Comtat et al., Effective Kuznetsov
trace formula for GSp(4), 2025.
-/

namespace New.Data

/-!
## Bessel systems at the real places

The Bessel function at each real place is built at a stationary point given by
`New.DiscreteSeries.IsSteep.exists_stationary_point`.
-/

section BesselSystemExists

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.New.Filling _root_.GRHReadable.New.RealPlace _root_.GRHReadable.New.DiscreteSeries _root_.Matrix.Norms.L2Operator _root_.CStarRing _root_.MatrixOrder _root_.ConjAct

variable {P : Parameters} (D : Data P)

/-- An orthonormal frame with the signs of `Y₀`. -/
noncomputable instance unitarySignFrameY : UnitarySignFrame D.shape (D.signsY 0 ·) :=
  Nonempty.some <|
  -- For a string of length `2 ϱ + 1`, `exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix` asks
  -- for `ϱ + 1` minus signs.
  have ⟨p, hp_form, hp_unitary⟩ := Seesaw.exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix
    D.shape.besselIndexEquiv (.id ℂ)
    one_pos ((D.negCount_gridSigns false 0 0).trans (by grind))
  ⟨{ matrix := (.mkOfMulEqOne _ _ (hp_unitary rfl))⁻¹
     gram_eq := by
       -- The two Gram matrices agree entry by entry.
       convert! hp_form
       simp [← ext_iff, gradedGram, Shape.besselIndexEquiv, splitGram, middleGram, Fin.rev,
         Matrix.one_apply]
       lia
     mem_unitary := ⟨hp_unitary rfl, Units.inv_mul _⟩ }⟩

/-- If every entry `D.paramW v i` has absolute value at most `3 * D.a`, then Weyl's dimension
polynomial at `D.paramW v`, times the constant `D.shape.scaledVolumeRatio` of the local bounds, is
at most `D.b ^ (4 r ^ 2)`, where `r = D.shape.r` is the rank of G₁. -/
lemma weylDimensionPoly_mul_scaledVolumeRatio_le (v : D.Φ)
    (h_abs : ∀ i : D.RowIndex, |D.paramW v i| ≤ ↑(3 * D.a)) :
    weylDimensionPoly (D.paramW v) * D.shape.scaledVolumeRatio ≤ D.b ^ (4 * D.shape.r ^ 2) := by
  have h_nonneg : 0 ≤ D.shape.scaledVolumeRatio :=
    mul_nonneg (div_pos (volU_pos _) (volU_pos _)).le (by positivity)
  grw [D.weylDimensionPoly_paramW_le v h_abs, D.scaledVolumeRatio_le,
    show D.shape.r = D.r from D.card_rowIndex, ← pow_add]
  exact le_of_eq (by ring)

/-- The entries of `D.paramW v`, twice the Harish-Chandra parameter at the place `v` of the discrete
series on G₁, have absolute value at most `3 a`, where `a = D.a` is a size parameter of D. -/
lemma abs_paramW_le (v : D.Φ) (i : D.RowIndex) : |D.paramW v i| ≤ ↑(3 * D.a) :=
  (D.abs_gridParam_le (z := false) v bot_le bot_le i).trans (mod_cast D.nat_le_of_hasLogBound)

/-- At an infinite place `v`, three times `D.liftWeight 0 v`, which is the weight of the character
of the lift of index `0` (the first one), plus the number `D.columnCount v 1` of columns of height 1
in the weight on X₀ is at most `b ^ 2`, where `b = D.b` is the size parameter of D. -/
lemma liftWeight_add_columnCount_le (v : D.Φ) :
    3 * (D.liftWeight 0 v : ℝ) + D.columnCount v 1 ≤ D.b ^ 2 := by
  have h_count : D.columnCount v 1 ≤ D.a := by grind [columnCount]
  grw [h_count]
  exact D.le_of_hasLogBound

/-- For the ranks `r` of G₁ and `k` of U(X₀) and the size parameter `b` of D, the number `r ^ 7`,
which bounds from below the gaps of the Harish-Chandra parameters at the real places, is at least
`10 ^ 30` times the cube of `(r + k) ^ 2 log (b ^ 3)`. -/
lemma rank_sq_mul_log_le :
    10 ^ 30 * ((D.shape.r + D.shape.k) ^ 2 * (D.b ^ 3).log) ^ 3 ≤ (D.r ^ 7 : ℕ) := by
  have h_card : D.shape.k = D.k := D.card_X₀
  rw [h_card]
  exact D.le_of_hasLogBound

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- **Bessel functions at a real place**: for each infinite place `v : D.Φ` of the field of `D`
there is a Bessel system `B : BesselSystem D.shape D.b D.f`. Such a system is a full Bessel function
on the group G₁, the unitary group of the hermitian form of the shape `D.shape`, together with a cut
version of bounded support, and the two satisfy the bounds listed in `BesselSystem`. It is built for
the shape `D.shape` of the hermitian space Y₀ of `D`, with size parameter `D.b`, and the number
`D.f` of infinite places sets the rate of decay. Its type (`IsDiscreteSeriesBessel`) is
`(D.paramW v, D.columnCount v)`: the doubled parameter of the discrete series whose Bessel function
is the full function, and the numbers of columns of each height in the weight of the representation
on the values. -/
lemma exists_besselSystem (v : D.Φ) :
    ∃ B : BesselSystem D.shape D.b D.f, IsDiscreteSeriesBessel B (D.paramW v)
      (D.columnCount v) := by
  -- `F` is the normalised Bessel average `besselAverage` at a stationary point `x`; it is fixed by
  -- the kernel of the parameter `l`, and the second function of the system is its cut. The L² norm
  -- of `F` and the volume of balls give the local bounds of the cut.
  have : IsHermitianInvolution D.shape.J₁ := isHermitianInvolution_J₁
  -- The parameter `l` on `G₁`, in the frame of signs `ε`: size, gap and formal degree.
  let ε : D.shape.BesselIndex → ℤˣ := (D.signsY 0 ·)
  let frame : SignFrame D.shape.J₁ ε := D.unitarySignFrameY.toSignFrame
  let l : HCParam ε := toHCParam ε (D.paramW v)
  have h_abs : ∀ i : D.RowIndex, |D.paramW v i| ≤ ↑(3 * D.a) := D.abs_paramW_le v
  have h_gap : l.HasLargeGap (D.r ^ 7) := (D.hasGap_signsY_paramW v).mono D.nat_le_of_hasLogBound
  have h_deg_pos : 0 < l.formalDegree := formalDegree_pos h_gap
  have h_deg : l.formalDegree = weylDimensionPoly (D.paramW v) :=
    (Orbital.harish_chandra_degree_and_orbital (h_gap.mono D.nat_le_of_hasLogBound)).1
  -- The representation on the values, with a unit vector `e` at which its coefficient is `dsCoeff`.
  obtain ⟨u, hu⟩ : ∃ u : Unit → D.shape.κ → ℤ, IsHCParam (fun _ : Unit ↦ D.columnCount v) 0 u :=
    ⟨_, isHCParam_hcParameter D.shape.κ _ 0⟩
  obtain ⟨rep, ⟨C, hC⟩, h_irred, h_cont, e, h_coef⟩ := exists_unitary_schur_rep hu
  have he : ‖e‖ = 1 := by
    have h_sq : ‖e‖ ^ 2 = 1 := by simpa using congrArg norm (h_coef 1)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg e) two_ne_zero).1 h_sq
  -- A point `x` of length at most `b ^ (5 n)` where the volume of the unit ball is bounded by the
  -- L² norm of the average.
  obtain ⟨x, hx, h_volume⟩ : ∃ x : D.shape.G₁, besselLength x ≤ D.b ^ (5 * D.shape.n) ∧
      besselBallVolume (ε := ε) x ≤
        .ofReal (D.b ^ (3 * (20 * (D.shape.r + D.shape.k) ^ 2))) * (.ofReal l.formalDegree *
          ∫⁻ y : D.shape.G₁, ‖besselAverage l rep x e y‖ₑ ^ 2 ∂besselQuotMeasure) := by
    obtain ⟨i, h_weight, h_abs_u⟩ := D.exists_lowestKType_eq_ite v hu
    obtain ⟨numbering, h_steep⟩ := D.exists_isSteep false
    have hu_gap : (toHCParam 1 (u ())).HasLargeGap (D.r ^ 7) := hu.hasGap () _
    -- At the stationary point the period is large.
    obtain ⟨x, hx, h_period⟩ := (h_steep v).exists_stationary_point (.swap (.inr ()) i)
      (ha := by simpa using h_weight) (hB := D.le_of_hasLogBound)
      (hb := D.liftWeight_add_columnCount_le v) (hb_rank := D.le_of_hasLogBound) (hl := h_gap)
      (hu := hu_gap) (hL := h_abs) (hK := h_abs_u) (hβ := D.le_of_hasLogBound)
      (h_rank := D.rank_add_le_cube) (h_excess := D.rank_sq_mul_log_le)
    refine ⟨x, hx, ?_⟩
    rw [pow_mul]
    exact besselBallVolume_le_of_period x h_cont h_gap (by positivity) h_coef h_period
  -- The normalised average `F` is fixed by the kernel and forms a cut pair with its cut.
  let I : Type := WeylIndex D.shape.κ fun _ : Unit ↦ D.columnCount v
  obtain ⟨c, F, hF_eq, hF_fix, h_tail⟩ : ∃ (c : ℝ) (F : C(D.shape.G₁, EuclideanSpace ℂ I)),
      (∀ y : D.shape.G₁, F y = c • besselAverage l rep x e y) ∧
      convolve F (fun g : D.shape.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F ∧
      IsCutPair D.b D.f rep (FullOrCut.select F (besselCut D.b F)) :=
    exists_isCutPair_besselAverage h_gap h_abs D.f h_cont he h_volume hx
      (hb_large := D.le_of_hasLogBound) (hr := D.nat_le_of_hasLogBound)
      (hm := D.exponent_add_le_mul_sq_r) (hL_le := D.le_of_hasLogBound)
      (hf := D.nat_le_of_hasLogBound)
  have hF : IsBesselFunction rep F := h_tail.isBesselFunction .full
  have hF_norm : ∫⁻ y : D.shape.G₁, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure = card I :=
    h_tail.lintegral_sq_full_eq
  have h_schur (P : ℝ) (hP : D.b ^ 5 ≤ P) :
      HasSchurBound F rep P (.ofReal l.formalDegree⁻¹ * card I) := by
    rw [← hF_norm]
    exact hF.hasSchurBound_of_convolve_eq h_gap h_abs h_tail.integrable P hF_fix
      (D.le_of_hasLogBound.trans hP)
  have h_const : l.formalDegree * D.shape.scaledVolumeRatio ≤ D.b ^ (4 * D.shape.r ^ 2) := by
    grw [h_deg, D.weylDimensionPoly_mul_scaledVolumeRatio_le v h_abs]
  -- The local bounds use the norm of the matrix coefficient of `F` and the volume of balls.
  obtain ⟨J, h_band⟩ : ∃ J : ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ,
      HasLocalBounds D.b (besselCut D.b F) l.formalDegree J := by
    have h_coeff : ∫⁻ g : D.shape.G₁, ‖Floors.quotientPairing F F g‖ₑ ^ 2 =
        .ofReal l.formalDegree⁻¹ * card I ^ 2 := by
      rw [← hF_norm]
      exact hF.lintegral_enorm_sq_integral_inner_translate h_gap h_tail.integrable hF_fix
    exact Floors.exists_hasLocalBounds_of_isCutBessel ⟨h_tail, D.realPlaceSizes, h_irred⟩ h_deg_pos
      h_coeff.le h_const (fun _ ↦ formalDegree_mul_volume_ball_le h_gap h_abs D.le_of_hasLogBound
        D.le_of_hasLogBound) D.nat_le_of_hasLogBound
  refine ⟨{
      Index := I, besselFn := FullOrCut.select F (besselCut D.b F),
      deg := l.formalDegree, deg_pos := h_deg_pos, rep := rep, isCutPair := h_tail,
      irreducible := h_irred, hasSchurBound := h_schur, eight_mul_rank_le := D.le_of_hasLogBound,
      bandLimit := J, hasLocalBounds := h_band }, {
      deg_eq := h_deg, exists_conj_rep_eq_schur := ⟨C.val, C⁻¹.val, C.mul_inv, C.inv_mul, hC⟩,
      exists_eq_besselAverage :=
        ⟨c, x, e, fun y ↦ ⟨integrable_besselIntegrand x h_cont he h_gap y, hF_eq y⟩⟩,
      integral_dsKernel_mul := hF.integral_dsKernel_mul_eq_of_convolve_eq h_gap hF_fix }⟩

end BesselSystemExists

section FillingData

open _root_.Real _root_.GRHReadable.New.Parameters _root_.GRHReadable.Nat _root_.Nat

variable {P : Parameters} (D : Data P)

/-- The filling data `New.Filling` attached to the admissible data D. They record the prime N, the
idele of π (in the field `piN`), the primes p₀, p₁ with chosen places, `deltaE`, and Bessel systems
chosen from `New.Data.exists_besselSystem`. The type of the chosen systems is stated in
`New.Data.isDiscreteSeriesBessel_filling_besselSystem`. -/
noncomputable def filling : Filling D.E D.shape where
  N := D.N
  levelPrime := D.levelPrime
  piN := D.piNIdele
  deltaE := P.deltaE D.towerExp
  b := D.b
  chosenPlaces i := fun w ↦ D.piM ∈ w.1 ∧ ↑(D.levelPrime i) ∈ w.1
  fintypeChosen i := inferInstanceAs (Fintype (D.ChosenPlace i))
  sourceLevel := D.levelX 0
  classAut_eq_bot := D.classAut_levelX_zero_eq_bot
  besselSystem v := (D.exists_besselSystem v).choose
  piN_mul_star := mod_cast D.isSplitSquarefree_piNIdele.algebraMap_eq_mul_star.symm
  N_prime := D.N_prime
  N_split w := by
    by_cases hw : w ∈ D.piNPlaces
    · refine .inr ⟨D.isSplitLevel_piNPlaces.q_eq w hw, ?_⟩
      rw [D.isSplitSquarefree_piNIdele.v_apply,
        ite_eq_right (D.isSplitSquarefree_piNIdele.star_notMem w hw)]
    · exact .inl (by rw [D.isSplitSquarefree_piNIdele.v_apply, ite_eq_right hw])
  piN_mem := coe_mem_Ô D.piN
  levelPrime_prime_and_ne i := ⟨D.levelPrime_prime i, D.nat_lt_of_hasLogBound.ne⟩
  le_levelPrime i := (D.levelPrime_mem i).1
  levelPrime_le i := (D.levelPrime_mem i).2
  chosenPlaces_q i w hw := D.q_eq_levelPrime hw.2
  chosenPlaces_injective := D.isConjApart_chosenPlace.1
  star_notMem_chosenPlaces hw hw' := IsChosen.not_star hw.1 hw'.1
  M_dvd_iff r := by
    -- The primes `D.levelPrime 0` and `D.levelPrime 1` are distinct, so their product divides `r`
    -- iff both do.
    have h_prod : ↑(D.levelPrime 0 * D.levelPrime 1) ∣ r ↔ ∀ i : Fin 2, ↑(D.levelPrime i) ∣ r := by
      have h_cop : (D.levelPrime 0).Coprime (D.levelPrime 1) := by grind [coprime_primes, Data]
      simpa using ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
        fun ⟨h₀, h₁⟩ ↦ h_cop.cast.mul_dvd h₀ h₁⟩
    rw [h_prod, Sigma.forall]
    exact forall_congr' fun i ↦ (D.natCast_levelPrime_dvd_iff i r).trans
      (forall_congr' fun w ↦ by simp)
  card_chosenPlaces := D.card_chosenPlace
  star_deltaE := P.star_deltaE
  span_deltaE := P.differentIdeal_eq_span_deltaE
  -- Each size inequality is compared on the logarithmic scale; `D.card_X₀` identifies the rank.
  ten_pow_five_le_varrho := D.nat_le_of_hasLogBound
  half_pow_le_inv_pow_six := by
                 rify [inv_pow]
                 exact D.le_of_hasLogBound
  mul_finrank_le_pow := by
             rify [finrank_eq_two_mul_card_infinitePlace, pow_mul']
             exact D.le_of_hasLogBound
  pow_le_k := D.nat_le_of_hasLogBound.trans D.card_X₀.ge
  thousand_mul_le_k := D.nat_le_of_hasLogBound.trans D.card_X₀.ge
  k_le_f := D.card_X₀.trans_le D.nat_le_of_hasLogBound
  mul_rootDiscr_pow_le := by
                 rify [Shape.k, card_X₀]
                 exact D.le_of_hasLogBound
  numInfPlaces_le_div := D.le_of_hasLogBound
  k_le_b := (Nat.cast_le.2 D.card_X₀.le).trans D.le_of_hasLogBound
  rootDiscr_le_b := D.le_of_hasLogBound
  succ_le_b := D.le_of_hasLogBound
  thousand_le_b := D.le_of_hasLogBound
  one_le_b := D.le_of_hasLogBound
  M_le_b_pow := D.le_of_hasLogBound
  le_M := D.le_of_hasLogBound
  five_le_N := D.le_of_hasLogBound
  pow_chain := ⟨D.nat_le_of_hasLogBound, D.nat_le_of_hasLogBound,
    D.nat_le_of_hasLogBound.trans D.card_X₀.ge⟩

/-- The Bessel system of `D.filling` at the infinite place `v` has type
`(D.paramW v, D.columnCount v)`: its full function is the Bessel function of the discrete series of
parameter `D.paramW v`, with values in the representation of U(X₀) of weight `D.columnCount v`. -/
lemma isDiscreteSeriesBessel_filling_besselSystem (v : D.Φ) :
    Filling.IsDiscreteSeriesBessel (D.filling.besselSystem v) (D.paramW v) (D.columnCount v) :=
  (D.exists_besselSystem v).choose_spec

/-- The level of index `0`, `D.levelX 0`, is a level on the first hermitian space X₀ of the sequence
X_j of D. It is the preimage, under the embedding `inclHFin` of the finite adelic points of U(X₀) in
those of U(Y₀), of `New.Filling.principalLevel`, the level K(M) of the elements that satisfy the
congruence modulo π and reduce to 1 at the chosen places. -/
lemma levelX_zero_eq_comap :
    D.levelX 0 = D.filling.principalLevel.comap D.filling.inclHFin := by
  -- Both sides say that `k` satisfies the congruence modulo `piN` and reduces to `1` at the chosen
  -- places; the left side also asks for `k ∈ stdLevel` (integrality), which the congruence
  -- contains.
  ext k
  -- The chosen places stay subtypes (`-Subtype.forall`), as the lemma on reductions is stated.
  simp [levelX, Filling.principalLevel, levelOf, Subgroup.mem_comap, funext_iff, Sigma.forall,
    D.filling.reduction_inclHFin_eq_one_iff, D.filling.inclHFin_mem_latticeStabilizer_iff,
      -Subtype.forall]
  exact ⟨fun ⟨⟨_, h_red⟩, h_cong⟩ ↦ ⟨h_cong, h_red⟩,
    fun ⟨h_cong, h_red⟩ ↦ ⟨⟨h_cong.1, h_red⟩, h_cong⟩⟩

end FillingData

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.FrameMass
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.Shape end GRHReadable.New.Shape
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Masses of spheres and of frames

For the data `D` and an infinite place `v`, the file defines the mass `sph_l` of the unit sphere of
`ℂ ^ l` and the product `fr_v = N ^ k sph_{k+1} ⋯ sph_r`. By the approximate formula for the ratio
of masses in consecutive ranks, the product of the `fr_v` over the infinite places is at most
`N ^ (k f) mass_k / mass_r` up to a factor close to one, where `f` is the number of infinite places
and `mass_l` is the mass `New.mass` in rank `l`.

## Main definitions and results

* `New.Data.unitSphereMass`, `New.Data.frameMass`: the numbers `sph_l` and `fr_v`.
* `New.Data.prod_frameMass_mul_le`: the upper bound for the product of the `fr_v`.
* `New.Data.prod_frameMass_mul_openCellConst_eq`: the product of the `fr_v` in terms of the
  constants `New.Filling.siegelConst` and `New.Shape.openCellConst`.

Notions from other files:
* `New.Data`: the data: a CM field `E` with `f` infinite places (the type `D.Φ`) and root
  discriminant `rd = D.rootDisc`, a generator `P.deltaE D.towerExp` of its different, a prime level
  `N`, a weight `b`, the length `x` of the prime sum, and ranks `r = k + 2 ϱ + 1`.
* `New.Data.shape`: the shape of the hermitian space `Y₀` of rank `r`, which is the sum of `ϱ`
  hyperbolic planes, a space `X₀` of rank `k` and a line.
* `New.mass E l`: the mass of the genus of the standard hermitian lattice `O_E ^ l`.
* `New.Filling.siegelConst`: `c_S = (π ^ k / ((k - 1)! N ^ k)) ^ f |disc E| ^ (1/4) vol(Ô) ^ k`.
* `New.Shape.openCellConst`: `c_G = vol U(k) (2 π ^ k / (k - 1)!) / vol U(r)`.
* `New.volÔ E`: the volume `vol(Ô) = (2 / rd) ^ f` of the integral finite adeles.
-/

noncomputable section

namespace New.Data

open _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.GRHReadable.New.Filling _root_.GRHReadable.New.Shape _root_.NumberField

variable {P : Parameters} (D : Data P)

/-- The `r - k` errors `2 / 2 ^ ϱ` of the mass formula in the ranks between `k` and `r` add up to at
most `log (1 + b⁻⁹) - 2 f · 2/N`. -/
lemma sum_two_div_two_pow_le_log_sub :
    ∑ _i ∈ Ico D.k D.r, (2 / 2 ^ D.ϱ : ℝ) ≤ log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := by
  have h_error_budget : (D.r - D.k) * (2 / 2 ^ D.ϱ) + 2 * (D.f * (2 / D.N)) ≤
      2 * D.b⁻¹ ^ 9 / (D.b⁻¹ ^ 9 + 2) := D.le_of_hasLogBound
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub D.k_le_r]
  linarith [le_log_one_add_of_nonneg (x := D.b⁻¹ ^ 9) (by positivity)]

/-- The main term of `log (mass_{i+1} / mass_i)`, with `mass_l` the mass of the genus of `O_E ^ l`,
is `f ((i + 1/2) log rd + log i! - (i + 1) log 2π)`, with `rd` the root discriminant and `f` the
number of infinite places of `E`. The sum over `k ≤ i < r` of the differences between logarithm and
main term has absolute value at most `log (1 + b⁻⁹) - 2 f · 2/N`. -/
lemma abs_sum_log_mass_ratio_sub_le :
    |∑ i ∈ Ico D.k D.r, (log (mass D.E (i + 1)) - log (mass D.E i) -
      D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π)))| ≤
      log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := by
  have h_places : 8 * D.f ≤ 2 ^ D.ϱ := D.nat_le_of_hasLogBound
  have h_rank : 4 * D.ϱ + 12 ≤ D.k := D.nat_le_of_hasLogBound
  have h_bound (i : ℕ) (hi : i ∈ Ico D.k D.r) :
      |log (mass D.E (i + 1)) - log (mass D.E i) -
        D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π))| ≤
          2 / 2 ^ D.ϱ :=
    abs_log_mass_ratio_sub_le D.E i D.ϱ h_places (h_rank.trans (mem_Ico.mp hi).1)
  calc |∑ i ∈ Ico D.k D.r, (log (mass D.E (i + 1)) - log (mass D.E i) -
        D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π)))|
      ≤ ∑ i ∈ Ico D.k D.r, |log (mass D.E (i + 1)) - log (mass D.E i) -
        D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Ico D.k D.r, (2 / 2 ^ D.ϱ : ℝ) := sum_le_sum h_bound
    _ ≤ log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := D.sum_two_div_two_pow_le_log_sub

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.FillingAdmissible
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.Shape end GRHReadable.New.Shape
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Filling data for admissible data: fit to Y₀, Bessel bounds, standing hypotheses

For admissible data `D`, the file shows that the filling data `New.Data.filling` fit the space `Y₀`.
It also shows that they satisfy the standing hypotheses `New.Filling.IsAdmissible`, so that the
general filling theorem applies.

## Main definitions and results

* `New.Data.filling_fits`: the filling data `New.Data.filling` fit the space `Y₀`
  (`New.Filling.Fits`).
* `New.Data.sourceFormCoords`: source forms in coordinates, indexed by pairs (class, Bessel
  coordinate).
* `New.Data.goodProjTranslate`: the map from forms of level `M` on `Y₀` to the image of the good
  idempotent `New.Data.e₀`. It is a translation followed by this idempotent, scaled by the order of
  the finite group `𝖦`.
* `New.Data.card_besselSystem_le_pow`, `New.Data.card_besselCoord_le_pow`: the Bessel system at one
  place has at most `b ^ (2 k)` coordinates, and their tensor product at most `b ^ (2 k f)`.
* `New.Data.log_filling_besselDegree_mem_Icc`: two-sided bounds for the logarithm of the degree of
  the Bessel systems.
* `New.Data.card_mul_card_classes_mul_prod_le`, `New.Data.card_sq_mul_mass_mul_prod_le`: two
  products built from group orders, class number, masses, dimensions and degrees are at most
  `(1 + b⁻⁹)` times `New.Filling.mainSecondMoment`. `New.Data.card_mul_prod_frameMass_le` states
  both.

Notions from other files:
* `New.Data.spaceY`: for an index `j`, the hermitian space `Y_j` with its adelic frame, hence its
  lattice `𝖬_j`, chosen as in `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt`. Only `j = 0`
  occurs in this file.
* `New.Data.chosenGL`: The finite group 𝖦 = ∏ GL_r(𝔽_w), over the chosen places w above p₀ and p₁.
* `New.Data.targetParameter`: The entry i (from 0) of the target parameter at v: k/2 − 1 − i for
  i < k − 1, and Δ/2 − w_{i+2−k}(v) otherwise, where Δ/2 = `D.halfGap` and
  w_j(v) = `D.liftWeight j v`.
* `New.Filling.besselDegree`: The product over infinite places of the degrees of the Bessel systems.
* `New.Data.logLevelTarget`: a number `λ`, built from the mean of the `log (D.weight v)`, from
  `log (M rootDisc / 2π)` and from `log b`, with `λ ≤ log N ≤ λ + √(log b)`.
-/

noncomputable section

/-! ## Fit to Y₀, source forms in coordinates and the projection to target forms -/

namespace New.Data

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Shape _root_.Unitary _root_.Units

variable {P : Parameters} (D : Data P)

/-- The filling data of D fit the hermitian space Y₀ = `D.spaceY 0` in the sense of
`New.Filling.Fits`. -/
lemma filling_fits :
    D.filling.Fits (D.spaceY 0) D.paramW D.columnCount (D.gradingY 0)
      (scalarFin D.shape.κ (D.latticeScale 0))⁻¹ := by
  -- The finite frame of `Y₀` is `gradedLatticeBasis` times an integral `γ` that is `≡ 1` at the
  -- chosen places, by the choice of `D.spaceY`.
  obtain ⟨γ, hγ_red, (hγ : (D.spaceY 0).xFin.1 =
      gradedLatticeBasis D.shape.besselIndexEquiv D.ideleA D.piNIdele (D.latticeScale 0) *
        γ.1.1)⟩ :=
    D.exists_spaceY_xFin_eq 0 D.nat_le_of_hasLogBound
  -- `gradedLatticeBasis` scales only the string by `u = D.latticeScale 0`. So it is the lattice
  -- basis of the filling data scaled by `u` on the whole space and then by `u⁻¹` on `X₀`.
  have h_lat :
      gradedLatticeBasis D.shape.besselIndexEquiv D.ideleA D.piNIdele (D.latticeScale 0) =
        (Unitary.toUnits (D.latticeScale 0) •
            (toBesselH D.shape (D.N : 𝔸f D.E) (scalarFin D.shape.κ (D.latticeScale 0))⁻¹).1 *
          D.filling.latticeBasis).1 := by
    let u : 𝔸f D.E := (D.latticeScale 0).1
    -- `u⁻¹ = star u` multiplies only the `X₀` rows of the lattice basis.
    have h_prod :
        (toBesselH D.shape (D.N : 𝔸f D.E) (scalarFin D.shape.κ (D.latticeScale 0))⁻¹).1.1 *
            D.filling.latticeBasis.1 =
          fromBlocks 1 0 0 (fromBlocks
            (fromBlocks (star u • Filling.scaleAt (star D.piNIdele⁻¹.1) D.shape.k₀) 0
              (of fun (_ : Unit) (j : D.shape.κ) ↦
                if j = D.shape.k₀ then (D.piNIdele * star D.piNIdele)⁻¹.1 else 0) 1)
            0 0 1) := by
      have h_embed (a : Gf D.E D.shape.κ) : (toBesselH D.shape (D.N : 𝔸f D.E) a).1.1 =
          fromBlocks 1 0 0 (fromBlocks (fromBlocks a.1.1 0 0 1) 0 0 1) := rfl
      rw [h_embed, ← map_inv]
      simp [u, filling, besselLatticeBasis, fromBlocks_multiply, scalarFin,
        ← Unitary.star_eq_inv, smul_eq_diagonal_mul]
    have h_unit (c : 𝔸f D.E) : u * (star u * c) = c := by simp [u, ← mul_assoc]
    rw [Units.val_mul, Units.val_smul, smul_mul_assoc, h_prod]
    -- Compare the entries: equal indices give the scalars, by `h_unit`. Otherwise both are 0, as
    -- the string indices `a`, `ϱ`, `2 ϱ - b` for `a, b < ϱ` are different.
    simp [u, h_unit, ← ext_iff, besselIndexEquiv, gradedLatticeBasis, diagonal_apply, smul_def,
      fromBlocks_smul, Matrix.one_apply, Fin.ext_iff, Fin.val_rev]
    and_intros <;> grind
  rw [h_lat] at hγ
  exact
    { isDiscreteSeriesBessel := D.isDiscreteSeriesBessel_filling_besselSystem
      index_eq := rfl
      isIdempotentKernel := D.isCuspKernel_typeKernel_paramW.1
      exists_point_eq := ⟨γ, fun i w ↦ hγ_red ⟨i, w⟩, toUnits (D.latticeScale 0), ext hγ⟩
      central a := (Seesaw.commute_scalarFin a).inv_left }

end New.Data

/-!
## Bessel systems: number of coordinates, target parameter and degree

`New.Data.targetParameter v i` is numbered from 0, and `f` is the number of infinite places.
-/

section DegreeBounds

open _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.Finset _root_.Finset _root_.Real

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- For `i < l` and an infinite place `v`, the difference
`D.targetParameter v i - D.targetParameter v l` of entries of the target parameter lies between `1`
and the lift weight `D.liftWeight (l + 2 - D.k) v`. Here `k = D.k` is the rank of the source, and
`l + 2 - D.k` is truncated subtraction of natural numbers. -/
lemma targetParameter_sub_mem_Icc (v : D.Φ) {i l : ℕ} (hil : i < l) :
    (D.targetParameter v i - D.targetParameter v l : ℝ) ∈ Set.Icc 1
      ↑(D.liftWeight (l + 2 - D.k) v) := by
  -- `1 ≤`: the integers `D.targetParameter v i` strictly decrease. `≤ w`: unfold `targetParameter`;
  -- the entries numbered below `k - 1` are small, the others are `D.halfGap - w`.
  have h_anti : D.targetParameter v l < D.targetParameter v i := D.targetParameter_strictAnti v hil
  rw [Set.mem_Icc]
  norm_cast
  grind [targetParameter_eq]

end New.Data

end DegreeBounds

/-!
## Number of classes, mean values and the standing hypotheses

The ratio of the main second moment to the second moment of the Bessel group is computed exactly
(`New.Data.mainSecondMoment_div_identitySecondMoment_eq`). The sizes of the degree, of the ratio of
the masses and of `N` then give the range of this ratio
(`New.Data.mainSecondMoment_div_identitySecondMoment_mem_Icc`).
-/

namespace New.Data

open _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.GRHReadable.New.Filling _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MulAction _root_.Fintype _root_.GRHReadable.New.Shape _root_.NeZero _root_.NumberField

variable {P : Parameters} (D : Data P)

/-- Since the prime level `N` is at least `2`, the number `N ^ k - 1` is positive. -/
lemma pow_sub_one_pos : (0 : ℝ) < D.N ^ D.k - 1 :=
  sub_pos.mpr (one_lt_pow₀ (mod_cast D.N_prime.one_lt) D.k_pos.ne')

/-- The prime level `N` is at most `b ^ (60 n)`, where `n` is `D.shape.n`. -/
lemma N_le_pow : (D.N : ℝ) ≤ D.b ^ (60 * D.shape.n) := by
  have h_log : log D.N ≤ 30 * (2 * D.ϱ + 2) * D.logB := by
    simpa [D.m_eq_two_mul_varrho_add_two] using D.log_N_mem_Icc.2
  rw [← log_le_log_iff (Nat.cast_pos.2 D.N_prime.pos) (by positivity), log_pow, log_exp]
  push_cast
  linarith

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.MarkOperator
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.isClosed_unipotentRadical
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Columns end GRHReadable.New.Columns
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Elementary divisors of one scaled Hecke operator on the integral source forms

Let `l` be a place of a marked set `Λ` above a prime `p`, and write `o₀ = D.o₀ p`. This file
applies the theorem on elementary divisors, `New.FrobeniusCycle.elementary_divisors`, to the
normalised Hecke operator `New.Data.IsMarked.scaledHeckeOperator` at `l`, acting on the integral
source forms `New.Data.integralSourceForms`. The a-places that induce `l` or its conjugate form one
orbit under the place named by `-p ^ o₀` (`New.Data.exists_orbit_of_mem_aPlaces`), where the place
named by an integer acts on infinite places by multiplication. This orbit gives a Frobenius cycle.

## Main definitions and results

* `New.Data.IsMarked.exists_frobeniusCycle`: such a Frobenius cycle exists.
* `New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator`: the operator keeps the integral source
  forms and is onto modulo `p ^ j₀` up to a bounded colength.

Notions from other files:
* `New.IsOntoUpToColength`: The endomorphism `y` keeps `M`, and for some natural number `i ≤ c` the
  sum `y (M) + p ^ j₀ • M` has index dividing `p ^ i` in `M` (in the sense of `New.ColengthDvd`):
  `y` is onto on `M` modulo `p ^ j₀` up to an index `p ^ i`.
* `New.Data.IsMarked`: a marked set `Λ` of primes of `E` is disjoint from its complex conjugate,
  each of its primes is induced by an a-place (an element of `D.aPlaces`), `p` is exceptional
  (`New.Data.IsExceptional`), and `p` is below `D.x₁` and not split in the imaginary quadratic
  field.
* `New.Data.integralSourceForms`: the module of the elements of `D.SourceForm` of gauge at most `1`.
* `New.FrobeniusCycle`: ring maps `T.embedding i : W → R` for `i` in `ℤ/N`, alternately even and
  odd, with `T.embedding (i + 1) ≡ T.embedding i ^ P` modulo `p`, where `P = p ^ frobExp` and the
  residue field of `W` has `P ^ N` elements.

## Relation to the literature

An integrally scaled Hecke operator above p, acting on forms at a-places linked in a circle by
Frobenius and conjugation, has elementary divisors of small mean exponent outside a small share. So
using it once per theta lift, to keep divisibility when the partner of an a-place is an a-place,
costs little colength. Slopes of T_p of at most about k/(p+1) for GL(2) over Q and regular p, and
integral scalings of Hecke operators, are known. Related work: Arsovski, Limiting measures of
supersingularities, 2019; Liu–Truong–Xiao–Zhao, Slopes of modular forms and geometry of eigencurves,
2023; Fakhruddin–Pilloni, Hecke operators and the coherent cohomology of Shimura varieties, 2021.
-/

namespace New.Data

open _root_.GRHReadable.Finset _root_.Finset _root_.ZMod _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.New.Columns _root_.GRHReadable.New.Parameters _root_.GRHReadable.RingHom _root_.RingHom _root_.Module _root_.Real _root_.IsLocalization _root_.IsLocalization.AtPrime _root_.NumberField

/-- Let `T` be a Frobenius cycle with `N` letters: a cycle of `N` ring maps from a local ring `W`,
each congruent modulo the prime `p = T.p` to the `P`-th power of the one before, with
`P = p ^ T.frobExp`; put `q = P ^ N`, the size of the residue field. Let `13 ≤ p < D.x₁`, let
`0 < T.frobExp ≤ r`, where `r = D.ceilLogLifts p` is the least natural number with `D.m ≤ p ^ r`,
let `N` be at most the number of infinite places, and let `D.m ≤ T.frobExp * N`. With `k = D.k`,
`a = D.a` and `θ = 1 / (m ^ 2 f)` for the numerical parameters `m = D.m`, `f = D.f` of the data, the
size conditions `IsLargeDegree` then hold: `0 < r`, `2 r ≤ k`, `0 < θ ≤ 1`, `a ^ 4 ≤ q` and
`(N k log q / θ) ^ 5 P ^ (3 r) ≤ a`. -/
theorem isLargeDegree_of_le_card {P : Parameters} (D : Data P) {N : ℕ} [NeZero N] {W O : Type}
    [CommRing W] [IsLocalRing W] [CommRing O] (T : FrobeniusCycle N W O) (h13 : 13 ≤ T.p)
    (hp : T.p < D.x₁) (hfrobExp_pos : 0 < T.frobExp)
    (hfrobExp_le : T.frobExp ≤ D.ceilLogLifts T.p)
    (hN_le : N ≤ Fintype.card D.Φ) (hm_le : D.m ≤ T.frobExp * N) :
    T.IsLargeDegree D.k D.a (D.ceilLogLifts T.p) (1 / (D.m ^ 2 * D.f)) := by
  have : Fact T.p.Prime := ⟨T.prime⟩
  have hq : T.q = T.p ^ (T.frobExp * N) := (pow_mul _ _ _).symm
  refine
    { block_pos := hfrobExp_pos.trans_le hfrobExp_le
      two_mul_block_le := D.nat_le_of_hasLogBound
      proportion_pos := one_div_pos.2 (HasLogBound.pos D)
      proportion_le_one := D.le_of_hasLogBound
      degree_pow_le := ?_
      le_degree := ?_ }
  · -- `q = p ^ (frobExp * N) ≥ 3 ^ m ≥ exp m ≥ exp (logB * 5)`
    have h_three : 3 ^ D.m ≤ T.q := by
      rw [hq]
      exact (Nat.pow_le_pow_right (by norm_num) hm_le).trans (Nat.pow_le_pow_left (by lia) _)
    rw [← Nat.cast_le (α := ℝ), Nat.cast_pow]
    calc (D.a : ℝ) ^ 4 ≤ exp (D.logB * 5) := D.le_of_hasLogBound
      _ ≤ exp 1 ^ D.m := (exp_le_exp.2 D.le_of_hasLogBound).trans_eq (exp_one_pow _).symm
      _ ≤ 3 ^ D.m := by grw [exp_one_lt_three.le]
      _ ≤ T.q := mod_cast h_three
  · -- `log q ≤ frobExp N log x₁` and `T.P ^ (3 * ceilLogLifts p) ≤ √b`, since `p < x₁`.
    -- The final bound compares magnitudes; it uses `hfrobExp_upper` and `hN_upper`.
    have hfrobExp_upper : D.HasLogUpper T.frobExp (Real.log D.logX₁) :=
      D.hasLogUpper_of_le hfrobExp_le
    have hN_upper : D.HasLogUpper N (11 * D.logX + (Real.log D.logB / 5 + P.constantBound)) :=
      D.hasLogUpper_of_le hN_le
    have h_logX₁ : 0 < D.logX₁ := HasLogBound.pos D
    have h_log : Real.log T.q ≤ T.frobExp * N * D.logX₁ := by
      rw [hq, Nat.cast_pow, Real.log_pow, Nat.cast_mul]
      gcongr
      exact (log_le_iff_le_exp (by positivity)).2 hp.le
    have h_pow : (D.x₁ ^ T.frobExp) ^ (3 * D.ceilLogLifts T.p) ≤ √D.b := by
      have h_exp : T.frobExp * (3 * D.ceilLogLifts T.p) ≤ 3 * l₀ D.towerExp ^ 2 := by
        grw [hfrobExp_le, (ceilLogLifts_le_l₀ : D.ceilLogLifts T.p ≤ l₀ D.towerExp), sq,
          mul_left_comm]
      calc (D.x₁ ^ T.frobExp) ^ (3 * D.ceilLogLifts T.p) = D.x₁ ^
             (T.frobExp * (3 * D.ceilLogLifts T.p)) :=
            (pow_mul _ _ _).symm
        _ ≤ D.x₁ ^ (3 * l₀ D.towerExp ^ 2) := pow_le_pow_right₀ (one_le_exp h_logX₁.le) h_exp
        _ ≤ √D.b := D.x₁_pow_le_sqrt_b
    calc ((N : ℝ) * D.k * Real.log T.q / (1 / (D.m ^ 2 * D.f))) ^ 5 *
          (T.P : ℝ) ^ (3 * D.ceilLogLifts T.p)
        ≤ ((N : ℝ) * D.k * (T.frobExp * N * D.logX₁) / (1 / (D.m ^ 2 * D.f))) ^ 5 * √D.b := by
          grw [h_log, T.p.cast_pow, hp, h_pow]
      _ ≤ (D.a : ℝ) := D.le_of_hasLogBound

/-- For a Frobenius cycle with `N = ℓ + ℓ` letters, prime `p = T.p` and `P = p ^ T.frobExp`, where
`0 < T.frobExp ≤ r` and `r = D.ceilLogLifts p` is the least natural number with `D.m ≤ p ^ r`, the
divisor constant `c = T.divisorConstant D.k a r = N a (P ^ (-2 r) + r ^ 2 / (k P))` for `k = D.k`
and `a = D.a` satisfies `3 c ≤ 12 a ℓ / (m p)`, with `m = D.m`. -/
theorem three_mul_divisorConstant_le {P : Parameters} (D : Data P) {N ℓ : ℕ} [NeZero N] {W O : Type}
    [CommRing W] [IsLocalRing W] [CommRing O] (T : FrobeniusCycle N W O)
    (hfrobExp_pos : 0 < T.frobExp) (hfrobExp_le : T.frobExp ≤ D.ceilLogLifts T.p) (hℓ : ℓ + ℓ = N) :
    3 * T.divisorConstant D.k D.a (D.ceilLogLifts T.p) ≤ 12 * (D.a * ℓ : ℕ) / (D.m * T.p) := by
  -- Each of the two terms of the bracket in `T.divisorConstant` is at most `1 / (m p)`.
  have : Fact T.p.Prime := ⟨T.prime⟩
  set r : ℕ := D.ceilLogLifts T.p
  have hp_pos : (0 : ℝ) < T.p := mod_cast T.prime.pos
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  have hk_pos : (0 : ℝ) < D.k := HasLogBound.pos D
  have hp_le : T.p ≤ T.P := Nat.le_self_pow hfrobExp_pos.ne' T.p
  have hP_pos : (0 : ℝ) < T.P := hp_pos.trans_le (mod_cast hp_le)
  have h_first : D.m * T.p ≤ T.P ^ (2 * r) :=
    calc D.m * T.p ≤ T.p ^ r * T.p ^ r :=
          Nat.mul_le_mul (le_pow_clog T.prime.one_lt D.m)
            (Nat.le_self_pow (hfrobExp_pos.trans_le hfrobExp_le).ne' T.p)
      _ = T.p ^ (2 * r) := by rw [two_mul, pow_add]
      _ ≤ T.P ^ (2 * r) := Nat.pow_le_pow_left hp_le _
  have h_second : (r ^ 2 / (D.k * T.P) : ℝ) ≤ 1 / (D.m * T.p) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_assoc]
    exact mul_le_mul (D.le_of_hasLogBound : (r ^ 2 * D.m : ℝ) ≤ D.k) (mod_cast hp_le) hp_pos.le
      hk_pos.le
  calc 3 * T.divisorConstant D.k D.a r
      = 3 * (N * D.a * (1 / T.P ^ (2 * r) + r ^ 2 / (D.k * T.P))) := by
        rw [FrobeniusCycle.divisorConstant]
    _ ≤ 3 * (N * D.a * (1 / (D.m * T.p) + 1 / (D.m * T.p))) := by
      gcongr
      exact_mod_cast h_first
    _ = 12 * (D.a * ℓ : ℕ) / (D.m * T.p) := by
      rw [show (N : ℝ) = ℓ + ℓ by exact_mod_cast hℓ.symm]
      push_cast
      ring

/-- Let `p` be inert in the imaginary quadratic field of discriminant datum `P.d`
(`chiK P.d p = -1`), let `o₀` be odd, let `τ` be an a-place and let `N` be the order of the `o₀`-th
power of the place named by `-p`. Then some injective family `t` of places, indexed modulo `N`, goes
from each member to the next by multiplication with the place named by `-p ^ o₀` and consists of
exactly the a-places that induce the same prime as `τ` or its conjugate prime. -/
theorem exists_orbit_of_mem_aPlaces {P : Parameters} {p : ℕ} (D : Data P) [Fact p.Prime]
    [PadicPlace p]
    (h_inert : chiK P.d p = -1) (ho₀_odd : Odd (D.o₀ p)) {τ : D.Φ} (hτ : τ ∈ D.aPlaces)
    [NeZero (orderOf (D.placeOfInt (-p) ^ D.o₀ p))] :
    ∃ t : ZMod (orderOf (D.placeOfInt (-p) ^ D.o₀ p)) → D.Φ,
      t.Injective ∧
      (∀ i : ZMod (orderOf (D.placeOfInt (-p) ^ D.o₀ p)),
        t (i + 1) = D.placeOfInt (-p ^ D.o₀ p) * t i) ∧
      ∀ σ : D.Φ,
        σ ∈ Set.range t ↔
          σ ∈ D.aPlaces ∧
          (inducedPlace σ = inducedPlace τ ∨ inducedPlace σ = star (inducedPlace τ)) := by
  set o : ℕ := D.o₀ p
  let c : D.Φ := D.placeOfInt (-p) ^ o
  refine ⟨fun i ↦ c ^ i.val * τ, fun _ _ ↦ ?_, fun i ↦ ?_, fun σ ↦ ?_⟩
  · simp [c, pow_inj_mod, ← natCast_eq_natCast_iff']
  · simp [← ho₀_odd.neg_pow, ← placeOfInt_pow, c, _root_.pow_succ', val_add, val_one_eq_one_mod,
      mul_assoc]
  · -- The places inducing `inducedPlace τ` or its conjugate are the `placeOfInt (-p) ^ i * τ`, and
    -- such a place is an a-place exactly if `o ∣ i`.
    have h_aPlace_iff (i : ℕ) : D.placeOfInt (-p) ^ i * τ ∈ D.aPlaces ↔ o ∣ i := by
      simp_all [o, aPlaces, o₀, orderOf_dvd_iff_pow_eq_one]
    have h_range : σ ∈ Set.range (fun i : ZMod (orderOf c) ↦ c ^ i.val * τ) ↔
        ∃ k : ℕ, D.placeOfInt (-p) ^ (o * k) * τ = σ := by
      simp [natCast_zmod_surjective.exists, c, pow_mul]
    rw [h_range, inducedPlace_eq_or_star_iff h_inert]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨(h_aPlace_iff _).2 (dvd_mul_right o k), o * k, rfl⟩
    · rintro ⟨h_mem, i, rfl⟩
      obtain ⟨k, rfl⟩ := (h_aPlace_iff i).1 h_mem
      exact ⟨k, rfl⟩

section Ring

open _root_.ComplexConjugate

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p] {l : FinPlace D.E}

/-- Let `D` be data for the parameters `P`, let `p` be inert in the imaginary quadratic field, let
`l` be a split finite place of `D.E` and let `e` be odd. The infinite places form a group `(ℤ/q₁)ˣ`,
in which an integer prime to `q₁` names its class; let `σ'` be the product of `σ` and the place
named by `-p ^ e`, and let the primes induced by both through `ιₚ : ℂ → ℂ_p` be `l` or its
conjugate. For every `x` in the valuation ring of `l`, the image of `x` under `letterEmbedding σ'`
is congruent modulo `p` to the `p ^ e`-th power of its image under `letterEmbedding σ`. -/
lemma dvd_letterEmbedding_sub_pow {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime]
    [PadicPlace p] {l : FinPlace D.E} (h_inert : chiK P.d p = -1) (hl : l.IsSplit) {e : ℕ}
    (he : Odd e) {σ σ' : D.Φ} (h_next : σ' = D.placeOfInt (-p ^ e) * σ)
    (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l)
    (hσ' : inducedPlace σ' = l ∨ inducedPlace σ' = star l) (x : l.valuationSubringAtPrime D.E) :
    (p : embValRing) ∣ letterEmbedding σ' hσ' x - letterEmbedding σ hσ x ^ p ^ e := by
  -- Reduce modulo `p`. It is enough to compare the two ring maps on the integers of `E`. There
  -- the automorphism `g` named by `-p ^ e` satisfies `g a ≡ (star a) ^ p ^ e`.
  have : CharP (embValRing ⧸ Ideal.span {(p : embValRing)}) p :=
    CharP.quotient _ p not_isUnit_natCast_embValRing
  let red : embValRing →+* embValRing ⧸ Ideal.span {(p : embValRing)} := Ideal.Quotient.mk _
  let j : 𝓞 D.E →+* l.valuationSubringAtPrime D.E := algebraMap _ _
  let ψ : 𝓞 D.E →+* embValRing ⧸ Ideal.span {(p : embValRing)} :=
    (red.comp (letterEmbedding σ hσ)).comp j
  let g : 𝓞 D.E →+* 𝓞 D.E := galOfPlaceInt (P.placeOfInt D.towerExp (-p ^ e))
  have h_frob (a : 𝓞 D.E) : ψ (g a) = ψ (star a) ^ p ^ e := by
    have h_dvd : ψ p ∣ ψ (star a ^ p ^ e - g (star (star a))) :=
      map_dvd ψ (natCast_dvd_pow_sub_galOfPlaceInt_star h_inert he (star a))
    have hp_zero : ψ p = 0 := (map_natCast ψ p).trans (CharP.cast_eq_zero _ p)
    rwa [hp_zero, zero_dvd_iff, map_sub, map_pow, star_star, sub_eq_zero, eq_comm] at h_dvd
  -- Exactly one of `σ` and `σ'` induces `l`, so exactly one embedding is conjugated.
  have h_shift (a : 𝓞 D.E) :
      letterEmbedding σ' hσ' (j (star a)) = letterEmbedding σ hσ (j (g a)) := by
    have hl_ne : star l ≠ l := hl
    have h_conj : inducedPlace σ' = star (inducedPlace σ) := by
      rw [h_next, D.inducedPlace_neg_pow_mul_of_odd h_inert he]
    have h_emb : Φ σ (g a : D.E) = Φ σ' a := by
      rw [h_next, mul_comm _ σ, phi_mul]
      rfl
    ext
    rw [coe_letterEmbedding, coe_letterEmbedding, embeddingToward, embeddingToward, h_conj]
    obtain h | h := hσ
    · rw [h, ite_eq_right hl_ne, ite_eq_left rfl]
      change Φ σ' (star (star (a : D.E))) = Φ σ (g a : D.E)
      rw [star_star, h_emb]
    · rw [h, star_star, ite_eq_left rfl, ite_eq_right hl_ne]
      change Φ σ' (star (a : D.E)) = Φ σ (star (g a : D.E))
      rw [map_star_complex, map_star_complex, h_emb]
  have h_hom : red.comp (letterEmbedding σ' hσ') =
      (iterateFrobenius _ p e).comp (red.comp (letterEmbedding σ hσ)) := by
    refine ringHom_ext l.asIdeal.primeCompl (RingHom.ext fun a ↦ ?_)
    obtain ⟨b, rfl⟩ : ∃ b : 𝓞 D.E, star b = a := star_involutive.surjective a
    change red (letterEmbedding σ' hσ' (j (star b))) = ψ (star b) ^ p ^ e
    rw [h_shift, ← h_frob b]
    rfl
  exact Ideal.mk_span_eq_iff_dvd_sub.1 (RingHom.congr_fun h_hom x)

/-- Let `Λ` be a marked set for `p`, let `l ∈ Λ`, and let `o₀ = D.o₀ p`, the order modulo `q₀` of
the place named by the integer `-p`. Let `o₀ N` be the order of this place itself, and let `t i`,
for `i` modulo `N`, be infinite places that induce `l` or its conjugate, with `t (i + 1)` the place
named by `-p ^ o₀` times `t i`. Then the maps `New.Data.letterEmbedding (t i)` from the valuation
ring of `l` to the ring `embValRing` of `p`-integral complex numbers form a Frobenius cycle for the
prime `p` and the exponent `o₀`: each is congruent modulo `p` to the `p ^ o₀`-th power of the one
before, and a letter `i` is flagged as even (`isEven`) exactly if `t i` induces `l`, so parities
alternate. -/
theorem IsMarked.exists_frobeniusCycle {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime]
    [PadicPlace p] {l : FinPlace D.E} {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (hl : l ∈ Λ)
    {N : ℕ} (h_order : orderOf (D.placeOfInt (-p)) = D.o₀ p * N) {t : ZMod N → D.Φ}
    (ht_succ : ∀ i : ZMod N, t (i + 1) = D.placeOfInt (-p ^ D.o₀ p) * t i)
    (ht_ind : ∀ i : ZMod N, inducedPlace (t i) = l ∨ inducedPlace (t i) = star l) :
    ∃ T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing,
      T.p = p ∧
      T.frobExp = D.o₀ p ∧
      (∀ i : ZMod N, T.isEven i ↔ inducedPlace (t i) = l) ∧
      ∀ i : ZMod N, T.embedding i = letterEmbedding (t i) (ht_ind i) := by
  classical
  obtain ⟨h_inert, -, h_odd, -⟩ : D.IsExceptional p := hΛ.isExceptional
  have h_split : l.IsSplit := hΛ.isSplit hl
  have h13 : 13 ≤ p := P.thirteen_le_of_chiK_ne_one Fact.out hΛ.isSmallNonsplit.2
  obtain ⟨w, hw⟩ : ∃ w : ℂ, p = w ^ 2 := (Complex.isSquare p).exists_sq
  have hw_mem : w ∈ embValRing := by simpa [hw, pow_le_one_iff] using natCast_mem embValRing p
  refine ⟨{
    p := p
    frobExp := D.o₀ p
    embedding i := letterEmbedding (t i) (ht_ind i)
    isEven i := decide (inducedPlace (t i) = l)
    sqrtPrime := ⟨w, hw_mem⟩
    prime := Fact.out
    five_le_P := (by lia : 5 ≤ p).trans (Nat.le_self_pow h_odd.pos.ne' p)
    sqrtPrime_sq := Subtype.ext hw.symm
    frobenius_congr i := dvd_letterEmbedding_sub_pow h_inert h_split h_odd (ht_succ i) _ _
    isEven_succ i := ?_
    card_residueField := ?_ }, rfl, rfl, fun i ↦ decide_eq_true_iff, fun i ↦ rfl⟩
  · -- Multiplication with the place named by `-p ^ o₀` exchanges `l` and `star l`.
    rw [ht_succ, D.inducedPlace_neg_pow_mul_of_odd h_inert h_odd]
    obtain h | h := ht_ind i <;> simp [h, h_split]
  · rw [hΛ.isExceptional.card_residueField (hΛ.natCast_mem_asIdeal hl), h_order, pow_mul]

end Ring

/-- Let `Λ` be a marked set of finite places above `p`, let `l ∈ Λ`, and let `j₀` be a natural
number. The scaled Hecke operator at `l` acts on `D.SourceForm`, the forms of weight `D.columnCount`
and level `D.levelX 0`; it is `p ^ A` times the Hecke operator of index `r` at `l`, where
`A = D.heckeScalingExponent l` is `D.a` times the number of a-places inducing `l` and
`r = D.ceilLogLifts p` is least with `m ≤ p ^ r`. It maps the module of integral source forms (gauge
at most `1`) to itself, and it is onto modulo `p ^ j₀` up to an index dividing `p ^ i` for some
natural `i ≤ (12 A / (m p) + j₀ / (m ^ 2 f)) * dim`, the divisions being those of real numbers. Here
`m = D.m` and `f = D.f` are the numerical parameters of `D`, and `dim` is the complex dimension of
`D.SourceForm`. -/
theorem IsMarked.isOntoUpToColength_scaledHeckeOperator {P : Parameters} {p : ℕ} {D : Data P}
    [Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (j₀ : ℕ)
    {l : FinPlace D.E} (hl : l ∈ Λ) :
    IsOntoUpToColength (p : embValRing) D.integralSourceForms j₀ (hΛ.scaledHeckeOperator ⟨l, hl⟩)
      ((12 * D.heckeScalingExponent l / (D.m * p) + 1 / (D.m ^ 2 * D.f) * j₀) *
        finrank ℂ D.SourceForm) := by
  classical
  -- The a-places that induce `l` or `star l` form one orbit `t` under the place named by `-p ^ o₀`.
  -- Apply the bound for the edge Hecke operator to the Frobenius cycle of this orbit.
  have h_orbits : D.HasExceptionalOrbits p := hΛ.isExceptional.hasExceptionalOrbits
  have h_odd : Odd (D.o₀ p) := h_orbits.odd_o₀
  obtain ⟨hp_lt, h_nonsplit⟩ : D.IsSmallNonsplit p := hΛ.isSmallNonsplit
  obtain ⟨τ, hτ, hτl⟩ : ∃ τ ∈ D.aPlaces, inducedPlace τ = l := hΛ.induced_by_aPlace l hl
  set N : ℕ := orderOf (D.placeOfInt (-p) ^ D.o₀ p) with hN_def
  have hN : orderOf (D.placeOfInt (-p)) = D.o₀ p * N := by
    have h_dvd : D.o₀ p ∣ orderOf (D.placeOfInt (-p)) := orderOf_map_dvd _ _
    rw [hN_def, orderOf_pow_of_dvd h_odd.pos.ne' h_dvd, Nat.mul_div_cancel' h_dvd]
  have : NeZero N := .of_pos (orderOf_pos _)
  obtain ⟨t, ht_inj, ht_succ, ht_range⟩ : ∃ t : ZMod N → D.Φ, t.Injective ∧
      (∀ i : ZMod N, t (i + 1) = D.placeOfInt (-p ^ D.o₀ p) * t i) ∧
      ∀ σ : D.Φ, σ ∈ Set.range t ↔
        σ ∈ D.aPlaces ∧ (inducedPlace σ = l ∨ inducedPlace σ = star l) := by
    simpa only [hτl] using D.exists_orbit_of_mem_aPlaces hΛ.isExceptional.chiK_eq_neg_one h_odd hτ
  have ht_ind (i : ZMod N) : inducedPlace (t i) = l ∨ inducedPlace (t i) = star l :=
    ((ht_range _).1 ⟨i, rfl⟩).2
  obtain ⟨T, hT_p, hT_o₀, hT_even, hT_ι⟩ :
      ∃ T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing,
        T.p = p ∧ T.frobExp = D.o₀ p ∧
        (∀ i : ZMod N, T.isEven i ↔ inducedPlace (t i) = l) ∧
        ∀ i : ZMod N, T.embedding i = letterEmbedding (t i) (ht_ind i) :=
    hΛ.exists_frobeniusCycle hl hN ht_succ ht_ind
  have h_nonunit : ¬IsUnit (T.p : embValRing) := by
    simpa only [hT_p] using not_isUnit_natCast_embValRing
  have hι (i : ZMod N) (x : l.valuationSubringAtPrime D.E) :
      T.embedding i x = (if T.isEven i then Φ (t i) else (Φ (t i)).comp (starRingEnd D.E)) x := by
    simp only [hT_ι, hT_even, coe_letterEmbedding, embeddingToward]
  have h_exponent : heckeScalingExponent l = D.a * #{i : ZMod N | T.isEven i} := by
    have h_image : {σ ∈ D.aPlaces | inducedPlace σ = l} = image t {i : ZMod N | T.isEven i} := by
      ext σ
      simp only [mem_filter, mem_image, mem_univ, true_and, hT_even]
      constructor
      · rintro ⟨hσ_top, hσ_ind⟩
        obtain ⟨i, rfl⟩ : σ ∈ Set.range t := (ht_range σ).2 ⟨hσ_top, .inl hσ_ind⟩
        exact ⟨i, hσ_ind, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨((ht_range (t i)).1 ⟨i, rfl⟩).1, hi⟩
    rw [heckeScalingExponent, h_image, card_image_of_injective _ ht_inj]
  have hfrobExp_pos : 0 < T.frobExp := h_odd.pos.trans_eq hT_o₀.symm
  have hfrobExp_le : T.frobExp ≤ D.ceilLogLifts T.p := by
    simpa only [hT_o₀, hT_p] using h_orbits.o₀_le_ceilLogLifts
  have h_large : T.IsLargeDegree D.k D.a (D.ceilLogLifts p) (1 / (D.m ^ 2 * D.f)) := by
    have hm : D.m ≤ T.frobExp * N :=
      (le_of_dvd (orderOf_pos _) h_orbits.m_dvd_orderOf).trans_eq (by rw [hN, hT_o₀])
    have h13 : 13 ≤ p := P.thirteen_le_of_chiK_ne_one Fact.out h_nonsplit
    rw [← hT_p] at h13 hp_lt
    simpa only [hT_p] using
      D.isLargeDegree_of_le_card T h13 hp_lt hfrobExp_pos hfrobExp_le orderOf_le_card_univ hm
  have h_cost : 3 * T.divisorConstant D.k D.a (D.ceilLogLifts p) ≤
      12 * D.heckeScalingExponent l / (D.m * p) := by
    simpa only [hT_p, h_exponent] using
      D.three_mul_divisorConstant_le T hfrobExp_pos hfrobExp_le T.card_isEven_add_self
  -- The constant of the Frobenius cycle is at most the stated one.
  obtain ⟨h_stable, i, hi, h_index⟩ :
      IsOntoUpToColength (p : embValRing) D.integralSourceForms j₀ (hΛ.scaledHeckeOperator ⟨l, hl⟩)
        ((3 * T.divisorConstant D.k D.a (D.ceilLogLifts p) + 1 / (D.m ^ 2 * D.f) * j₀) *
          finrank ℂ D.SourceForm) := by
    simpa only [hT_p] using Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle hΛ hl
      l.valuationSubringAtPrime_eq_valuationSubring T h_nonunit hT_p (.ofInjective t ht_inj)
      ht_range hι h_exponent h_large j₀
  exact ⟨h_stable, i, hi.trans (by grw [h_cost]), h_index⟩

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.ValuationAtNonSplitPrimes
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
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

/-- Let `ω` be the twisted Weil action of the theta lift `D.liftKernel ϑ j`, `a` an element of
the finite adelic unitary group of `X_j`, and `ψ` a datum fixed, under `b ↦ ω (1, b)`, by
`maxCompactAt _ l`, the elements of the maximal compact group
`stdLevel` that are `1` away from the split prime `l` and its conjugate. For `b` in `stdLevel`, the
operator `ω (a, b)` commutes at `ψ` with the Hecke operator of index `i` at `l`. -/
lemma liftKernel_omega_heckeSplit (ϑ : D.TameChar) (j : ℕ) {l : FinPlace D.E}
    (hl_split : star l ≠ l) (i : ℕ) {ψ : (D.homX j).finitePart}
    (hψ_sph : ψ ∈ levelSpace (liftTargetRep ϑ j) (maxCompactAt (D.X (j + 1)) l))
    (a : Gf D.E (D.X j)) {b : Gf D.E (D.X (j + 1))} (hb : b ∈ stdLevel D.E (D.X (j + 1))) :
    (D.liftKernel ϑ j).ω (a, b) (heckeSplit (liftTargetRep ϑ j) hl_split i ψ) =
      heckeSplit (liftTargetRep ϑ j) hl_split i ((D.liftKernel ϑ j).ω (a, b) ψ) := by
  let k := D.liftKernel ϑ j
  let ρ : Representation ℂ (Gf D.E (D.X (j + 1))) (D.homX j).finitePart := liftTargetRep ϑ j
  calc k.ω (a, b) (heckeSplit ρ hl_split i ψ) = k.ω (a, 1) (ρ b (heckeSplit ρ hl_split i ψ)) := by
        simp [k, ρ, Kernel.omega_omega]
    _ = k.ω (a, 1) (heckeSplit ρ hl_split i (ρ b ψ)) := by
        rw [heckeSplit_comm_of_atPlace_mem hl_split i hψ_sph (mem_stdLevel_iff.1 hb l)]
    _ = heckeSplit ρ hl_split i (k.ω (a, 1) (ρ b ψ)) :=
        map_heckeSplit hl_split i _ (by simp [k, ρ, Kernel.omega_omega])
    _ = heckeSplit ρ hl_split i (k.ω (a, b) ψ) := by simp [k, ρ, Kernel.omega_omega]

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.UnfoldingStages
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Grading end GRHReadable.New.Grading
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.TensorChain end GRHReadable.New.TensorChain
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Unfolding the chain of lifts: double lifts and the functions of the unfolding

A double theta integral over two definite unitary groups is a coefficient of the composite of two
lifts. Two unfolding steps give the double lift of the finite evaluation. Starting from `𝒲_φ`, each
unfolding step then gives an equivariant function on the next group `R_j`. Their supports are
bounded when the source form is ramified.

## Main definitions and results

* `New.Seesaw.DoubleLiftData.exists_integral_constTermAtStringMap_mul_eq`: take the product of two
  constant terms. Integrate it over the Bessel subgroup `New.Grading.besselGroup` of `Y'`, and over
  that of `Y` against an equivariant function `W`. The result is an integral over the unitary group
  of `X`. Its integrand is `W` times a constant times a theta integral over the unitary group of
  `X'`. The theta integral is of the datum translated by `New.Seesaw.stackedStringMap` and cut down
  along `New.Seesaw.DoubleLiftData.splitting`.
* `New.Data.unfoldStage`: the function `𝒲_{k+1}` that the first `k + 1` unfolding steps leave;
  `New.Data.exists_unfoldStage_eq_algFormCoeff` evaluates it after each double lift.
* `New.Data.hasLatticeBounds_of_unfoldStage_ne_zero`: the support lemma, in terms of graded
  lattices.

Notions from other files:
* `New.Grading`: A presentation of a hermitian space as a definite part `X` (grade 0) plus a string
  of `s` graded basis vectors; `Y.inclX` embeds the unitary group of `X`.
* `New.Seesaw.DoubleLiftData`: For gradings `Y, Y', Y''` of `V, V', V''`, it identifies the
  grade-zero part of V⁻ ⊕ V'' with X⁻ ⊕ X'' plus hyperbolic planes.
* `New.Space.Splitting.zeroTerm`: For a splitting with frames `i`, `k`, the map that sends a datum f
  to y ↦ the mean of f(i y + k b) over adelic vectors b modulo rational ones.
* `New.Seesaw.flipSum`: For hermitian spaces V and V'', the orthogonal sum V⁻ ⊕ V'' of V with its
  form negated and V''.
* `New.Seesaw.stackedStringMap`: The adelic map (T*, T') from V' to V⁻ ⊕ V'', where
  `T = Y.stringMap Y'` and `T' = Y'.stringMap Y''`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work. See
`Lib.Weil.CompactLift.DefiniteThetaLift` for sources.
-/

/-!
## Two unfolding steps and the double lift of the finite evaluation

Notation as in `New.UpperBound.Seesaw.EdgePairEvaluation`. `D : New.Seesaw.DoubleLiftData X'' q Y Y'
Y''` describes three graded spaces `V, V', V''` with definite parts. `New.Seesaw.arrowProduct` joins
data on `Hom (V, V')` and `Hom (V', V'')`, and `New.Seesaw.tripleWeil` is the joint Weil action.
`New.stdSpace E X` is the standard definite space on `X`, and `(stdSpace E X).quotMeasure`
integrates over its unitary group modulo rational points. `New.Grading.constTermAtStringMap` is the
constant term at the map `Y.stringMap Y'` along maps of positive degree. `New.algFormCoeff 1 t φ` is
the coefficient of an algebraic form `φ` at a linear form `t`.
-/

/-! ## The functions produced by the unfolding -/

namespace New.Data

open scoped _root_.Pointwise

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Function _root_.Function _root_.UniqueFactorizationMonoid _root_.Multiset _root_.IsDedekindDomain.HeightOneSpectrum _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.Space _root_.GRHReadable.New.Grading _root_.GRHReadable.New.stdLattice _root_.GRHReadable.New.Rows _root_.Prod _root_.GRHReadable.New.Modulus _root_.ProbabilityTheory _root_.GRHReadable.New.TensorChain
variable {P : Parameters} {D : Data P}

section Stages

variable (ϑ : D.TameChar) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
  (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (y : ∀ k : ℕ, Gf D.E (D.Y k))

/-- An idele that generates the ideal `Q`: the generator of `π_M Q` divided by that of `π_M`. -/
noncomputable def twistIdele : (𝔸f D.E)ˣ := (D.twistModulus ϑ 1).generator / D.chosenIdele

end Stages

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.Cut
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The outer variables: finitely many classes, with weights

Let `G_j = Gf D.E (D.Y j)` be the finite adelic unitary group of the hermitian space `Y_j` over the
CM field `D.E`. For each `j ≤ 2ϱ + 1` and each tame character `ϑ` we choose a finite set `Ω_j` of
classes of `G_j` modulo the level `levelY ϑ j`, with multiplicities that divide a power of
`q = ϑ.normQ`. The file defines the weighted sum of a function over `Ω_0 × ⋯ × Ω_{k-1}` and proves
that it is invariant under the levels `D.levelX j` and has coefficients integral away from `q`.

Notions from other files:
* A tame character `ϑ` is an automorphic character of `U(1)` of weight `0` with a finite set `ϑ.Q`
  of places as modulus, and `ϑ.normQ` is the product of the norms of these places.
* The chosen places are the prime divisors of `D.piM`; they lie above the primes `p₀` and `p₁` of
  the data `D`.
* `stdLevel D.E (D.Y j)` is the stabiliser in `G_j` of the standard lattice, and `levelY ϑ j` its
  subgroup of elements that reduce to `1` at the chosen places and at the places of `ϑ.Q`.
* `localLevel n S` is the group of points that are integral at every place in `S`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

open _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.MulAction
noncomputable section
namespace New.Data
open _root_.GRHReadable.New.Gf _root_.GRHReadable.New.Seesaw _root_.IsTopologicalGroup
variable {P : Parameters} {D : Data P} (ϑ : D.TameChar)

/-! ### The cuts -/

/-- A cut for the `j`-th outer variable: a finite set `T` of classes of `G_j = Gf D.E (D.Y j)`
modulo the level `levelY ϑ j`, used to write integrals over `R_j \ G_j` as finite sums. Here `R_j`
is the finite Bessel subgroup `(D.gradingY j hj).besselFin`. The multiplicity of a class is the
number of translates of `T` under `R_j / (R_j ∩ stdLevel)` that contain it, `stdLevel` the lattice
stabiliser. -/
structure IsStageCut (j : ℕ) (hj : j ≤ 2 * D.ϱ + 1) (T : Finset (Gf D.E (D.Y j) ⧸ levelY ϑ j)) :
    Prop where
  /-- The group `R_j ∩ stdLevel` permutes `T`. -/
  mem_iff_smul_mem : ∀ p : (D.gradingY j hj).besselFin,
    ↑p ∈ stdLevel D.E (D.Y j) → ∀ c : Gf D.E (D.Y j) ⧸ levelY ϑ j, c ∈ T ↔ p • c ∈ T
  /-- The points over `T` are integral at the places that do not divide `ϑ.normQ`. -/
  integral : ∀ x : Gf D.E (D.Y j), ↑x ∈ T →
    x ∈ localLevel (D.Y j) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}
  /-- On `T` the multiplicity divides a power of `ϑ.normQ`. -/
  multiplicity_dvd_pow : ∀ x : Gf D.E (D.Y j), ↑x ∈ T →
    ∃ n : ℕ,
      coverMultiplicity (D.gradingY j hj).besselFin (stdLevel D.E (D.Y j)) T x ∣ ϑ.normQ ^ n
  /-- The multiplicity is nonzero at the points whose `R_j`-orbit meets the lattice bounds. -/
  ne_zero_of_hasBoundedOrbit : ∀ x : Gf D.E (D.Y j),
    (D.gradingY j hj).HasBoundedOrbit (twistIdele ϑ).val j x →
    coverMultiplicity (D.gradingY j hj).besselFin (stdLevel D.E (D.Y j)) T x ≠ 0

/-! ### Sums over the cuts -/

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.NeighbourLattice
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The neighbour lattice of a pair of edges

Take definite spaces with bases indexed by `X ⊕ Unit`, `X'` and `X'' ⊕ Unit`, written `X`, `X'`,
`X''` for short, and let `e` and `e''` be the last basis vectors of the first and of the third. An
explicit unitary carries the standard lattice of `Hom (X', X⁻ ⊕ X'')` to `neighbourLattice`. Away
from `N` this lattice is the standard one with scaled rows. Above `N` it is a neighbour of the
standard lattice, and the translations `neighbourTranslation` represent it modulo its integral
points. The sums `neighbourCosetRep` of these and of scaled rows away from `N` represent the whole
lattice modulo its integral points.

Notions from other files:
* `𝔸f E` is the ring of finite adeles of the CM field `E` and `Ô E` its subring of integral adeles;
  `star` is complex conjugation and `idem S` is the adele that is `1` on `S` and `0` off it.
* `IsSplitLevel P N`: the places above the prime `N` are those in `P` and their conjugates, all
  split of degree one and unramified.
* `IsSplitSquarefree P N π`: the idele `π` is a uniformiser on `P` and a unit elsewhere,
  `N = π π̄`, and `P` does not meet its conjugate.
* `stdLattice E ι` consists of the vectors with integral entries, `integralBox ι S` of those whose
  entries are integral at the places of `S`; `S.conjClosure` is `S` with its conjugate places.
* `residueOverN y` is the adele `y / N` at `P`, for residues `y` modulo `N` at the places of `P`.
* `Gf E ι` is the group of unitary matrices over `𝔸f E` with rows and columns indexed by `ι`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

namespace New.Seesaw

noncomputable section

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.GRHReadable.New.WeilData _root_.Kronecker _root_.GRHReadable.New.Exchange _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Weil _root_.Valued _root_.GRHReadable.New.stdLattice

/-- The basis indices of the sum `X⁻ ⊕ X''` of two definite spaces: those of the first space are
`X ⊕ Unit` and those of the second `X'' ⊕ Unit`, `Unit` indexing a last basis vector. -/
abbrev PairIndex (X X'' : Type) : Type := (X ⊕ Unit) ⊕ X'' ⊕ Unit

end

end New.Seesaw
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.GoodDatum
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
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
# Evaluated data as admissible combinations of glued translates of the vacuum

The data `pointDatumY ϑ k` of the chain of spaces `D.spaceY k`, moved by elements that are integral
away from the level of the twist, are admissible combinations of translates of the vacuum. The
tensor of their evaluations is an admissible combination of the glued translates
`New.Data.gluedVacuum` (`New.Data.exists_isAdmissibleCombination_gluedVacuum`).

Notions from other files:

* `V.finHeisenbergOp x V.vacElem`: the translate of the vacuum of the space `V` by the finite adelic
  vector `x`, in the space `𝒮 V` of the Weil representation `V.ω`.
* `translations ι q d`, `weightedTranslations q d`: the finite adelic vectors `x` such that `d x`
  (respectively each `d i * x i`) is integral at the places not dividing `q`.
* `IsAdmissibleCombination v A q d p B z`: `z` is a finite combination of the `v x` with `x ∈ A`,
  whose coefficients times `d` are integral away from `q` and, if `p` holds, have absolute sum at
  most `B` under every automorphism of `ℂ`.
* `localLevel n S`: the elements of the finite adelic unitary group `Gf E n` that are integral at
  the places of `S`.
* `D.piM`: the integer `π̄₀ π̄₁` of `E`, whose prime divisors are the chosen places.
* An edge of the chain is an arrow `D.spaceY k → D.spaceY (k + 1)`; the pair of edges number `i`
  consists of the arrows from `2 i` to `2 i + 1` and from `2 i + 1` to `2 i + 2`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

/-! ## Scaling factors and the evaluation of a pair of edges -/

/-! ## The Weil action and products of translates of the vacuum -/

namespace New.Data

open _root_.NumberField _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.Space _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.TensorChain

variable {P : Parameters} (D : Data P)

/-- Let `Y j = D.Y j` and `X j = D.X j` be the basis index sets of the spaces `D.spaceY j` and of
the standard definite spaces of rank `D.n j`, for `j ≤ D.m = 2 D.ϱ + 2`, and let `i ≤ D.ϱ`. The
numbers of matrices modulo `D.piM` of the three shapes `Y (2 i + 1) × Y (2 i)`,
`Y (2 i + 2) × Y (2 i + 1)` and `(X (2 i) ⊕ X (2 i + 2)) × X (2 i + 1)` multiply to a divisor of
`D.residueMatrixCount ^ 4`, where `D.residueMatrixCount` is the norm of `D.piM` to the power
`D.n D.m ^ 2`. -/
lemma absNorm_pow_mul_card_dvd_residueMatrixCount_pow {i : ℕ} (hi : i ≤ D.ϱ) :
    absNorm (span {D.piM}) ^ Fintype.card (D.Y (2 * i + 1) × D.Y (2 * i)) *
        absNorm (span {D.piM}) ^ Fintype.card (D.Y (2 * i + 2) × D.Y (2 * i + 1)) *
        Nat.card (PairIndex (D.InitIndex (2 * i)) (D.InitIndex (2 * i + 2)) × D.X (2 * i + 1) →
          Ô D.E ⧸ span {algebraMap (𝓞 D.E) (Ô D.E) D.piM}) ∣
      D.residueMatrixCount ^ 4 := by
  -- All three are powers of the norm of `D.piM`, and all ranks are at most `D.n D.m`.
  have h_m : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
  let r : ℕ := D.n D.m
  have hY (j : ℕ) (hj : j ≤ 2 * i + 2) : Fintype.card (D.Y j) ≤ r := D.card_Y_le (by lia)
  have hX (j : ℕ) (hj : j ≤ 2 * i + 2) : Fintype.card (D.X j) ≤ r :=
    (D.card_X _).trans_le (D.n_mono (by lia))
  have h_exp :
      Fintype.card (D.Y (2 * i + 1)) * Fintype.card (D.Y (2 * i)) +
          Fintype.card (D.Y (2 * i + 2)) * Fintype.card (D.Y (2 * i + 1)) +
          (Fintype.card (D.X (2 * i)) + Fintype.card (D.X (2 * i + 2))) *
            Fintype.card (D.X (2 * i + 1)) ≤ r ^ 2 * 4 :=
    calc
      _ ≤ r * r + r * r + (r + r) * r := by
        gcongr <;> first | exact hY _ (by lia) | exact hX _ (by lia)
      _ = r ^ 2 * 4 := by ring
  have h_bound : D.residueMatrixCount ^ 4 = absNorm (span {D.piM}) ^ (r ^ 2 * 4) := by
    rw [absNorm_piM, ← pow_mul, ← pow_mul, mul_assoc]
  rw [Nat.card_fun, card_Ô_quot_span D.piM_ne_zero, Nat.card_eq_fintype_card, ← pow_add,
    ← pow_add, h_bound]
  exact pow_dvd_pow _ <| by
    simpa only [Fintype.card_prod, Fintype.card_sum (α := D.X (2 * i))] using h_exp

end New.Data
end GRHReadable
end


