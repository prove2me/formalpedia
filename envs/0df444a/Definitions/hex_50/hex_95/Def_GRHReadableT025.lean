-- Prove2me | Definitions.hex_50.hex_95.Def_GRHReadableT025
-- name    : GRHReadableT025
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:29:05.362507+00:00
-- url     : https://prove2.me/theorems/509561b6-116f-5957-ae75-2dc3b4af26b7
-- title:
--   Definitions bundle GRHReadableT025 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 100 declarations of that development: 24 definitions, 11 instances and 65 theorems. The definitions and types are `GRHReadable.New.AdelicU1ClassGroup`, `GRHReadable.New.AlgHeckeChar`, `GRHReadable.New.AlgHeckeChar.character`, `GRHReadable.New.AlgHeckeChar.infinityType`, `GRHReadable.New.Hall.greenCuspidal`, `GRHReadable.New.Hall.moebius`, `GRHReadable.New.Hall.mulMoebius`, `GRHReadable.New.Lift.Chart.extendToBPlus`, `GRHReadable.New.Lift.Chart.extendedCoord`, `GRHReadable.New.Lift.Chart.thetaPhiInvS`, `GRHReadable.New.Period.Dpcris`, `GRHReadable.New.Period.IsAdmissible`, `GRHReadable.New.Period.IsPotentiallyCrystalline`, `GRHReadable.New.Period.IsWeilPair`, `GRHReadable.New.Period.coeffEnd`, `GRHReadable.New.Period.fixedPeriods`, `GRHReadable.New.Period.linearFrob`, `GRHReadable.New.Period.localFieldOf`, `GRHReadable.New.Period.nearOne`, `GRHReadable.New.Period.tensorAction`, `GRHReadable.New.algHeckeChars`, `GRHReadable.New.greenTau`, `GRHReadable.New.labelChar`, `GRHReadable.New.thetaChar`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.StrongApproximation`, `Lib.Adelic.Unitary.Defs`, `Lib.ClassField.GaloisCohomology.KummerCyclicClasses`, `Lib.ClassField.Global.ArtinMap`, `Lib.ClassField.HeckeCharacter.Basic`, `Lib.ClassField.HeckeL.EulerProduct`, `Lib.ClassField.HeckeL.IdelicThetaSum`, `Lib.ClassField.Local.ArtinMap`, `Lib.ClassField.Places.TameInertia`, `Lib.ClassField.Places.ValuationSubrings`, `Lib.General.Geometry.GeometricPoints`, `Lib.General.NumberTheory.SUnitsAndClassNumber`, `Lib.LocalGL.Green.HallAlgebra`, `Lib.LocalGL.Green.TauFunctions`, `Lib.PadicHodge.Crystalline.Basic`, `Lib.PadicHodge.Kisin.Bicommutant`, `Lib.PadicHodge.Kisin.Charts`, `Lib.PadicHodge.PeriodRings.CrystallineRings`, `Lib.PadicHodge.PeriodRings.DeRhamPeriods`, `Lib.PadicHodge.TateSen`.
--
--   **Imports.** It imports the bundles `GRHReadableT013`, `GRHReadableT014`, `GRHReadableT015`, `GRHReadableT016` and `GRHReadableT017` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT034`, `GRHReadableT035`, `GRHReadableT036`, `GRHReadableT037`, `GRHReadableT038`, `GRHReadableT040`, `GRHReadableT042` and `GRHReadableT043`; the statements `GRHReadable.New.IsLabel.isIrreducibleChar_labelChar`, `GRHReadable.New.exists_rankInner_labelChar_eq_finMean`, `GRHReadable.New.greenTau_eq`, `GRHReadable.New.labelChar_degree_bounds`, `GRHReadable.New.rankInner_greenCuspidal_mulMoebius`, `GRHReadable.New.rankInner_labelChar`, `GRHReadable.New.rankInner_labelChar_mul_constOne`, `GRHReadable.New.rankPart_labelChar` and `GRHReadable.New.skew_greenTau_labelChar_eq_zero`; the proofs of `GRHReadable.New.IsLabel.map` and `GRHReadable.New.rankInner_greenCuspidal_mulMoebius`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_fd.hex_3b.Def_GRHReadableT013
import Definitions.hex_2b.hex_b9.Def_GRHReadableT014
import Definitions.hex_31.hex_93.Def_GRHReadableT015
import Definitions.hex_60.hex_ea.Def_GRHReadableT016
import Definitions.hex_8f.hex_d6.Def_GRHReadableT017

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.Defs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.fact_embFin_injective _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adelic unitary groups over a CM field: levels, hermitian spaces, lattices and mass

This file defines unitary groups over the adeles of a CM field `E`, with signs `s` at the infinite
places. `New.Gf` is the finite adelic unitary group of the identity form, `New.stdLevel` is its
integral subgroup K_0, and `New.G` is the product G_∞ × G_f. A level is an open subgroup of K_0.
Given a CM type of `E` (`CMType E`, which fixes a complex embedding at each infinite place), a
hermitian space with a point is a form J over E together with an adelic matrix x such that xᴴJx is
diag(s) at the infinite places and 1 at the finite ones; it yields a rational subgroup and a
lattice. The mass is defined for the standard space, where J = 1 and x = 1.

Notions from earlier files:
* `𝔸 E`, `𝔸f E`: the adeles of `E` and its finite adeles; `Ô E`: the integral finite adeles;
  `toAdele : E →+* 𝔸 E` is the embedding of E in its adeles.
* `LocField w`, `LocInt w`: the completion E_w at a finite place w and its ring of integers;
  `evalAt w` takes a finite adele to its component at w.
* `U J`: the group of invertible matrices g with gᴴJg = J.
* `intGL n O`: the matrices in GL_n(R) that, with their inverses, have entries in the subring O;
  `congruenceGL M e`: those of them whose rows e(i) are congruent to rows of 1 modulo M.
* `star w`: the complex conjugate of a finite place w; w is split (`IsSplit`) if `star w ≠ w`.
  `star` on finite adeles is complex conjugation, and `conjLoc h : E_u →+* E_w` is the map it
  induces when `star u = w`.

## Main definitions and results

* `New.Gf`: the finite adelic unitary group G_f.
* `New.G`: the adelic unitary group G = G_∞ × G_f.
* `New.mass`: the mass of the genus of O_E^l.

## Relation to the literature

Known; see `Lib.Adelic.Unitary.WeakApproximation` and `Lib.Adelic.Witt.IwasawaDecomposition` for
sources.
-/

noncomputable section

section SpaceDefs

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.WithZero _root_.Filter _root_.Valued

namespace New

/-! ### The local and adelic groups -/

section Levels

section

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {s : n → ℤˣ} (g : G E s) {K : Subgroup (Gf E n)}

instance instIsLevelStdLevel : IsLevel (stdLevel E n) := ⟨le_rfl, isOpen_stdLevel⟩

/-! ### The adelic group as a group of adelic matrices; compactness and Haar measure -/

end

attribute [local simp] G.adeleMatrix

/-! ### Hermitian spaces with a point -/

end Levels

end New

end SpaceDefs

/-! ## An element z of a CM field with z − star z invertible -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.StrongApproximation
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.IsDualFamily end GRHReadable.New.IsDualFamily
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Standard character, self-duality, strong approximation and one-sided Poisson summation

Let `E` be a totally complex field with adele ring `New.𝔸 E`, and let `New.toAdele` be the diagonal
embedding of `E`. `New.stdAddChar` is the standard additive character, and its finite part `New.ψf`
is trivial on the integral adeles `New.Ô`. The file shows that, over a CM field, rational points of
unitary groups are discrete in the adelic group. It treats the conductor and nondegeneracy of the
character, proves that `E` is its own annihilator (also for matrices), and proves strong
approximation for adeles and adelic matrices. It ends with a one-sided Poisson summation inequality
and the compact open group given by the inverse different among self-adjoint finite adeles.

## Main definitions and results

* `New.Space.discreteTopology_Gamma`: `New.Space.Γ` is discrete, because the rational matrices
  `New.ratMatrices` are discrete among the adelic ones. So the image under `New.Space.ratEmbed` of
  any subgroup is discrete.
* `New.stdAddChar_toAdele`, `New.mem_ratAdeles_of_stdAddChar_eq_one`: for `E` totally complex,
  `New.stdAddChar` is trivial on `E`. An adele that pairs trivially with all of `E` lies in `E`. So
  `E` is its own annihilator.
* `New.isDualFamily_ratAdeles`: the characters `x ↦ stdAddChar E (toAdele a * x)`, `a : E`, form a
  dual family for the adeles modulo `E`.
* `New.isDualFamily_ratMatrices`: the same for matrices, with the trace pairing.
* `New.strong_approximation`: strong approximation; `E` plus the adeles supported on a nonempty set
  `S` of finite places is dense in the adeles.
* `New.Exchange.denseRange_rat_matrix_add`: strong approximation for matrices.

Notions from other files:
* `New.𝔸f E`, `New.Ô E`: the finite adeles of `E` and the subring of integral finite adeles.
* `New.PlaceEmbedding.Φ`: a chosen complex embedding `Φ w` of `E` for each infinite place `w`; the
  adele ring `New.𝔸 E` is the product of one copy of `ℂ` for each `w` with `New.𝔸f E`.
* `New.ratAdeles`, `New.ratMatrices`: the images of `E` and of the matrices over `E` under
  `New.toAdele`, as additive subgroups.
* `New.IsDualFamily B₀ χ`: `i ↦ χ i` is an injective homomorphism to the continuous unitary
  characters trivial on `B₀`, and the common kernel of the `χ i` lies in `B₀`.

## Relation to the literature

Known result: Self-duality of a number field in its adeles, strong approximation and a Poisson
inequality. For totally complex fields only, the field is shown to be its own annihilator and the
pairing is shown to be non-degenerate. Strong approximation omits a nonempty set of finite places
and is deduced from duality. Poisson summation is proved only as an inequality, for nonnegative
integrable functions that are lower semicontinuous at the rational points of the sum. Source: J.
Tate, Fourier analysis in number fields and Hecke's zeta-functions, thesis 1950, in Cassels-Fröhlich
ch. XV, Theorem 4.1.4; for strong approximation, Cassels, ch. II §15.

See also `Lib.Adelic.Unitary.WeakApproximation`.
-/

/-!
## Rational points of a space embed injectively and discretely

For a hermitian space `V = (J, x)` (`New.Space`: a matrix `J` over the CM field `E` and an adelic
change of basis `x` that brings it to the standard form), `New.Space.ratEmbed` sends a rational
point `γ` of the unitary group of `J` to `x⁻¹ γ x` in the adelic group `New.G` (its underlying
adelic matrix is `adeleMatrix`), and `New.Space.embFin` is its finite part.
-/

/-!
## The standard adelic additive character: conductor, nondegeneracy, E self-dual

The finite part `New.ψf` sends `a` in `E` to exp(2πi Tr a).

* `New.forall_ψf_mul_eq_one_iff`: the annihilator of `New.Ô` is given by the inverse different.
-/

/-! ## A totally complex field is its own annihilator in its adeles, also for matrices -/

/-!
## Strong approximation for adeles and density of E at infinity

* `New.Exchange.idemAdele`: the idempotent adele that is `1` at the finite places in `S` and `0`
  elsewhere.
-/

namespace New

open _root_.GRHReadable.Set _root_.Set _root_.QuotientAddGroup _root_.Rat _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.IsDualFamily

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] [PlaceEmbedding E]

/-- If `S` is a nonempty set of finite places and the character `y ↦ ψ (r y)`, with `r : E` and `ψ`
the standard character, is trivial on all adeles `idemAdele S * u` supported on `S`, then
`r = 0`. -/
lemma eq_zero_of_forall_stdAddChar_mul_idemAdele {S : Set (FinPlace E)} (hS : S.Nonempty) {r : E}
    (hr : ∀ u : 𝔸 E, stdAddChar E (toAdele r * (Exchange.idemAdele S * u)) = 1) : r = 0 := by
  have h_zero : (toAdele r * Exchange.idemAdele S : 𝔸 E) = 0 :=
    eq_zero_of_forall_stdAddChar_eq_one fun u ↦ by rw [mul_comm u, mul_assoc, hr u]
  -- look at the component at a place `w ∈ S`, where the idempotent is `1`
  obtain ⟨w, hw⟩ := hS
  simpa [hw] using congrArg (fun y : 𝔸 E ↦ Valued.v (y.2 w)) h_zero

end New

/-! ## Strong approximation for adelic matrices -/

/-!
## One-sided Poisson summation on the adeles

The main result is `New.IsDualFamily.sum_le_of_fourier`: a finite sum of a non-negative integrable
function over rational points is at most any bound for the finite sums of the absolute values of its
Fourier transform over `E`. Only lower semicontinuity at these points is needed. The proof smooths
the function by a bump on the compact quotient of the adeles by `E` (`New.ratAdeles`) and applies
Fourier inversion there, with the standard character `New.stdAddChar`.
-/

/-!
## The inverse different in self-adjoint adeles is compact and open

`New.selfAdjointCodifferent E M` is the group of self-adjoint finite adeles `z` (those with
`z̄ = z`) for which `M z` lies in the inverse different. For `M = 1` it normalises the Haar measure
on the self-adjoint finite adeles.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.ValuationSubrings
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instInfiniteFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Valuation subrings over primes, primes from p-adic embeddings, and the efg formula

Places of an extension `Ω` of a number field `K` are treated as valuation subrings of `Ω` lying over
primes of `𝓞 K`. An embedding `σ` of a number field `E` into an ultrametric normed field over `ℚ_p`
induces a prime of `E` above `p` and extends to the finite adeles of `E`. The formula
`g * (e * f) = [L : K]` is restated in terms of finite places.

## Main definitions and results

* `New.IsPlaceOver.isEquiv`, `New.IsPlaceOver.unique`: `A` induces the `v`-adic valuation up to
  equivalence, and determines `v`.
* `New.FinPlace.isPlaceOver_placeOver`, `New.exists_isPlaceOver_of_val_ne_one`: every `v` has a
  valuation subring of `New.Ω` over it; for `Ω/K` algebraic, every `A` whose valuation is not `1` at
  some nonzero element lies over some `v`.
* `New.finite_ramified`: almost all inertia groups lie in a given open subgroup of `Γ`.
* `New.IsPlaceOver.exists_smul`: the Galois group `Γ` is transitive on the `A` over `v`.
* `New.placeOfEmb`: the prime induced by `σ`; it consists of the integers with `‖σ x‖ < 1`
  (`New.mem_placeOfEmb`) and contains `p` (`New.natCast_mem_placeOfEmb`).
* `New.exists_placeOfEmb_extension`, `New.placeOfEmbExtension`: `σ` extends continuously to the
  completion of `E` at that prime.
* `New.adeleExtension`: the resulting ring homomorphism on finite adeles; it is continuous, extends
  `σ` and sends integral adeles to elements of norm at most one (`New.norm_adeleExtension_le_one`).

Notions from other files:
* `New.FinPlace K`: a nonzero prime of `𝓞 K`; `v.q` is its absolute norm; a `New.ClosurePlace` is a
  valuation subring of `New.Ω`, the algebraic closure of `ℚ`.
* `A x`, for a valuation subring `A` of `Ω`: the value `A.valuation x`; for `x : K`,
  `valuationVia K A x` is `A.valuation (algebraMap K Ω x)`.
* `New.IsProGalois Γ K Ω`: `Γ` is a profinite Galois group of `Ω / K` with open stabilisers.
* `New.inertiaGroup Γ A`: the `σ` in `Γ` that stabilise `A` and act trivially modulo its maximal
  ideal.
* `New.PadicField`: a normed field that is a normed algebra over `ℚ_p`, not necessarily complete.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

noncomputable section

/-!
## Places of extensions of number fields as valuation subrings over primes

Places of an extension `Ω` of a number field `K` are handled as valuation subrings `A` of `Ω`.
`New.IsPlaceOver A v` says that an integer of `K` is in the maximal ideal of `A` exactly when it
lies in the prime `v`. The tool is the centre `New.Cohomology.centrePrime K A`, a prime ideal of
`𝓞 K`.
-/

section Places

open _root_.GRHReadable.New _root_.NumberField _root_.IsDedekindDomain.HeightOneSpectrum _root_.Pointwise _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.New.Cohomology _root_.WithZero _root_.Valuation _root_.GRHReadable.Nat _root_.Nat _root_.IsScalarTower _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.IsLocalRing _root_.Algebra _root_.Ideal.Algebra _root_.IsScalarTower.Algebra _root_.IsGaloisGroup
variable {K Ω Γ : Type*} [Field K] [Field Ω] [Algebra K Ω] [Group Γ] [MulSemiringAction Γ Ω]
  {A A' : ValuationSubring Ω} {w : Valuation K ℤᵐ⁰}

 namespace New

variable {v v' : FinPlace K} (h : IsPlaceOver A v)
  {L : Type*} [Field L] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]

namespace IsPlaceOver

/-! ### Properties of a valuation subring over a prime -/

lemma valuation_q_lt_one [NumberField K] (h : IsPlaceOver A v) : A v.q < 1 :=
  h.valuation_natCast_lt_one_iff.mpr (absNorm_mem _)

end IsPlaceOver

/-! ### The action of the Galois group on places -/

end New

end Places

/-!
## The prime induced by a p-adic embedding and its extension to finite adeles

Conventions: `New.FinPlace E` is the type of nonzero primes of `𝓞 E`, `New.LocField w` the
completion at `w` with valuation `v`, and `New.Ô E` the ring of integral finite adeles. The field
`F` is a normed field over `ℚ_p` (`New.PadicField F p`) whose norm is ultrametric.
-/

section PadicEmbedding

open _root_.NumberField _root_.Valued _root_.NormedField _root_.Valuation _root_.ComplexConjugate _root_.IntermediateField _root_.Module _root_.IsDenseInducing _root_.NNReal

namespace New

/-! ### The prime induced by an embedding -/

/-! ### Extension to the completion and to finite adeles -/

/-! ### Compatibility with complex conjugation -/

end New

end PadicEmbedding

/-!
## The formula efg = n for Galois extensions of number fields

`New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg` restates Mathlib's formula
`g * (e * f) = [L : K]` for a finite place `w` of a Galois extension `L / K` of number fields,
counting places (`New.FinPlace`) over `w.below K` instead of prime ideals.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.KummerCyclicClasses
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cup products, Hilbert 90, Kummer cocycles and cyclic symbols in Galois cohomology

This file studies the Galois cohomology of `Ωˣ` for a group Γ acting on a field Ω. The group `Ωˣ` is
written additively (`New.DiscreteUnits`, with action `New.unitsRep`). In the last two sections Γ is
the profinite Galois group of Ω/K (`New.IsProGalois`). Take a continuous character χ : Γ → ℚ/ℤ with
kernel U and a Γ-invariant w in `Ωˣ`. The symbol (χ, w) = `New.cyclicClass ρ χ w` is the class in H²
of (g, h) ↦ carry(χ(g), χ(h))·w. The file first treats cup products of 1-cocycles, annihilators of
pairings, and a descent lemma for semilinear actions. Finally it shows that the classes vanishing on
U are the symbols (χ, w), and that (χ, w) = 0 exactly when w is a norm from U, that is, a field norm
from the field cut out by χ.

## Main definitions and results

* `New.cupProduct`, `New.cupProduct_flip`: the cup product of 1-cocycles, with values in `H²`, and
  its anticommutativity; `New.DiscreteModule.evalCup` is the case of the evaluation pairing.
* `New.Period.mem_span_fixed`: for a semilinear action, a vector fixed by a subgroup U of finite
  index is a linear combination of invariant vectors, provided every element outside U moves some
  U-fixed scalar. The invariant vectors are traces over the finitely many cosets, and Dedekind's
  independence of characters shows that their span contains the vector.
* `New.hilbert90_unitsRep`: Hilbert 90, every continuous 1-cocycle with values in `Ωˣ` is a
  coboundary.
* `New.exists_kummer_cocycle`: if `Γ` fixes the `n`-th roots of unity (`ζ ^ k` is
  `New.rootPowHom Ω n k` for a chosen primitive `n`-th root of unity `ζ`), an invariant `x = a ^ n`
  gives a homomorphism `f : Γ → ℤ/n` with `g a / a = ζ ^ f g`.
* `New.mk_eq_neg_cyclicClass_ofZModCocycle`: the cup product of `g ↦ g a / a` with `ξ : Γ → ℤ/n` is
  minus the cyclic class of `ξ / n` and `a ^ n`.
* `New.QZChar.cyclicClass_spec`: the classes in `H²(Γ, Ωˣ)` that die on `U` are the symbols `(χ, w)`
  of `New.cyclicClass` with `w` in `Kˣ` (embedded in `Ωˣ` by `New.DiscreteUnits.ofBase`), and
  `(χ, w) = 0` exactly when `w` is a norm from `U`. The two hard directions are
  `New.QZChar.exists_eq_cyclicClass_of_resH2_eq_zero` and
  `New.QZChar.exists_corestrictH0_eq_of_cyclicClass_eq_zero`.

Notions from other files:
* `New.DiscreteModule R Γ`: an `R`-module `V` with the discrete topology and a continuous `R`-linear
  action `ρ` of Γ; `New.Z1 ρ` and `New.Z2 ρ` are its continuous 1- and 2-cocycles.
* `New.unitsRep`: the ℤ-linear representation of Γ on Ω^× (written additively) coming from the
  action of Γ on the field Ω by ring automorphisms.
* `New.DiscreteModule.H2`: The continuous cohomology H²(Γ,A) of a discrete Γ-module A: 2-cocycles
  modulo the functions (g,h) ↦ g c(h) − c(gh) + c(g) with c continuous.
* `New.QZ` is ℚ/ℤ. `New.QZ.carry`: for a, b in ℚ/ℤ, the integer part (0 or 1) of the sum of their
  representatives in [0,1); `New.cyclicClass ρ χ w` is the class of the cocycle (g,h) ↦ carry(χ(g),
  χ(h))·w.
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.

## Relation to the literature

Known result: the parts of Galois cohomology in degrees ≤ 2 listed above, namely cup products,
Hilbert 90, Kummer cocycles and the symbols of cyclic extensions. Only explicit continuous cocycles
are used. Shapiro's lemma and corestriction (summation of functions on a coset space) come from
`Lib.ClassField.GaloisCohomology.ShapiroCorestriction`. Source: J.-P. Serre, Galois Cohomology
(1997); Neukirch–Schmidt–Wingberg, Cohomology of Number Fields (2nd ed. 2008), Ch. I, VI;
Atiyah–Wall in Cassels–Fröhlich (1967), IV §8.
-/

noncomputable section

/-!
## Elementary lemmas on the multiplicative group written additively

`New.DiscreteUnits Ω` is the group `Ωˣ` written additively, and `(x.toMul : Ω)` is the field element
underlying `x`.
-/

/-!
## Cup products, Hom modules and orders of annihilators

Orders are `Nat.card`, which is `0` for infinite groups.

* `New.DiscreteModule.cartierDual`: additive maps `M → Ωˣ` for finite `M`, with
  `g • f = g ∘ f ∘ g⁻¹`.
-/

/-! ## Galois descent from a subgroup of finite index -/

/-!
## Hilbert 90, Kummer cocycles and their cup products

`Ωˣ` is written additively (`New.DiscreteUnits`), so `n • a` is `a ^ n` and `g a - a` is `g a / a`;
`New.unitsModule Γ` is `Ωˣ` as a discrete `Γ`-module, with the action `New.unitsRep`. `New.Z1` of a
trivial module consists of the continuous homomorphisms.
-/

namespace New

open _root_.DFunLike _root_.GRHReadable.Set _root_.Set _root_.Submodule _root_.DistribSMul _root_.Function _root_.GRHReadable.New.QZ _root_.GRHReadable.New.DiscreteUnits _root_.GRHReadable.New.QZChar _root_.IntermediateField _root_.GRHReadable.New.Period _root_.GRHReadable.New.DiscreteModule _root_.NeZero

variable {Γ K Ω : Type _} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  (f : Z1 (unitsRep (Γ := Γ) (Ω := Ω)))

/-- The cup product of a Kummer cocycle with a character mod `n`. Let `w` in `Ωˣ` be `Γ`-invariant
with `a ^ n = w`, and let `ξ : Γ → ℤ/n` be a continuous homomorphism. If the 2-cocycle `z` is
`(g, h) ↦ (g a / a) ^ ξ(h)`, then its class is minus the symbol `(ξ / n, w)`. Here
`New.QZChar.ofZModCocycle n ξ` is the character `ξ / n : Γ → ℚ/ℤ`, and `New.cyclicClass ρ χ w` is
the class of `(g, h) ↦ carry(χ(g), χ(h)) • w`. -/
lemma mk_eq_neg_cyclicClass_ofZModCocycle {n : ℕ} [NeZero n]
    {w : ↥(unitsRep (Γ := Γ) (Ω := Ω)).invariants} {a : DiscreteUnits Ω} (ha : n • a = ↑w)
    (ξ : ↥(Z1 (Representation.trivial ℤ Γ (ZMod n)))) (z : Z2 (unitsRep (Γ := Γ) (Ω := Ω)))
    (hz : ∀ g h : Γ, z.val (g, h) = (ξ.val h).val • (unitsRep g a - a)) :
    ⟦z⟧ = -cyclicClass (unitsRep (Γ := Γ) (Ω := Ω)) (ofZModCocycle n ξ) w := by
  -- `z` plus the cocycle `(g, h) ↦ carry (ξ g / n) (ξ h / n) • w` of the cyclic class is the
  -- coboundary of `g ↦ (ξ g).val • a`.
  obtain ⟨hξ_cont, hξ_cocycle⟩ := ξ.property
  refine (Submodule.Quotient.eq _).mpr
    ⟨(fun k : ZMod n ↦ k.val • a) ∘ ξ.val, continuous_bot.comp hξ_cont, fun g h ↦ ?_⟩
  -- `n` times the carry of `x / n` and `y / n` is the carry in the addition of residues mod `n`.
  have carry_eq (x y : ZMod n) :
      (ofZMod n x).carry (ofZMod n y) * n = x.val + y.val - (x + y).val := by
    qify [← map_add]
    grind [ofZMod_apply, fracRep_mk, NeZero.natCast_ne, Int.fract_div_natCast_eq_div_natCast_mod,
      Nat.mod_eq_of_lt]
  -- Write `w = n • a` and `ξ (g * h) = ξ g + ξ h`, then compare the coefficients of `g a` and `a`.
  suffices h_coeff : (ξ.val h).val • (unitsRep g a - a) +
      (ofZMod n (ξ.val g)).carry (ofZMod n (ξ.val h)) • n • a =
    (ξ.val h).val • unitsRep g a - (ξ.val g + ξ.val h).val • a + (ξ.val g).val • a by
    simpa [hz, ofZModCocycle, hξ_cocycle, ← ha] using h_coeff
  linear_combination (norm := module) carry_eq (ξ.val g) (ξ.val h) • a

include K

/-- Kummer cocycle. Let `Ω` be algebraically closed of characteristic 0, and let `Γ`, the Galois
group of `Ω / K`, fix the `n`-th roots of unity (`h_cyc`: the cyclotomic character mod `n` is
trivial). For `x` in `Ωˣ` fixed by `Γ` there are an `n`-th root `a` of `x` and a continuous
homomorphism `f : Γ → ℤ/n` such that `g b / b = ζ ^ f(g)` for every `n`-th root `b` of `x`. Here
`ζ ^ k` is `New.rootPowHom Ω n k`, for a chosen primitive `n`-th root of unity `ζ`. -/
lemma exists_kummer_cocycle [IsAlgClosed Ω] [CharZero Ω] {n : ℕ} [NeZero n]
    (h_cyc : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) (x : (unitsModule Γ).H0) :
    ∃ᵉ (a : (unitsModule Γ).V) (f : ↥(Z1 (Representation.trivial ℤ Γ (ZMod n)))),
      n • a = x.val ∧
      ∀ b : (unitsModule Γ).V, n • b = x.val → ∀ g : Γ,
        (rootPowHom Ω n).val (f.val g) = unitsRep g b - b := by
  let μ : ZMod n →+ DiscreteUnits Ω := (rootPowHom Ω n).val
  obtain ⟨hμ_inj, hμ_range⟩ : Injective μ ∧ ∀ y : DiscreteUnits Ω, y ∈ μ.range ↔ n • y = 0 :=
    (rootPowHom Ω n).property
  obtain ⟨a, ha⟩ : ∃ a : DiscreteUnits Ω, n • a = x.val := exists_nsmul x.val (NeZero.ne n)
  -- `Γ` fixes the `n`-th roots of unity.
  have h_fix (g : Γ) (y : DiscreteUnits Ω) (hy : n • y = 0) : unitsRep g y = y :=
    cyclotomicCharMod_eq_one_iff.mp (h_cyc g) y hy
  -- The coboundary `c g = g a - a` is a continuous cocycle killed by `n`, as `x` is invariant.
  set c : Z1 (unitsModule Γ).ρ := coboundary (unitsModule Γ) a
  obtain ⟨hc_cont, hc_cocycle⟩ : Continuous c.val ∧
      ∀ g h : Γ, c.val (g * h) = c.val g + unitsRep g (c.val h) := c.property
  have hc (g : Γ) : c.val g = unitsRep g a - a := rfl
  have hc_torsion (g : Γ) : n • c.val g = 0 := by
    rw [hc, smul_sub, ← map_nsmul, ha, x.property g, sub_self]
  -- So it has a logarithm along `μ`, and the logarithm is a homomorphism, since `Γ` fixes the
  -- root of unity `c h`.
  have h_log (g : Γ) : μ (invFun μ (c.val g)) = c.val g :=
    invFun_eq ((hμ_range _).mpr (hc_torsion g))
  have h_log_mul (g h : Γ) :
      invFun μ (c.val (g * h)) = invFun μ (c.val g) + invFun μ (c.val h) :=
    hμ_inj (by rw [map_add, h_log, h_log, h_log, hc_cocycle, h_fix g _ (hc_torsion h)])
  refine ⟨a, ⟨invFun μ ∘ c.val, continuous_bot.comp hc_cont, fun g h ↦ ?_⟩, ha, fun b hb g ↦ ?_⟩
  · -- The cocycle condition for the trivial action on `ℤ/n` says that `f` is a homomorphism.
    simpa only [comp_apply, Representation.trivial_apply] using h_log_mul g h
  · -- Another root `b` differs from `a` by a root of unity, so it has the same coboundary.
    have h_diff : unitsRep g (a - b) = a - b := h_fix g _ (by simp [smul_sub, ha, hb])
    have h_cob_eq : unitsRep g a - a = unitsRep g b - b := by
      rwa [map_sub, sub_eq_sub_iff_sub_eq_sub] at h_diff
    calc (rootPowHom Ω n).val ((invFun μ ∘ c.val) g) = c.val g := h_log g
      _ = unitsRep g a - a := hc g
      _ = unitsRep g b - b := h_cob_eq

end New

/-!
## Symbols of cyclic extensions and norms

Let `χ : Γ → ℚ/ℤ` be a continuous character with kernel `U`. The proofs use Hilbert's Theorem 90
(`New.hilbert90_unitsRep`) for `U` and Shapiro's lemma.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.PeriodRings.CrystallineRings
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isLocalGalois_padic _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Adic end GRHReadable.New.Adic
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The period rings A, B⁺, B and B_dR⁺: θ, Frobenius, domains and contraction

`New.Period.Ainf` is `A_inf`, for the prime `p` supplied by the class `ThePrime p`. In it, `ξ`
(`New.Period.xi`) generates the kernel of Fontaine's `θ`, `μ = [ε] - 1 = ξ τ` with
`τ = [ε^(1/p)] - 1`, where `ε ∈ O^♭` is a compatible system `(1, ζ_p, ζ_{p²}, …)` of `p`-power roots
of unity and `[·]` is the Teichmüller lift, and `φ` is the Frobenius. The map `θ` is defined on `A`,
`B⁺` and `B_dR⁺` (`New.Period.thetaBdR`). The file studies `A` modulo `p` and its divisibility by
powers of `p`. It shows that `θ` has kernel `ξ B⁺` on `B⁺` and that `B_dR⁺` is a discrete valuation
ring. It deduces that `A`, `B⁺` and `B` are domains.

## Main definitions and results

* `New.Period.Amax`: `A`, the `p`-adic completion of `A_inf[X] / (p X - ξ)`, with the existence half
  of its universal property, `New.Period.Amax.exists_lift`.
* `New.Period.BPlus`: `B⁺ = A[1/p]`; `New.Period.Bmax`: `B = B⁺[1/μ]`; `New.Period.BdRPlus`: the
  `ξ`-adic completion `B_dR⁺` of `B⁺`.
* `New.Period.actBmax`: the monoid `New.Period.FrobGal = ℕ × G_p`, with `G_p` the absolute Galois
  group of `ℚ_p`, in which `(n, g)` stands for `φ^n g`, acts on `A`, `B⁺` and `B`. On `B` this needs
  `New.Period.isUnit_smul_of_dvd_mu`, which rests on `New.Period.associated_p_frobEnd_xi`: `φ ξ` is
  `p` times a unit.
* `New.Period.thetaBPlus`: `θ` extends to `A`, with `X ↦ 0`, and to a map from `B⁺` onto `ℂ_[p]`
  (`New.Period.thetaBPlus_surjective`).
* `New.Period.BdRPlus.prime_xi`: `ξ` is prime in `B_dR⁺`, so `B_dR⁺` is a discrete valuation ring
  with uniformiser `ξ`.
* `New.Period.exists_Ainf_eq_of_contraction`: let `V ⊆ B⁺` (`New.Period.BPlus`) lie in the image
  `New.Period.amaxImage` of the period ring `A`, and let every `v ∈ V` satisfy `ξ ^ n v = u φ(w)`
  for some `w ∈ V`, with `u ∈ A_inf` fixed and `φ` the Frobenius. Then `p ^ (n + 1) V` lies in the
  image of `A_inf`: each application of `φ` improves an approximation by `A_inf` by one power of
  `p`.

Notions from other files:
* `New.Period.Ainf`: the ring `A_inf` of `p`-typical Witt vectors over the tilt `O^♭` of the ring of
  integers of `ℂ_p`.
* `New.Period.xi`: the element `ξ = ∑_{i < p} [ε^{1/p}]^i` of `A_inf`, so that `ξ τ = μ`.
* `New.Period.theta`: Fontaine's ring homomorphism `θ` from `A_inf` onto the ring `New.OC p` of
  integers of `ℂ_p`, sending the Teichmüller lift `[x]` to `x^♯`.

## Relation to the literature

Known; see `Lib.PadicHodge.PeriodRings.DeRhamPeriods` for sources.
-/

noncomputable section

section PeriodRings

namespace New.Period

open _root_.GRHReadable.Ideal _root_.Ideal _root_.Polynomial _root_.AdjoinRoot _root_.nonZeroDivisors _root_.GRHReadable.New.Adic _root_.Localization _root_.IsScalarTower _root_.algebraMap

variable {p : ℕ} [ThePrime p] (m : FrobGal) (a : Ainf)
  {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-! ### The rings -/

/-! ### The ring `B_dR⁺` -/

open _root_.GRHReadable.New.Period.Amax _root_.IsLocalization _root_.Localization.Away _root_.IsLocalization.Away _root_.Function _root_.MulSemiringAction

/-! ### The action of Frobenius and of the Galois group -/

/-- If `a ∈ A_inf` divides `μ`, then for every `m = (n, g)` in `FrobGal = ℕ × G_p` the image of
`m • a = φ^n (g a)` in B = B^+[1/μ] is a unit. -/
lemma isUnit_smul_of_dvd_mu {a : Ainf} (ha : a ∣ mu) : IsUnit (↑(m • a) : Bmax) := by
  -- With `m = (n, g)`: `φ^n (g a)` divides `μ` in `BPlus`, and `μ` is inverted in `Bmax`.
  obtain ⟨n, g⟩ := m
  have h_dvd (k : ℕ) : algebraMap _ BPlus (frobEnd^[k] (g • a)) ∣ algebraMap _ _ mu := by
    induction k with
    | zero =>
      -- `g a` divides `g μ = φ (g τ)`, and `g τ` is `τ` up to a unit, with `φ τ = μ`
      have h_smul : g • a ∣ g • mu := map_dvd (MulSemiringAction.toRingHom _ _ g) ha
      have h_mu : g • mu ∣ mu := by grw [← frobEnd_tau, smul_frobEnd, associated_smul_tau.dvd]
      exact map_dvd _ (h_smul.trans h_mu)
    | succ k ih =>
      -- apply `φ`: `φ μ = φ ξ * φ τ = φ ξ * μ`, and `φ ξ` divides `p` in `Amax`, so it is a unit of
      -- `BPlus = Amax[1/p]`
      have h_unit : IsUnit (algebraMap _ BPlus (algebraMap _ Amax (frobEnd xi))) :=
        isUnit_of_dvd _ associated_p_frobEnd_xi.symm.dvd
      rw [← h_unit.dvd_mul_left, iterate_succ_apply']
      show algebraMap Ainf BPlus (frobEnd (frobEnd^[k] (g • a))) ∣
        algebraMap Amax BPlus (algebraMap Ainf Amax (frobEnd xi)) * algebraMap Ainf BPlus mu
      simpa [← xi_mul_tau, Algebra.cast, ← IsScalarTower.algebraMap_apply, -isUnit_map_iff] using
        map_dvd frobEnd ih
  -- `(n, g) • a = φ^n (g a)`, and the coercion to `Bmax` goes through `BPlus`
  have h_unit_B :
      IsUnit (algebraMap BPlus Bmax (algebraMap Ainf BPlus (frobEnd^[n.toAdd] (g • a)))) :=
    isUnit_of_dvd (S := Bmax) _ (h_dvd n.toAdd)
  simpa [← FrobGal.smul_def, Algebra.cast, ← IsScalarTower.algebraMap_apply, -isUnit_map_iff] using
    h_unit_B

open scoped _root_.Classical in
/-- Frobenius and `G_p` act on `B`. -/
instance actBmax : MulSemiringAction FrobGal Bmax :=
  locAction _ (mu : BPlus) (by simp [← algebraMap_apply, isUnit_smul_of_dvd_mu])

/-- If the action on B⁺ extends an action on a ring `R` below it, so does the action on B. -/
instance instSMulDistribClassFrobGalBmaxOfBPlus [SMul FrobGal R] [Algebra R BPlus] [SMulDistribClass FrobGal R BPlus] :
    SMulDistribClass FrobGal R Bmax :=
  smulDistribClass_of_tower (lift_eq _)

/-! ### The map `θ` -/

end New.Period

end PeriodRings

/-!
## Structure of A: reduction modulo p and divisibility by powers of p

* `New.Period.Amax.exists_reduction_mod_p`: modulo `p` the ring A is the polynomial ring over
  `A_inf / (p, ξ)`.
* `New.Period.Amax.mem_span_pow_of_p_pow_dvd`: divisibility by `p ^ m` in A, of an element of
  `A_inf`, means membership in `(p, ξ) ^ m`.
-/

/-!
## The kernel of θ on B⁺ and B_dR⁺; B_dR⁺ is a discrete valuation ring

* `New.Period.thetaBPlus_eq_zero_iff`, `New.Period.thetaBdR_eq_zero_iff`: on `B⁺` and on
  `B_dR⁺` the kernel of `θ` is generated by `ξ`.
* `New.Period.BdRPlus.isUnit_iff`: the units of `B_dR⁺` are the `x` with `θ x ≠ 0`.
* `New.Period.BdRPlus.prime_xi`: `ξ` is prime in `B_dR⁺`, which is a discrete valuation ring;
  `A`, `B⁺` and `B` are domains.
-/

section BdRPlus

namespace New.Period

open _root_.algebraMap _root_.GRHReadable.New.Adic _root_.GRHReadable.Ideal _root_.Ideal _root_.Polynomial _root_.IsLocalization.Away _root_.IsScalarTower _root_.Algebra _root_.Ideal.Algebra _root_.IsScalarTower.Algebra _root_.GRHReadable.New.Period.Amax _root_.Function _root_.GRHReadable.New.Period.BPlus

variable {p : ℕ} {R : Type*} [ThePrime p]
  {y : BPlus} [CommRing R] [Algebra R BPlus] {x : BdRPlus} {a : Ainf}

/-! ### The ring `B⁺` -/

/-! ### `A_inf ∩ y B⁺ = y A_inf`: reduction modulo `(y, p ^ n)` extends to `Amax` -/

/-! ### Approximation by `A_inf` and the kernel of `θ` on `B⁺` -/

open _root_.GRHReadable.New.Period.BdRPlus

/-! ### `B_dR⁺` is a discrete valuation ring; the period rings are domains -/

instance instIsDomainBmax : IsDomain Bmax := isDomain _ mu_ne_zero

/-- The natural map from `B⁺ = Amax[1/p]` to Colmez's period ring `B = B⁺[1/μ]` (`Bmax`) is
injective, since `B⁺` is a domain and `μ ≠ 0`. Here `Amax` is the p-adic completion of
`A_inf[X]/(pX − ξ)`, and `μ = [ε] − 1` (`mu`), where `[ε]` is a Teichmüller lift. -/
lemma injective_BPlus_Bmax : Injective ((↑) : BPlus → Bmax) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors mu_ne_zero)

end New.Period

end BdRPlus

/-! ## The contraction lemma -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.PeriodRings.DeRhamPeriods
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isLocalGalois_padic _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The cyclotomic action on μ, the period t, and the de Rham field B_dR

This file studies the Galois and Frobenius actions on Fontaine's period rings for `ℂ_[p]`. We write
A_inf = `New.Period.Ainf` (Witt vectors of `OFlat`, the tilt of the integers of `ℂ_[p]`),
ε = `New.Period.epsTilt` (a compatible system of `p`-power roots of unity in the tilt), μ = [ε] − 1,
ξ for the generator of the kernel of θ, φ for Frobenius (`New.Period.frobEnd`) and χ for the
cyclotomic character `New.cyclotomicGp`. Let B_dR⁺ = `New.Period.BdRPlus`, the ξ-adic completion of
B⁺ = `New.Period.BPlus`. The fraction field B_dR of B_dR⁺ contains B = B⁺[1/μ] and Q̄_p
equivariantly.

## Main definitions and results

* `New.Lift.mu_sq_dvd_smul_mu_sub`: in `New.Period.Ainf`, the Witt vectors of the tilt of the
  integers of `ℂ_[p]`, an element `g` of the Galois group `New.Gp p` sends `μ = [ε] - 1` to `χ(g) μ`
  modulo `μ ^ 2`. Here `ε` is `New.Period.epsTilt` and `χ` is the cyclotomic character. The
  divisibility `μ ^ 2 ∣ g μ - χ(g) μ` holds in `A_inf` itself; the proof checks it modulo every
  power of the ideal `(p, ξ)`, where `ξ` generates the kernel of Fontaine's map `θ`.
* `New.Period.exists_tPeriod`: some unit multiple `t` of `p μ` has `φ t = p t` and `g t = χ(g) t`.
* `New.Period.BdR`: the fraction field of B_dR⁺; G_p acts on it and B embeds in it equivariantly.
* An embedding of Q̄_p in B_dR⁺, got by lifting along θ since Q̄_p is formally étale over ℚ_p;
  `New.Period.thetaBdR_algebraMap_padicAlgCl` says it is a section of θ,
  `New.Period.BdR.smul_algebraMap_padicAlgCl` that it is G_p-equivariant.
* `New.Period.Bmax.fundamental_sequence_surjective`: (φ − 1, inclusion) maps B onto
  B × B_dR / B_dR⁺, the surjectivity in the fundamental exact sequence.

Notions from other files:
* `New.Period.Amax`: The ring A, the p-adic completion of A_inf[ξ/p]; B⁺ = A[1/p].
* `New.Period.mu`, `New.Period.tau`, `New.Period.xi`: The elements μ = [ε] − 1, τ = [ε^{1/p}] − 1
  and ξ = Σ_{0 ≤ i < p} [ε^{1/p}]^i of A_inf; ξτ = μ and φ(τ) = μ.

## Relation to the literature

Known result: Fontaine's period rings and the fundamental exact sequence. Here Colmez's B_max
replaces B_cris and the period t is built without logarithms. The part of Fontaine's regularity that
is used, namely that the invariants of the fraction field of B already lie in B, is proved in
`Lib.PadicHodge.Crystalline.Regularity` (`New.Period.fontaine_regularity`). Source: P. Colmez,
Théorie d'Iwasawa des représentations de de Rham d'un corps local, Ann. of Math. 148 (1998),
III.2-III.3; J.-M. Fontaine, Le corps des périodes p-adiques, Astérisque 223 (1994); X. Caruso, An
introduction to p-adic period rings (2019), §3.
-/

noncomputable section

/-! ## The action of G_p on μ modulo μ² -/

namespace New.Period

/-!
## The period t with φt = pt and gt = χ(g)t

The period is constructed without logarithms, in `New.Period.Amax`, the `p`-adic completion of
`A_inf[ξ / p]`.
-/

section PeriodT

open _root_.GRHReadable.New.Period.Amax _root_.Algebra _root_.algebraMap _root_.NeZero

variable {p : ℕ} [ThePrime p]

/-- For every `g` in the absolute Galois group G_p of Q_p, `g` acts on the chosen period
`tPeriodAmax` in `Amax` by multiplication by χ(`g`) ∈ ℤ_p, where χ = `cyclotomicGp` is the p-adic
cyclotomic character. -/
lemma smul_tPeriodAmax (g : Gp p) : g • tPeriodAmax = (cyclotomicGp g : ℤ_[p]) • tPeriodAmax := by
  obtain ⟨-, -, h_smul⟩ := (exists_tPeriod (p := p)).choose_spec
  exact h_smul g

lemma tPeriod_def : tPeriod = algebraMap Amax BdRPlus tPeriodAmax := rfl

end PeriodT

/-!
## The field B_dR, the embedding of Q̄_p, and the fundamental sequence

The de Rham period field and its relation to the crystalline ring. Notation:
B⁺ = `New.Period.BPlus`, B = B⁺[1/μ] = `New.Period.Bmax`, B_dR⁺ = `New.Period.BdRPlus` (the ξ-adic
completion of B⁺), with θ : B_dR⁺ → ℂ_p (`New.Period.thetaBdR`) and the Frobenius φ on B
(`New.Period.frobEnd`).
-/

section BdR

open _root_.GRHReadable.Ideal _root_.Ideal _root_.MulSemiringAction _root_.nonZeroDivisors _root_.AdicCompletion _root_.IsLocalization _root_.IsLocalization.Away _root_.GRHReadable.New.Period.BdRPlus _root_.GRHReadable.New.Period.Amax _root_.Algebra _root_.Ideal.Algebra _root_.Algebra.FormallySmooth _root_.IsScalarTower _root_.GRHReadable.New.Period.BPlus _root_.NeZero _root_.IsFractionRing _root_.Ideal.IsFractionRing _root_.algebraMap

variable {p : ℕ} [ThePrime p]
  {R : Type*} [CommRing R] [SMul (Gp p) R] [Algebra R BPlus] [SMulDistribClass (Gp p) R BPlus]
  {S : Type*} [CommRing S] [SMul R S]

/-! ### The Galois action on B_dR⁺ and the field B_dR -/

instance instCharZeroBdR : CharZero BdR := charZero_of_charZero ℚ_[p] _

instance instFaithfulSMulBmaxBdR : FaithfulSMul Bmax BdR :=
  .of_injective (ofId Bmax BdR)
    ((lift_injective_iff _).mpr (by simp [injective_BPlus_Bmax.eq_iff]))

attribute [local instance] FormallyEtale.of_isSeparable

/-- For every `g` in the absolute Galois group G_p of Q_p, `g` acts on `tPeriod` by multiplication
by χ(`g`) ∈ ℤ_p, where χ = `cyclotomicGp` is the p-adic cyclotomic character. Here `tPeriod` is the
image of `tPeriodAmax` in B_dR⁺, which plays the role of p times Fontaine's t. -/
lemma smul_tPeriod (g : Gp p) : g • tPeriod = (cyclotomicGp g : ℤ_[p]) • tPeriod := by
  simp [tPeriod_def, smul_tPeriodAmax, smul_def, ← IsScalarTower.algebraMap_apply]

/-! ### θ, the embedding of Q̄_p, and the fundamental sequence -/

instance instSMulDistribClassGpBmaxBdR : SMulDistribClass (Gp p) Bmax BdR := by
  -- two ring maps out of the localisation `Bmax` agree as soon as they agree on `BPlus`
  refine smulDistribClass_of_tower (B := Bmax) (congrFun ?_)
  apply IsLocalization.ext (.powers (mu : BPlus)) <;> simp [← IsScalarTower.algebraMap_apply]

end BdR

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.Basic
attribute [-instance] _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Crystalline and potentially crystalline representations and admissibility

This file concerns a representation `ρ` of a group `Γ` on an `R`-module `T`. The group `Γ` carries a
homomorphism `j` (the field `toGp` of `New.Period.OverGp`) with open image in the Galois group
`New.Gp p` of `ℚ_[p]`. Tensor products are over `ℤ_[p]` and the period ring is `New.Period.Bmax`;
the class `ThePrime p` makes `p` a prime (it supplies the `Fact p.Prime` needed by `OverGp`).

"Near `1`" means along the filter `New.Period.nearOne`, which takes the place of passing to a finite
extension. Let `B` be a `ℤ_[p]`-algebra with an action of `New.Gp p`. The diagonal action
`New.Period.tensorAction` of `g` on `B ⊗ T` is `j(g) ⊗ ρ(g)`. For a filter `F` on `Γ`,
`New.Period.fixedPeriods ρ B F` is the set of elements of `B ⊗ T` fixed by the diagonal action for
`F`-almost all `g`. `New.Period.IsAdmissible ρ F` says that for `B = Bmax` this set spans `B ⊗ T`
over `B`.

## Main definitions and results

* `New.Period.IsCrystalline`, `New.Period.IsPotentiallyCrystalline`: the vectors of `Bmax ⊗ T` fixed
  by `Γ`, or fixed near `1` (`New.Period.Dpcris`), span `Bmax ⊗ T`.
* `New.Period.crysCocycles`: the functions `Γ → T` that become coboundaries in `Bmax ⊗ T`.
* `New.Period.hodgeTateMaps`, `New.Period.HasJumps`: Hodge–Tate maps `T → ℂ_[p]` of weight `u` along
  `γ : R → ℂ_[p]`, and the multiset of weights counted with the dimensions of these spaces.
* `New.Period.IsWeilPair`, `New.Period.linearFrob`, `New.Period.IsKilledBy`: the action of `φ ^ m s`
  on `Dpcris`, extended linearly, and the polynomials over `R` that annihilate it.
* `New.Period.IsAdmissible.tate_twist`, `New.Period.isAdmissible_of_cyclotomicGp_zpow`: twists by
  powers of the cyclotomic character, through the unit of `New.Period.exists_tate_twist_unit`.
* `New.Period.equivFun_tensorAction`: in the coordinates given by a finite basis `e` of `T`, the
  diagonal action is `New.Period.coordAction`.

Notions from other files:
* `New.Period.Bmax`: the period ring B⁺[1/μ] (Colmez's B_max), used here in place of B_cris.
* `New.Period.FrobGal`: the monoid ℕ × `Gp p`; on the period rings with a Frobenius `φ`, the pair
  `(n, g)` acts as `φ ^ n ∘ g`.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity`, `Lib.PadicHodge.BlochKato` and
`Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Period

/-! ## Crystalline representations, Hodge–Tate weights and linear Frobenius -/

section Defs

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Module _root_.DistribSMul _root_.RingHomClass

attribute [instance] GroupOverGp.group GroupOverGp.overGp

export OverGp (toGp)

variable {p : ℕ} [ThePrime p]
  {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [𝒥 : OverGp Γ p]
  (ρ : Representation R Γ T) (B : Type*) [CommRing B] [Algebra ℤ_[p] B] (u : ℤ)

/-! ### Periods and crystalline cocycles -/

/-- For an element `m` of a monoid `M` acting on the `ℤ_p`-algebra `B` and an endomorphism `f` of
`T`, the `ℤ_p`-linear endomorphism `b ⊗ x ↦ (m • b) ⊗ f x` of `B ⊗ T`, the tensor product taken over
`ℤ_p`. -/
def tensorAction {M : Type*} [Monoid M] [MulSemiringAction M B] [SMulCommClass M ℤ_[p] B] (m : M)
    (f : End R T) : End ℤ_[p] (B ⊗[ℤ_[p]] T) :=
  map (toLinearMap ℤ_[p] B m) f

/-- For a `ℤ_p`-algebra `B` with an action of `Gp p` and a filter `F` on `Γ`, the set of elements of
`B ⊗ T` (over `ℤ_p`) fixed by `j(g) ⊗ ρ(g)` for `F`-almost all `g`, where `j` is `toGp`. -/
def fixedPeriods [MulSemiringAction (Gp p) B] [SMulCommClass (Gp p) ℤ_[p] B] (F : Filter Γ) :
    Set (B ⊗[ℤ_[p]] T) :=
  {x : B ⊗[ℤ_[p]] T | ∀ᶠ g : Γ in F, tensorAction B (toGp g) (ρ g) x = x}

/-- For a representation `ρ` of `Γ` on `T` and a filter `F` on `Γ`: the elements of `Bmax ⊗ T`
fixed by `j(g) ⊗ ρ(g)` for `F`-almost all `g` span `Bmax ⊗ T` over `Bmax`. -/
def IsAdmissible (F : Filter Γ) : Prop := Submodule.span Bmax (fixedPeriods ρ Bmax F) = ⊤

/-! ### Weil pairs and potentially crystalline representations -/

/-- `(s, m)` is a Weil pair: `s` in `Gp p` acts on the residue field of the valuation ring of Q̄_p
as `x ↦ x ^ (1 / p ^ m)`, that is, `s⁻¹` is a Frobenius element for `p ^ m`; `m = 0` means
inertia. -/
def IsWeilPair (s : Gp p) (m : ℕ) : Prop := IsFrob (intQpBar p) (p ^ m) s⁻¹

variable (Γ) in
/-- The filter 'near 1' on `Γ`: the pull-back along `j : Γ → Gp p` of the filter of
neighbourhoods of the identity. -/
def nearOne : Filter Γ := (nhds 1).comap 𝒥.toGp

/-- `Dpcris ρ`: the set of elements of `Bmax ⊗ T` fixed by `j(g) ⊗ ρ(g)` for all `g` with `j(g)` in
some neighbourhood of `1` in `Gp p`. -/
abbrev Dpcris : Set (Bmax ⊗[ℤ_[p]] T) := fixedPeriods ρ Bmax (nearOne Γ)

/-- `ρ` is potentially crystalline: the elements of `Bmax ⊗ T` fixed by `j(g) ⊗ ρ(g)` for all `g`
with `j(g)` near `1` span `Bmax ⊗ T` over `Bmax`. -/
abbrev IsPotentiallyCrystalline : Prop := IsAdmissible ρ (nearOne Γ)

end Defs

/-! ### Hodge–Tate jumps and the linear Frobenius -/

section Frobenius

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Module _root_.DistribSMul _root_.RingHomClass

variable {p : ℕ} [ThePrime p]
  {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [𝒥 : OverGp Γ p]
  (ρ : Representation R Γ T) (γ : R →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ)

/-- A chosen `Bmax`-linear endomorphism of `Bmax ⊗ T` that agrees on `Dpcris ρ` with the map
`φ ^ m s ⊗ ρ s`, where `φ` is Frobenius, if one exists (`linearFrob_eq_tensorAction_of_exists`);
otherwise the value is unspecified. If `ρ` is potentially crystalline, there is at most one such map
(`IsPotentiallyCrystalline.linearFrob_eq`), and there is one when `toGp s` and `m` form a Weil pair
(`linearFrob_apply`).

This operator plays the role of Fontaine's Weil–Deligne representation: it extends the action of a
Weil pair on `Dpcris ρ` linearly to `Bmax ⊗ T`. -/
def linearFrob (s : Γ) (m : ℕ) : End Bmax (Bmax ⊗[ℤ_[p]] T) :=
  Classical.epsilon fun β : End Bmax (Bmax ⊗[ℤ_[p]] T) ↦ ∀ d ∈ Dpcris ρ,
    β d = tensorAction Bmax (⟨.ofAdd m, toGp s⟩ : FrobGal) (ρ s) d

/-- If some `Bmax`-linear map agrees with `φ ^ m s ⊗ ρ s` on `Dpcris ρ`, then so does
`linearFrob ρ s m`. -/
lemma linearFrob_eq_tensorAction_of_exists (s : Γ) (m : ℕ)
    (h_exists : ∃ β : End Bmax (Bmax ⊗[ℤ_[p]] T), ∀ d ∈ Dpcris ρ,
      β d = tensorAction Bmax (⟨.ofAdd m, toGp s⟩ : FrobGal) (ρ s) d) :
    ∀ d ∈ Dpcris ρ, linearFrob ρ s m d = tensorAction Bmax (⟨.ofAdd m, toGp s⟩ : FrobGal) (ρ s) d :=
  Classical.epsilon_spec h_exists

variable (R T) in
/-- The ring homomorphism from `R` to the `Bmax`-linear endomorphisms of `Bmax ⊗ T` (tensor over
`ℤ_p`) sending `a` to `1 ⊗ (multiplication by a on T)`. -/
def coeffEnd : R →+* End Bmax (Bmax ⊗[ℤ_[p]] T) :=
  toRingHom ((End.baseChangeHom ℤ_[p] Bmax T).comp (Algebra.lsmul (A := R) ℤ_[p] ℤ_[p] T))

end Frobenius

/-!
## The filter near 1, fixed fields and embeddings of Q̄_p in ℂ_p

* `New.Period.flat_padicInt_of_algebra_padic`: a `ℚ_p`-algebra is flat over `ℤ_p`.
* `New.Period.nearOne_eq_nhds_one`: if `toGp` is an open embedding, the filter near `1` on `Γ` is
  the filter of neighbourhoods of `1`.
* `New.Period.localFieldOf`: the subfield of Q̄_p fixed by the image of `toGp`.
-/

section NearOne

open _root_.Module _root_.Filter _root_.Topology _root_.nonZeroDivisors _root_.AlgHom

variable {p : ℕ} [ThePrime p] {Γ : Type*} [Group Γ] [𝒥 : OverGp Γ p]

/-- A `ℚ_p`-algebra is flat over `ℤ_p`. -/
instance flat_padicInt_of_algebra_padic {B : Type*} [CommRing B] [Algebra ℤ_[p] B] [Algebra ℚ_[p] B]
    [IsScalarTower ℤ_[p] ℚ_[p] B] : Flat ℤ_[p] B := Module.Flat.trans ℤ_[p] ℚ_[p] B

variable (Γ) in
/-- The subfield of ℚ̄_p fixed by the image of `j : Γ → Gp p`. -/
noncomputable abbrev localFieldOf : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  fixedFieldOf 𝒥.toGp.range

/-- An element of ℚ̄_p lies in `localFieldOf Γ` if and only if every `j(g)` fixes it. -/
lemma mem_localFieldOf {x : PadicAlgCl p} : x ∈ localFieldOf Γ ↔ ∀ g : Γ, 𝒥.toGp g x = x := by
  simp

variable (Γ) in
/-- The filter of neighbourhoods of `1` in `Gp p` is finer than the image under `j` of the filter
near `1` on `Γ`: a set whose preimage under `j` is near `1` is a neighbourhood of `1`. This uses
that the image of `j` is open. -/
lemma nhds_one_le_map_nearOne : 𝓝 1 ≤ map toGp (nearOne Γ) := by
  have h_range_mem : Set.range 𝒥.toGp ∈ 𝓝 (1 : Gp p) :=
    𝒥.isOpen_range.out.mem_nhds (one_mem 𝒥.toGp.range)
  exact (map_comap_of_mem h_range_mem).ge

end NearOne

end New.Period

/-!
## An order instance, and base change of bilinear pairings

The ideals of `O^♭` are linearly ordered, and a `ℤ_p`-bilinear pairing extends to `A ⊗ T`
compatibly with maps `ψ ⊗ f`.
-/

namespace New.Period

/-!
## Admissibility: equivariant maps, finer filters, pull-back, Tate twists

* `New.Period.periodTensorMap`, `New.Period.tensorAction_periodTensorMap`: the map `b ⊗ x ↦ b ⊗ f x`
  and the diagonal actions.
* `New.Period.fixedPeriods.periodTensorMap_mem`,
  `New.Period.IsAdmissible.periodTensorMap_mem_span_fixedPeriods`: transfer along equivariant maps.
* `New.Period.IsAdmissible.mono`, `New.Period.IsAdmissible.tate_twist`,
  `New.Period.IsPotentiallyCrystalline.comp`: finer filters, Tate twists and pull-back.
-/

section Admissible

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Filter _root_.Submodule _root_.Module _root_.Function _root_.GRHReadable.Set _root_.Set _root_.Multiplicative _root_.TensorProduct.AlgebraTensorModule

variable {p : ℕ} [ThePrime p]
  {Γ R T R' T' : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [CommRing R'] [AddCommGroup T'] [Module R' T']
  [Algebra ℤ_[p] R'] [Module ℤ_[p] T'] [IsScalarTower ℤ_[p] R' T'] [𝒥 : OverGp Γ p]
  {ρ σ : Representation R Γ T} {ρ' : Representation R' Γ T'} {F F' : Filter Γ}
  {B B' M : Type*} [CommRing B] [Algebra ℤ_[p] B] [Monoid M] [MulSemiringAction M B]
  [SMulCommClass M ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B'] [MulSemiringAction M B']
  [SMulCommClass M ℤ_[p] B'] [Algebra B B'] [IsScalarTower ℤ_[p] B B'] [SMulDistribClass M B B']
  {f : T →ₗ[ℤ_[p]] T'} {Γ' : Type*} [Group Γ'] (φ : Γ' →* Γ) (m n : M) (g k : End R T)

/-- `Bmax ⊗ T` is torsion-free over `Bmax`: it is free, being `Bmax ⊗_{ℚ_p} (ℚ_p ⊗ T)`. -/
instance instIsTorsionFreeBmaxTensorProductPadicInt : IsTorsionFree Bmax (Bmax ⊗[ℤ_[p]] T) :=
  (Free.of_equiv (cancelBaseChange ℤ_[p] ℚ_[p] Bmax Bmax T)).instIsTorsionFree

/-! ### The semilinear maps `tensorAction` -/

/-- The map `b ⊗ x ↦ m b ⊗ g x` on `B ⊗ T` is semilinear for the action of `m` on `B`. -/
lemma tensorAction_smul (b : B) (x : B ⊗[ℤ_[p]] T) :
    tensorAction B m g (b • x) = (m • b) • tensorAction B m g x := by
  induction x with
  | add y z hy hz => simp only [smul_add, map_add, hy, hz]
  | _ => simp [tensorAction, smul_tmul']

/-! ### Criteria for admissibility and its stability -/

/-! ### Pull-back and the filter of elements near 1 -/

end Admissible

/-!
## The action on B ⊗ T in the coordinates of a basis of T

* `New.Period.coordAction`: apply `toGp g` to each coordinate, then multiply by the matrix of `ρ g`.
-/

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.TameInertia
attribute [-instance] _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tame inertia, Frobenius on roots of unity over ℚ_p, the cyclotomic character, Weil pairs

This file studies how inertia and Frobenius elements act on roots of unity and on roots of a
uniformiser over a henselian local field, and in particular over `ℚ_p`. Over `ℚ_ℓ`, with `G_ℓ`
(`New.Gp ℓ`) its absolute Galois group, a Frobenius for `q` raises roots of unity of order prime to
`ℓ` to the `q`-th power, and inertia fixes them. For Weil pairs, degrees add under products and are
determined by the Galois element.

## Main definitions and results

* `New.Cohomology.exists_inertia_smul_eq_of_orbit_subset`,
  `New.IsLocalGalois.exists_inertia_smul_eq_of_pow_eq`: inertia is transitive on the roots of an
  Eisenstein polynomial, in particular on the `n`-th roots of `π`.
* `New.IsLocalGalois.tame_inertia`: the tame theorem. Characters of inertia of order prime to the
  residue characteristic are governed by the action on an `n`-th root `y` of a uniformiser `π`.
  Its three parts are `New.IsLocalGalois.stabilizer_le_ker_of_pow_eq_one`,
  `New.IsLocalGalois.exists_map_eq_pow_of_isPrimitiveRoot` and
  `New.IsLocalGalois.map_conj_eq_pow_of_isFrob`.
* `New.Selmer.apply_eq_pow_of_isFrob`: a Frobenius for `q` (`New.IsFrob`) raises a root of unity of
  order prime to `ℓ` to the `q`-th power.
* `New.Selmer.exists_inertia_cyclotomicGp_eq`: every natural number prime to `p` is a value of the
  `p`-adic cyclotomic character on inertia. Inertia permutes the primitive `p ^ (k + 1)`-th roots of
  unity transitively, and `New.Selmer.exists_cyclotomicGp_eq_of_isClosed` passes to the limit by
  compactness.
* `New.Period.IsWeilPair.eq_pow_of_isFrob`: for a homomorphism `j` from a group `Γ` to the absolute
  Galois group of `ℚ_p` and a Weil pair `(j s, m)`, the element `j s` determines `p ^ m`.

Notions from other files:
* `New.IsLocalGalois`: Γ = Gal(Ω/k), with Ω algebraically closed of characteristic 0, stabilises A,
  and A ∩ k is a discrete valuation ring with finite residue field. So k is a henselian local field.
* `New.IsUniformiser`: `π` is a uniformiser of `K` for `A`: an element of `K` lies in the maximal
  ideal of `A` exactly when its valuation is at most that of `π`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

/-!
## Tame characters of inertia and roots of a uniformiser

`A` is a valuation ring of the algebraically closed field `Ω`; `A x` means `A.valuation x`, and
`valuationVia k A π` is `A` of the image of `π` in `Ω`, and `A.valuation` is written
multiplicatively: value `1` means a unit of `A`, value below `1` the maximal ideal.
-/

namespace New

open _root_.Polynomial _root_.IsSepClosed _root_.MulAction _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Set _root_.Set _root_.QuotientGroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {Γ k Ω : Type*} [Group Γ] [Field k] [Field Ω] [Algebra k Ω] [MulSemiringAction Γ Ω]
  {A : ValuationSubring Ω} {π : kˣ} (hπ : IsUniformiser A π.val) {s : Γ} (hs : s ∈ inertiaGroup Γ A)
  {n : ℕ} (hn : A.valuation n = 1) {y : Ω} (hy : y ^ n = algebraMap k Ω π)

namespace Cohomology

/-! ### Inertia and roots of order prime to the residue characteristic -/

/-- For `s` in inertia and a unit `w` of `A`, `s • w / w ≡ 1` modulo the maximal ideal. -/
lemma valuation_smul_div_sub_one_lt_one (hs : s ∈ inertiaGroup Γ A) {w : Ω} (hw : A w = 1) :
    A (s • w / w - 1) < 1 := by
  have hw_ne : w ≠ 0 := by aesop
  obtain ⟨-, h_frob⟩ := hs
  simpa [div_sub_one hw_ne, hw] using h_frob w

/-- If `n` is a unit of `A` and `y ^ n = π`, then `y ≠ 0` and `n ≠ 0`. -/
lemma ne_zero_of_tame_root {n : ℕ} (hn : A.valuation n = 1) {y : Ω}
    (hy : y ^ n = algebraMap k Ω π) : y ≠ 0 ∧ NeZero n := by
  have n_ne : n ≠ 0 := by aesop
  exact ⟨by rintro rfl; simpa [n_ne] using hy.symm, ⟨n_ne⟩⟩

end Cohomology

include hπ

variable [TopologicalSpace Γ] [G : IsLocalGalois Γ k A]

/-! ### Transitivity of inertia on roots of a uniformiser -/

/-- For `y ≠ 0` whose orbit under inertia has `m` elements (the index of its stabiliser), the
valuation of `y ^ m` is an integral power of that of the uniformiser `π` (the section hypothesis
`hπ : IsUniformiser A π`). -/
lemma IsLocalGalois.exists_valuation_pow_inertia_index (hy_ne : y ≠ 0) :
    ∃ d : ℤ, A y ^ (stabilizer (inertiaGroup Γ A) y).index = valuationVia k A π ^ d := by
  -- The left side is the valuation of an element `c` of the fixed field of inertia
  -- (`exists_val_eq_pow_index`), and such an element has an integral order `d`.
  have h_decomp (g : inertiaGroup Γ A) : (g : Γ) ∈ decompGroup Γ A := g.property.left
  obtain ⟨⟨c, hc_fix⟩, hc : A c = A y ^ (stabilizer (inertiaGroup Γ A) y).index⟩ :=
    exists_val_eq_pow_index h_decomp y
  -- If `c = 0`, then `A y ^ index ≤ A 0 = 0`, so `A y = 0`, against `y ≠ 0`.
  have hc_ne : c ≠ 0 := by rintro rfl; simpa [hy_ne] using hc.ge
  obtain ⟨d, hd⟩ : ∃ d : ℤ, ordRat k A (.ofMul (.mk0 c hc_ne)) = d :=
    G.exists_ordRat_eq_intCast fun g hg ↦ DiscreteUnits.ext (hc_fix ⟨g, hg⟩)
  have h_val : A c ^ 1 = valuationVia k A π ^ d :=
    (hπ.valuation_pow_eq_zpow_iff_mul_ordRat_eq G (x := .ofMul (.mk0 c hc_ne)) 1 d).mpr
      (by simpa using hd)
  exact ⟨d, by simpa [hc] using h_val⟩

/-- Eisenstein's criterion over the fixed field of inertia: if `x ^ n` has the valuation of the
uniformiser `π` (the section hypothesis `hπ`) and the inertia orbit of `x` lies in a set `T` of at
most `n` elements, then every `y` in `T` is `g • x` for some `g` in inertia. -/
lemma Cohomology.exists_inertia_smul_eq_of_orbit_subset {x y : Ω} {T : Finset Ω} {n : ℕ}
    (hT_card : #T ≤ n) (hx : valuationVia k A π = A x ^ n)
    (h_orbit : ∀ g : inertiaGroup Γ A, g.val • x ∈ T) (hy : y ∈ T) :
    ∃ g ∈ inertiaGroup Γ A, g • x = y := by
  -- `A x ^ n` is the valuation of `π`, which is below `1`; so `x ≠ 0` and `A x ≠ 1`.
  have val_lt : valuationVia k A π < 1 := hπ.valuationVia_lt_one
  -- (`n = 0` is impossible: then `π` would have valuation `1`.)
  have ⟨x_ne, val_ne⟩ : x ≠ 0 ∧ A.valuation x ≠ 1 := by
    cases n with
    | zero => aesop
    | succ n => aesop
  have orbit_sub : orbit (inertiaGroup Γ A) x ⊆ T := forall_mem_range.mpr h_orbit
  -- `A.valuation x ^ #orbit` is a power of `A.valuation π = A.valuation x ^ n`, so `n` divides the
  -- orbit size.
  have dvd : n ∣ (orbit (inertiaGroup Γ A) x).ncard := by
    obtain ⟨d, hd⟩ := G.exists_valuation_pow_inertia_index hπ x_ne
    -- `A x ^ index = A x ^ (n * d)`; as `A x` is neither `0` nor `1`, `index = n * d`.
    have h_index : ((orbit (inertiaGroup Γ A) x).ncard : ℤ) = n * d := by
      rw [← index_stabilizer]
      refine zpow_right_injective₀ (zero_lt_iff.2 (by simpa using x_ne)) val_ne ?_
      simp only [zpow_natCast, hd, hx, zpow_mul]
    exact Int.ofNat_dvd.1 ⟨d, h_index⟩
  have card_le : (T : Set Ω).ncard ≤ (orbit (inertiaGroup Γ A) x).ncard :=
    mod_cast hT_card.trans <|
      n.le_of_dvd ((nonempty_orbit x).ncard_pos (T.finite_toSet.subset orbit_sub)) dvd
  have orbit_eq : orbit (inertiaGroup Γ A) x = T := eq_of_subset_of_ncard_le orbit_sub card_le
  obtain ⟨g, hg⟩ : ∃ g : inertiaGroup Γ A, g • x = y := orbit_eq.ge hy
  exact ⟨g, g.property, hg⟩

/-- Let `Γ` be the Galois group of `Ω / k`, where `Ω` is algebraically closed of characteristic 0,
`Γ` stabilises the valuation subring `A`, and `A ∩ k` is a discrete valuation ring with finite
residue field (`IsLocalGalois`), and let `π` be a uniformiser of `k` for `A`. For `n > 0`, if
`x ^ n = π` and `y ^ n = x ^ n`, then some element `g` of the inertia group of `A` satisfies
`g • x = y`, so inertia acts transitively on the `n`-th roots of `π`.

This is the surjectivity in the structure theorem for tame inertia, at each finite level `n > 0`, in
characteristic 0. -/
lemma IsLocalGalois.exists_inertia_smul_eq_of_pow_eq {x y : Ω} {n : ℕ} (hn_pos : 0 < n)
    (hx : x ^ n = algebraMap k Ω π) (hy : y ^ n = x ^ n) :
    ∃ g ∈ inertiaGroup Γ A, g • x = y := by
  classical
  -- The orbit of `x` lies in the set of the at most `n` roots of `X ^ n - x ^ n`.
  let R := (nthRoots n (x ^ n)).toFinset
  have card_le : #R ≤ n := (Multiset.toFinset_card_le _).trans (card_nthRoots n (x ^ n))
  have h_val : valuationVia k A π = A x ^ n := by simp [valuationVia, ← hx]
  have h_orbit (g : inertiaGroup Γ A) : (g : Γ) • x ∈ R := by simp [R, hn_pos, hx, ← smul_pow']
  exact exists_inertia_smul_eq_of_orbit_subset hπ card_le h_val h_orbit (by simp [R, hn_pos, hy])

/-! ### The tame theorem -/

end New

namespace New.Selmer

/-!
## Roots of unity of order prime to ℓ over ℚ_ℓ

`G_ℓ` (`New.Gp ℓ`) is the absolute Galois group of `ℚ_ℓ`, and `New.intQpBar ℓ` is the valuation ring
of the algebraic closure of `ℚ_ℓ`; `intQpBar ℓ x` is the valuation of `x` for this ring.
-/

section FrobeniusOnRoots

variable {ℓ : ℕ} [Fact ℓ.Prime] {φ : Gp ℓ} {q M : ℕ} {z : PadicAlgCl ℓ}

/-- `ℓ` is a uniformiser of `ℚ_ℓ` for the valuation ring `intQpBar ℓ` of `ℚ̄_ℓ`: an element of `ℚ_ℓ`
has valuation below `1` exactly when its valuation is at most that of `ℓ`. -/
lemma isUniformiser_ell : IsUniformiser (intQpBar ℓ) (Units.mk0 (ℓ : ℚ_[ℓ]) NeZero.out).val := by
  -- In `ℚ_[ℓ]`, norm `< 1` means norm `≤ ℓ⁻¹`.
  intro x
  -- `-map_natCast`: `ℓ` must stay in `ℚ_ℓ`, where `simp` knows that its norm is `ℓ⁻¹`.
  simpa [valuation_intQpBar_lt_one_iff, valuation_intQpBar_le_iff, -map_natCast] using
    x.norm_lt_pow_iff_norm_le_pow_sub_one 0

/-- A natural number prime to `ℓ` is a unit of the valuation ring of `ℚ̄_ℓ`. -/
lemma valuation_natCast_eq_one (hM : ¬ℓ ∣ M) : intQpBar ℓ M = 1 := by
  -- The norm of `M` in `ℚ̄_ℓ` is its norm in `ℚ_ℓ`.
  rw [eq_iff_le_not_lt, valuation_intQpBar_lt_one_iff,
    ← map_natCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) M, PadicAlgCl.norm_extends]
  simpa using hM

/-- Let `φ` in `G_ℓ` be a Frobenius for `q` in the sense of `New.IsFrob`. Then `φ` sends every
`M`-th root of unity `z` to `z ^ q`, provided `M` is prime to `ℓ`. -/
lemma apply_eq_pow_of_isFrob (hφ : IsFrob (intQpBar ℓ) q φ) (hM : ¬ℓ ∣ M) (hz : z ^ M = 1) :
    φ z = z ^ q := by
  have hM_neZero : NeZero M := ⟨fun h ↦ hM (by simp [h])⟩
  -- The cyclotomic character modulo `M` takes the value `q` at `φ`.
  exact cyclotomicCharMod_eq_iff.mp (hφ.cyclotomicCharMod_eq (valuation_natCast_eq_one hM)) z hz

end FrobeniusOnRoots

/-!
## The p-adic cyclotomic character on inertia

`[ThePrime p]` fixes `p` as a prime; `New.cyclotomicGp` is the `p`-adic cyclotomic character of
`Gal(ℚ̄_p/ℚ_p)` and `New.inertiaGroup _ (New.intQpBar p)` its inertia group.
-/

section CyclotomicRamification

open _root_.GRHReadable.Finset _root_.Finset _root_.PadicInt _root_.GRHReadable.New.Cohomology _root_.Units _root_.GRHReadable.New.Period _root_.HasEnoughRootsOfUnity

variable {p : ℕ} [ThePrime p]

/-- Let `S ⊆ G_p` be closed and `a` a natural number. If for every `k` each primitive
`p ^ (k + 1)`-th root of unity `ζ` is sent to `ζ ^ a` by some element of `S`, then the `p`-adic
cyclotomic character `cyclotomicGp` takes the value `a` at some `g ∈ S`. -/
lemma exists_cyclotomicGp_eq_of_isClosed {S : Set (Gp p)} (a : ℕ) (hS : IsClosed S)
    (h_pow : ∀ (k : ℕ) (ζ : PadicAlgCl p), IsPrimitiveRoot ζ (p ^ (k + 1)) → ∃ g ∈ S, g ζ = ζ ^ a) :
    ∃ g ∈ S, (cyclotomicGp g).val = a := by
  -- The image of `S` under the cyclotomic character is closed, and `a` is a limit of its points.
  have h_closed : IsClosed ((fun g : Gp p ↦ (cyclotomicGp g).val) '' S) :=
    (continuous_val.comp (continuous_cyclotomicChar p)).isClosedMap _ hS
  refine (Metric.mem_of_closed' h_closed).mpr fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (p : ℝ) ^ (-(k : ℤ)) < ε := exists_pow_neg_lt p hε
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ (k + 1))
  obtain ⟨g, hg, hgζ⟩ : ∃ g ∈ S, g ζ = ζ ^ a := h_pow k ζ hζ
  -- As `g ζ = ζ ^ a`, the character of `g` is `a` modulo `p ^ (k + 1)`, hence modulo `p ^ k`.
  refine ⟨_, ⟨g, hg, rfl⟩, hk.trans_le' ?_⟩
  rw [dist_eq_norm', norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  exact (pow_dvd_cyclotomicChar_sub_iff k).mpr
    (cyclotomicCharMod_eq_of_dvd ⟨p, rfl⟩ (cyclotomicCharMod_eq_of_isPrimitiveRoot hζ hgζ))

/-- Every natural number `a` prime to `p` is the value of the `p`-adic cyclotomic character at some
element of the inertia group of `G_p`; that is, the extension of `ℚ_p` by all `p`-power roots of
unity is totally ramified. -/
lemma exists_inertia_cyclotomicGp_eq (a : ℕ) (h_cop : p.Coprime a) :
    ∃ g ∈ inertiaGroup (Gp p) (intQpBar p), (cyclotomicGp g).val = a := by
  classical
  refine exists_cyclotomicGp_eq_of_isClosed a isClosed_inertiaGroup fun s ξ hξ ↦ ?_
  -- `ξ - 1` is a uniformiser of `ℚ_p(ξ)`: its `totient (p ^ (s + 1))`-th power has the valuation of
  -- `p`. Its conjugates lie in the set `T` of the `totient (p ^ (s + 1))` elements `ζ - 1`, `ζ` a
  -- primitive root. So the inertia orbit of `ξ - 1` is all of `T`
  -- (`exists_inertia_smul_eq_of_orbit_subset`) and contains `ξ ^ a - 1`.
  let T : Finset (PadicAlgCl p) :=
    (primitiveRoots (p ^ (s + 1)) (PadicAlgCl p)).image fun ζ : PadicAlgCl p ↦ ζ - 1
  have card_T : #T ≤ (p ^ (s + 1)).totient := card_image_le.trans_eq hξ.card_primitiveRoots
  have mem_T : ξ ^ a - 1 ∈ T := by
    simpa [T, NeZero.pos] using hξ.pow_of_coprime a (h_cop.symm.pow_right _)
  suffices ∃ g ∈ inertiaGroup (Gp p) (intQpBar p), g • (ξ - 1) = ξ ^ a - 1 by simpa
  refine exists_inertia_smul_eq_of_orbit_subset isUniformiser_ell card_T ?_ (fun g ↦ ?_) mem_T
  · simp [← map_pow, le_antisymm_iff, valuation_intQpBar_le_iff, norm_zeta_sub_one_pow hξ]
  · simp [T, hξ.map_of_injective, AlgEquiv.injective, NeZero.pos]

end CyclotomicRamification

end New.Selmer

/-!
## Weil pairs: products, powers and uniqueness of the degree

`New.Period.IsWeilPair s m` says that `s` in the absolute Galois group of `ℚ_p` acts on the residue
field of `ℚ̄_p` as `x ↦ x ^ (1 / p ^ m)`. The lemmas concern elements `j s`, where `j` is a
homomorphism from a group `Γ` to this Galois group.
-/

/-!
## Inertia and roots of unity of order prime to p

Over `ℚ_p`, inertia fixes the roots of unity of order prime to `p`
(`New.Selmer.apply_eq_self_of_mem_inertiaGroup`). For `f ≠ 0` the natural number `p ^ f - 1` is such
an order: it is nonzero (a `NeZero` instance) and prime to `p` (`New.Selmer.not_dvd_pow_sub_one`).
-/

namespace New.Selmer

open _root_.NeZero _root_.ZMod

variable {p : ℕ} [ThePrime p] {f : ℕ} [NeZero f] {g : Gp p}

/-- For `f ≠ 0`, the prime `p` does not divide `p ^ f - 1`. -/
lemma not_dvd_pow_sub_one : ¬p ∣ p ^ f - 1 := by simp [← natCast_eq_zero_iff, pos, ne, natCast_self]

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Local.ArtinMap
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local and global Artin maps, algebraic Hecke characters and tame inertia

The file defines the local Artin map `New.artinAt` with values in `Γ^ab`, the global Artin map
`New.artinMap` of a number field `K`, and algebraic Hecke characters. In the parts on number fields,
`Γ` is the Galois group (`IsProGalois Γ K Ω`) of an algebraically closed field `Ω` over `K`; `Ω` has
no binder here (it is fixed elsewhere), and `New.ClosurePlace` is the type of valuation subrings of
`Ω`. For a local field, the file shows that the local Artin map sends uniformisers to inverse
Frobenii. At a place of a number field, it proves the main properties of the local Artin map
`New.localArtin`: the defining formula, compatibility with norms, its image, its relation to
`New.artinAt`, and tame inertia.

## Main definitions and results

* `New.artinAt`: the local Artin map at `v`, with values in the topological abelianisation of `Γ`.
* `New.artinMap`: the global Artin map from the finite ideles of `K` to the abelianised Galois
  group. It is chosen (`Classical.epsilon`) so that each character of `Γ` takes on it the product of
  its values on the local Artin maps. This file does not prove that such a map exists;
  `New.abelianLift_artinMap_eq_finprod_of_exists` gives the product formula when one does.
* `New.algHeckeChars`, `New.AlgHeckeChar`: algebraic Hecke characters, as characters of the finite
  ideles (`New.AlgHeckeChar.character`) together with their infinity type
  (`New.AlgHeckeChar.infinityType`).
* `New.IsPlaceOver.isLocalArtin_localArtin`: the formula holds; the local theory in `ℚ̄_p` then
  applies.
* `New.IsTameGenerator`, `New.IsPlaceOver.exists_eq_pow_and_apply_conj_eq_pow`: tame generators of
  inertia, and the values on inertia of a homomorphism of exponent prime to `w`.
* `New.IsPlaceOver.tameGenerator`, `New.IsPlaceOver.tame_inertia`,
  `New.IsPlaceOver.exists_isTameUnit`: a chosen tame generator, and a unit of `K_w`
  whose symbol it is and whose residue generates the units of the residue field.

Notions from other files:
* `New.localArtin Γ A w`: a chosen homomorphism from `K_w^×` to the topological abelianisation of
  the decomposition group of `A`, pinned down on `K^×` by `New.IsLocalArtin`.
* `New.IsCompletionEmb w p Γ A j`: embeddings of `K_w` and of `Ω` (by `j`) in `ℚ̄_p` that induce `A`
  and make the decomposition group of `A` the Galois group of `ℚ̄_p` over `K_w`.
* `New.IsLocalArtin`: The homomorphism `f : Lˣ → Γ^ab` satisfies `New.Cohomology.classOfInvariant (χ
  (f x)) = −(δχ ∪ x)` for all continuous characters `χ` and all `x` in `Lˣ`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsPlaceOver`: The valuation subring `A` of `Ω` lies over the prime `w` of `K`: an integer of
  `K` is in the maximal ideal of `A` exactly when it lies in `w`.
* `New.QZChar.abelianLift`: The homomorphism induced by the continuous character χ on the
  topological abelianisation of Γ, with values in ℚ/ℤ written multiplicatively.

## Relation to the literature

Known result: Local class field theory, with Brauer invariant, Artin map, norms and tame symbol. It
is proved for henselian fields such as fixed fields of decomposition groups, with the norm index in
prime degree coming from Tate's lemma on the Herbrand quotient. Source: J.-P. Serre, Local Fields
(1979), XII–XIV; J. S. Milne, Class Field Theory (v4.03), I and III 2.

See also `Lib.ClassField.Avatar.LocalGlobalCompatibility` and `Lib.ClassField.Places.LocalFields`.
-/

noncomputable section

/-!
## The global Artin map and algebraic Hecke characters

* `New.star_locIdele`: complex conjugation of a CM field carries an idele with one component at `v`
  to the idele with the conjugate component at the conjugate place.
-/

namespace New

variable (Γ K : Type) [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K]

/-- The group of algebraic Hecke characters: pairs `(θ, n)` of a character `θ` of the finite
ideles with open kernel and an infinity type `n`, an integer for each embedding `σ : K → ℂ`,
such that `θ x = ∏ σ, σ x ^ (-n σ)` for all `x` in `Kˣ`. The condition is asked of all `x`, not
only of the totally positive ones, so this is the usual notion when `K` is totally complex. -/
def algHeckeChars : Subgroup (((𝔸f K)ˣ →* ℂˣ) × Multiplicative ((K →+* ℂ) → ℤ)) :=
  Subgroup.ofDiv
    {θ : ((𝔸f K)ˣ →* ℂˣ) × Multiplicative ((K →+* ℂ) → ℤ) |
      IsOpen (SetLike.coe θ.1.ker) ∧
      ∀ x : Kˣ, θ.1 (principalIdele x) = ∏ σ : K →+* ℂ, σ x ^ (-θ.2.toAdd σ)}
    ⟨1, by simp⟩ fun θ hθ η hη ↦ by
      constructor
      · -- The kernel of the quotient contains the open subgroup `θ.1.ker ⊓ η.1.ker`.
        exact Subgroup.isOpen_mono (H₁ := θ.1.ker ⊓ η.1.ker) (by aesop_cat) (hθ.1.inter hη.1)
      · simp_all [zpow_add₀, field, Finset.prod_mul_distrib]

/-- The type of algebraic Hecke characters of K: pairs (θ, n) of a character of the finite
ideles and its infinity type, as in `New.algHeckeChars`. -/
abbrev AlgHeckeChar : Type := ↥(algHeckeChars K)

/-- The character of the finite ideles of an algebraic Hecke character `θ = (χ, n)`: the map `χ`. -/
abbrev AlgHeckeChar.character {K : Type} [Field K] [NumberField K] (θ : AlgHeckeChar K) :
    (𝔸f K)ˣ →* ℂˣ :=
  θ.val.1

/-- The infinity type of an algebraic Hecke character `θ = (χ, n)`: the integer `n σ` for each
embedding `σ : K → ℂ`, with `χ x = ∏ σ, σ x ^ (-n σ)` for `x` in `Kˣ`. -/
abbrev AlgHeckeChar.infinityType {K : Type} [Field K] [NumberField K] (θ : AlgHeckeChar K) :
    (K →+* ℂ) → ℤ :=
  θ.val.2.toAdd

end New

/-!
## The local Artin map on uniformisers

One property of a homomorphism `F` with `New.IsLocalArtin Γ k A F`, the local Artin map of a local
field `k` with absolute Galois group `Γ` (`New.IsLocalGalois`).
-/

/-!
## The local Artin map at a place of a number field

Let `A` be a valuation subring of an algebraically closed `Ω` over the prime `w` of a number field
`K`, with decomposition group `D`. The map `New.localArtin` goes from `K_w^×` to `D^ab` and is
pinned down by `New.IsLocalArtin`: writing `Art` for `New.localArtin Γ A w`,
`χ (Art x) = -inv (χ, x)`, where `inv` is the local invariant (`New.Cohomology.classOfInvariant`
read backwards); so uniformisers go to inverse Frobenii.

`Γ` is the Galois group of `Ω / K`, and `(χ, x)` is the class `cyclicClass _ χ x` in `H²(D, Ω^×)`.
Valuations are multiplicative: `Valued.v x = exp (-n)` says that `x` has order `n` at `w`.
`New.FinPlace.q w`, written `w.q` or `q`, is the number of elements of the residue field.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.ArtinMap
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.FinPlace end GRHReadable.New.FinPlace
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The global Artin map: product of local symbols, continuity, splitting and norms

Γ is the Galois group of an algebraic closure Ω of a number field K (`New.IsProGalois`), and
`New.QZChar.abelianLift χ` is a continuous character χ : Γ → ℚ/ℤ seen on Γ^ab, written
multiplicatively. `New.artinAt` and `New.artinMap` are the local and global Artin maps with values
in Γ^ab; `New.decompGroup` and `New.inertiaGroup` are the decomposition and inertia groups of a
valuation subring A.

* `New.IsPlaceOver.range_abelianLift_comp_artinAt`,
  `New.IsPlaceOver.artinAt_units_trivial_iff_inertiaGroup_le`: the local symbols at v give the
  values of χ on the decomposition group; those of units vanish iff χ kills inertia.
* `New.IsPlaceOver.q_eq_and_comap_ne_self_of_decompGroup_le`: v splits completely in a Galois
  extension L of K whose group Gal(Ω/L) contains the decomposition group.
* `New.abelianLift_artinMap_eq_finprod`: the global symbol is the product of the local symbols.
* `New.continuous_artinMap`: the global Artin map is continuous.
* `New.artinMap_map_adeleNorm`: the Artin maps of K and of an extension L are compatible with the
  norm.

Notions from other files:
* `New.IsPlaceOver A v`: the valuation subring A of Ω lies over the finite place v of K.
* `New.ideleAt v a` is the component at v of a finite idele a; `New.locIdele v x` is the finite
  idele with component x at v and 1 elsewhere; `New.idelesUnitOff S` is the group of finite ideles
  that are units at every place outside S.

## Relation to the literature

Known; see `Lib.ClassField.Global.AlbertBrauerHasseNoether` for sources.
-/

namespace New

open _root_.Module _root_.GRHReadable.New.QZChar _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.FinPlace _root_.IsGalois

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]

/-- The character χ, as a homomorphism on Γ, takes at g the value of `abelianLift χ` at the class
of g. -/
lemma QZChar.toHom_eq_abelianLift [IsTopologicalGroup Γ] (χ : QZChar Γ) (g : Γ) :
    toHom χ g = abelianLift χ (g : TopologicalAbelianization Γ) :=
  rfl

/-! ### The global Artin map -/

/- `χ` is a character of `Γ` and `L` a number field over `K`. -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.Basic
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Characters of U(1) of a CM field: existence, weights and conjugates

This file studies characters of the idele group and of the unitary group `U(1)` of a CM field `E`.
Here `U(1)(𝔸)` is `unitary (𝔸 E)`, the group of adeles `u` with `u ū = 1`, and `(u : 𝔸 E).fst` and
`(u : 𝔸 E).snd` are the archimedean and finite components of `u`. `New.integralU1 S` denotes the
points with integral finite part that are 1 modulo the places of a finite set `S`. `μ.HasWeight e ψ`
says that `μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w)` for integral `u` and that `ψ_w = 1` for almost
all `w`.

## Main definitions and results

* `New.AutChar`: continuous unitary characters of `U(1)(𝔸) = {u | u ū = 1}` trivial on the elements
  that come from `E`.
* `New.AdelicU1ClassGroup`, `New.finite_u1_classGroup`: the class group of level `S`, the quotient
  of `U(1)(𝔸)` by the join of the rational points `New.rationalU1` and `New.integralU1 S`, is
  finite.
* `New.AutChar.exists_hasWeight_of_prod_eq_one`: a character of weight `e` and tame part `ψ` exists
  if the formula defining `μ.HasWeight e ψ` is trivial on the integers of `E` of norm one (these
  integers are roots of unity, by `New.pow_torsionOrder_eq_one`).
* `New.AutChar.tameChars`, `New.AutChar.exists_mem_tameChars`,
  `New.AutChar.exists_classGroup_char_eq_of_hasWeight_zero`, `New.AutChar.finite_tameChars`: the
  characters of weight 0 and level `S` are those of the class group, and they are finitely many.
* `New.AutChar.finite_setOf_hasWeight`: there are finitely many characters of a given weight and
  tame part.
* `New.AutChar.HasWeight.exists_conj`: for an automorphism σ of ℂ that permutes the embeddings of
  the CM type, σ ∘ μ on points with archimedean component 1 extends to a character with permuted
  weight and tame part σ ∘ ψ.

Notions from other files:
* `New.𝔸`: The ring ℂ^f × 𝔸_f, one copy of ℂ for each infinite place of E times the ring `𝔸f E` of
  finite adeles (whose units are the finite ideles): the adele ring of E when E is totally complex.
* `New.Ô`: The ring of finite adeles of E that are integral at every finite place.

## Relation to the literature

Known; see `Lib.ClassField.Global.CMSplittingCharacters` for sources.
-/

noncomputable section

/-!
## Hecke characters and characters of U(1), with base change

* `New.HeckeChar`: unitary Hecke characters, trivial on principal ideles.
-/

/-!
## Rational and integral points of U(1) and its class group

* `New.integralU1`: the points with integral finite part that are 1 modulo each place of a finite
  set S; an open subgroup (`New.isOpen_integralU1`).
* `New.exists_snd_div_divStar_finIdeleIncl_eq_one`: by Hilbert 90, the finite part of every point is
  y / ȳ for a finite idele y.
* `New.exists_eq_mul_star`, `New.divStar_surjective`: Hilbert 90 for a field with an involution,
  and for the ideles.
-/

section CharacterLevels

open _root_.NumberField _root_.NumberField.IsCMField _root_.GRHReadable.Subgroup _root_.Subgroup _root_.QuotientGroup

namespace New

variable {E : Type*} [Field E] [CMType E]
  (S : Finset (FinPlace E)) (u : unitary (𝔸 E))

open _root_.Prod

/-- The class group of `U(1)` of tame level `S`: the quotient of U(1)(𝔸) by the subgroup generated
by the rational points and the points with integral finite part that are 1 modulo every place of
the finite set `S`. -/
abbrev AdelicU1ClassGroup {E : Type*} [Field E] [CMType E] (S : Finset (FinPlace E)) :
    Type _ :=
  unitary (𝔸 E) ⧸ rationalU1 ⊔ integralU1 S

end New

end CharacterLevels

/-!
## Characters of given weight and tame part

* `New.AutChar.HasWeight.exists_pow_eq_prod`: a power of a value at a finite idele is algebraic,
  explicitly.
-/

/-! ## Galois conjugates of characters of U(1) -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeL.EulerProduct
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Euler products over primes of a number field and densities at primes of degree one

This file treats Hecke characters of a number field `K`, given by their finite part `ψ`, a
character of the finite ideles `(𝔸f K)ˣ`, and Euler products with coefficients `a v`, `‖a v‖ ≤ 1`,
over the primes `v` of `K`, as functions of a real variable `s > 1`.

* `New.IsHeckeOfType`: `ψ` has open kernel and `ψ x * ∏ w, (Φ w x / ‖Φ w x‖) ^ n w = 1` on `Kˣ`;
  `New.heckeCoeff ψ S` is the value of `ψ` at the local idele of the chosen uniformiser for `v ∉ S`,
  and `0` for `v ∈ S`.
* `New.eulerProd`: the product `∏ (1 - a v * q ^ (-s))⁻¹`, defined as `exp` of a sum of logarithms;
  `New.hasProd_eulerProd` says that it is the limit of the partial products.
* `New.hasSum_eulerProd`: for a completely multiplicative function on ideals, of modulus at most
  `1`, the product equals the Dirichlet series.
* `New.HasPrimeDensity`: the Dirichlet mean of `a` over the primes of degree one. Densities are
  linear and monotone (`New.HasPrimeDensity.sum`, `New.HasPrimeDensity.re_le_re`).
* `New.hasPrimeDensity_of_tendsto`: the density is read off from the order of the pole or zero of
  the product at `1`.

Up to a bounded error, the logarithm of the product is the sum of `a v * q ^ (-s)` over the primes
of degree one (`New.norm_log_one_add_neg_mul_cpow_sub_ite_le_of_norm_le_one`,
`New.sum_inv_minFac_sq_le_finrank`). Here `New.FinPlace K` is the type of nonzero primes of `𝓞 K`,
`q = v.q` is the absolute norm of `v`, and degree one means that `q` is prime.

Notions from other files:
* `New.locIdele v`: sends `x ∈ K_vˣ` to the finite idele with component `x` at `v` and `1`
  elsewhere; `New.uniformizer v` is a chosen uniformiser of the completion `K_v`.
* `Φ w` (class `New.PlaceEmbedding`): a chosen complex embedding of `K` inducing the infinite
  place `w`.

## Relation to the literature

Known; see `Lib.ClassField.HeckeL.ContinuationAtOne` for sources.
-/

noncomputable section

open _root_.NumberField _root_.IsDedekindDomain.HeightOneSpectrum _root_.Filter _root_.Topology _root_.Complex _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Module _root_.ContinuousAt _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set

namespace New

variable {K : Type*} [Field K] [NumberField K]
  (ψ : (𝔸f K)ˣ →* ℂˣ) (n : InfinitePlace K → ℤ) (a b : FinPlace K → ℂ) {s : ℝ}

variable {a b} {l l' : ℂ}

/-- For `‖a v‖ ≤ 1` and real `s ≥ 1`, the logarithm of the Euler factor `1 - a v * q ^ (-s)`
differs from `-(a v * q ^ (-s))` (if `q` is prime) or from `0` (if not) by at most `2 / p ^ 2`, with
`p` the least prime factor of `q`. -/
lemma norm_log_one_add_neg_mul_cpow_sub_ite_le_of_norm_le_one (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1)
    (hs : 1 ≤ s) (v : FinPlace K) :
    ‖Complex.log (1 + -(a v * v.q ^ (-s : ℂ))) -
        (if v.q.Prime then -(a v * v.q ^ (-s : ℂ)) else 0)‖ ≤ 2 / v.q.minFac ^ 2 := by
  set w : ℂ := -(a v * v.q ^ (-s : ℂ))
  have h_inv : ‖w‖ ≤ (v.q : ℝ)⁻¹ := norm_neg_mul_cpow_le_inv_of_norm_le_one ha hs v
  have h_half : ‖w‖ ≤ 2⁻¹ := h_inv.trans (inv_anti₀ two_pos (mod_cast v.one_lt_q))
  have h_log : ‖log (1 + w)‖ ≤ 2 * ‖w‖ := by grind [norm_log_one_add_half_le_self, norm_nonneg]
  split_ifs with hq
  · -- `q` is its own least factor, and `‖log (1 + w) - w‖ ≤ ‖w‖ ^ 2 / (1 - ‖w‖) / 2 ≤ 1 / q ^ 2`.
    calc ‖log (1 + w) - w‖ ≤ ((v.q : ℝ)⁻¹) ^ 2 * (1 - 2⁻¹)⁻¹ / 2 := by
          grw [norm_log_one_add_sub_self_le (h_half.trans_lt (by norm_num)),
            ← sub_le_sub_left h_half, h_inv]
      _ = 1 / (v.q : ℝ) ^ 2 := by ring
      _ ≤ 2 / v.q.minFac ^ 2 := by
          rw [hq.minFac_eq]
          gcongr
          norm_num
  · -- Nothing is subtracted, `‖log (1 + w)‖ ≤ 2 / q` and `minFac q ^ 2 ≤ q`.
    have h_sq_le : ((v.q.minFac : ℝ) ^ 2) ≤ v.q :=
      mod_cast Nat.minFac_sq_le_self (zero_lt_one.trans v.one_lt_q) hq
    have h_sq_pos : (0 : ℝ) < (v.q.minFac : ℝ) ^ 2 := pow_pos (mod_cast v.q.minFac_pos) 2
    rw [sub_zero]
    calc ‖log (1 + w)‖ ≤ 2 * (v.q : ℝ)⁻¹ := by grw [h_log, h_inv]
      _ ≤ 2 * ((v.q.minFac : ℝ) ^ 2)⁻¹ := by grw [inv_anti₀ h_sq_pos h_sq_le]
      _ = 2 / v.q.minFac ^ 2 := by rw [div_eq_mul_inv]

attribute [local simp] _root_.GRHReadable.New.eulerProd_eq_exp
/-- For `‖a v‖ ≤ 1` and real `s > 1`, `New.eulerProd a s` is the exponential of minus the sum of
the logarithms of the Euler factors `1 - a v * q ^ (-s)`. -/
lemma eulerProd_eq_exp_neg_tsum_log_of_norm_le_one (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) (hs : 1 < s) :
    eulerProd a s = exp (-∑' v : FinPlace K, Complex.log (1 + -(a v * v.q ^ (-s : ℂ)))) := by
  obtain ⟨h_eq, -, -⟩ := eulerProd_eq_exp ha hs
  exact h_eq

/-- For `‖a v‖ ≤ 1` and real `s > 1`, the logarithms of the Euler factors `1 - a v * q ^ (-s)` are
summable over the primes `v`. -/
lemma summable_log_one_add_neg_mul_cpow_of_norm_le_one (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1)
    (hs : 1 < s) : Summable fun v : FinPlace K ↦ Complex.log (1 + -(a v * v.q ^ (-s : ℂ))) := by
  obtain ⟨-, h_sum, -⟩ := eulerProd_eq_exp ha hs
  exact h_sum

/-- If `‖a v‖ ≤ 1` for all primes `v` of `K` and `s > 1` is real, the Euler product
`∏ v, (1 - a v * q ^ (-s))⁻¹` converges unconditionally to `New.eulerProd a s`. -/
lemma hasProd_eulerProd (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) (hs : 1 < s) :
    HasProd (fun v : FinPlace K ↦ (1 - a v * v.q ^ (-s : ℂ))⁻¹) (eulerProd a s) := by
  have h_sum := (summable_log_one_add_neg_mul_cpow_of_norm_le_one ha hs).hasSum
  rw [eulerProd_eq_exp_neg_tsum_log_of_norm_le_one ha hs, exp_neg]
  -- The factor `1 - x` is written `1 + -x`, the form whose logarithms are summed.
  simp only [sub_eq_add_neg]
  exact (hasProd_of_hasSum_log (fun v ↦ slitPlane_ne_zero
    (one_add_neg_mul_cpow_mem_slitPlane_of_norm_le_one ha hs.le v)) h_sum).inv₀ (exp_ne_zero _)

/-- If `‖a v‖ ≤ 1` for all `v` and `(s - 1) ^ l * eulerProd a s` tends to some `c ≠ 0` as real
`s ↓ 1`, with `l` a complex number, then `a` has density `l` over the primes of degree one. This
means `HasPrimeDensity a l`: the sum of `a v * q_v ^ (-s)` over the primes `v` of prime norm `q_v`
equals `l * log (1 / (s - 1))` plus a term bounded as `s ↓ 1`. (A pole of order `m` is the case
`l = m`, a zero of order `m` the case `l = -m`.) -/
lemma hasPrimeDensity_of_tendsto (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) {l : ℂ} {c : ℂ} (hc : c ≠ 0)
    (h_lim : Tendsto (fun s : ℝ ↦ (s - 1) ^ l * eulerProd a s) (𝓝[>] 1) (𝓝 c)) :
    HasPrimeDensity a l := by
  -- `logProd` is a continuous logarithm of `(s - 1) ^ l * eulerProd a s` for `s > 1`. As
  -- `exp logProd` tends to `c ≠ 0`, `logProd` stays bounded near `1`; and the logarithm of the
  -- Euler product differs from the sum over the primes of degree one by a bounded error.
  let L (s : ℝ) (v : FinPlace K) : ℂ := log (1 + -(a v * v.q ^ (-s : ℂ)))
  let logProd (s : ℝ) : ℂ := (s - 1).log * l + -∑' v, L s v
  have h_exp_logProd (s : ℝ) (hs_gt : 1 < s) : (s - 1) ^ l * eulerProd a s = exp (logProd s) := by
    have h_ne : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (mod_cast hs_gt.ne')
    rw [eulerProd_eq_exp_neg_tsum_log_of_norm_le_one ha hs_gt, cpow_def_of_ne_zero h_ne, ← exp_add]
    simp [logProd, L, ofReal_log (sub_nonneg.mpr hs_gt.le)]
  have h_exp : Tendsto (fun s : ℝ ↦ exp (logProd s) / c) (𝓝[>] 1) (𝓝 (c / c)) :=
    (tendsto_nhdsWithin_congr h_exp_logProd h_lim).div_const c
  have h_one : c / c ∈ slitPlane := by simp [div_self hc]
  obtain ⟨s₁, hs₁, h_slit⟩ :
      ∃ s₁ ∈ Set.Ioi (1 : ℝ), ∀ s ∈ Set.Ioc 1 s₁, exp (logProd s) / c ∈ slitPlane :=
    mem_nhdsGT_iff_exists_Ioc_subset.mp (h_exp (isOpen_slitPlane.mem_nhds h_one))
  have hlog_cont : ContinuousOn logProd (Ioc 1 s₁) := by
    refine .add (by fun_prop (disch := grind)) fun s ⟨hs_gt, _⟩ ↦ ?_
    obtain ⟨-, -, h_cont⟩ := eulerProd_eq_exp ha hs_gt
    exact h_cont.continuousWithinAt
  -- On `(1, s₁]` the function `logProd - log (exp logProd / c)` is a continuous logarithm of the
  -- constant `c`, so it is constant.
  have h_exp_eq (t : ℝ) (ht : t ∈ Ioc 1 s₁) : exp (logProd t - log (exp (logProd t) / c)) = c := by
    rw [exp_sub, exp_log (slitPlane_ne_zero (h_slit t ht)), div_div_cancel₀ (exp_ne_zero _)]
  have hlog_const (s : ℝ) (hs : s ∈ Set.Ioc 1 s₁) :
      logProd s - log (exp (logProd s) / c) = logProd s₁ - log (exp (logProd s₁) / c) :=
    isCoveringMap_exp.constOn_of_comp isPreconnected_Ioc
      (hlog_cont.fun_sub ((hlog_cont.cexp.div_const c).clog h_slit))
      (fun t ht t' ht' ↦ Subtype.ext ((h_exp_eq t ht).trans (h_exp_eq t' ht').symm)) hs
      ⟨hs₁, le_rfl⟩
  let C : ℂ := logProd s₁ - log (exp (logProd s₁) / c)
  have hlog_bdd : (fun s ↦ C + log (exp (logProd s) / c)) =O[𝓝[>] 1] (1 : ℝ → ℝ) :=
    ((h_exp.clog h_one).const_add C).isBigO_one ℝ
  -- The error terms `E s v` are bounded, uniformly in `s > 1`, by a convergent series.
  let E (s : ℝ) (v : FinPlace K) : ℂ := L s v - ite v.q.Prime (-(a v * v.q ^ (-s : ℂ))) 0
  have hE_le (s : ℝ) (hs : 1 < s) (v : FinPlace K) : ‖E s v‖ ≤ 2 * (v.q.minFac ^ 2 : ℝ)⁻¹ :=
    (norm_log_one_add_neg_mul_cpow_sub_ite_le_of_norm_le_one ha hs.le v).trans_eq
      (div_eq_mul_inv _ _)
  have h_sum : Summable fun v : FinPlace K ↦ 2 * (v.q.minFac ^ 2 : ℝ)⁻¹ :=
    (summable_of_sum_le (fun v ↦ by positivity) sum_inv_minFac_sq_le_finrank).mul_left 2
  have hE_bdd : (fun s ↦ ∑' v, E s v) =O[𝓝[>] 1] (1 : ℝ → ℝ) :=
    (isBoundedUnder_of_eventually_le <| eventually_mem_nhdsWithin.mono fun s hs ↦
      tsum_of_norm_bounded h_sum.hasSum (hE_le s hs)).isBigO_one ℝ
  -- The bounded error term: the sum of the `E s v` plus `logProd s`, written as the constant
  -- logarithm `C` of `c` plus `log (exp (logProd s) / c)`.
  let err (s : ℝ) : ℂ := ∑' v, E s v + (C + log (exp (logProd s) / c))
  refine ⟨err, hE_bdd.add hlog_bdd, .mono (Ioc_mem_nhdsGT hs₁) fun s ⟨hs_gt, hs_le⟩ ↦ ?_⟩
  -- The terms are `E s v - L s v`, and `-∑' v, L s v = logProd s - log (s - 1) * l`.
  have h_terms : (fun v : FinPlace K ↦ ite v.q.Prime (a v) 0 * v.q ^ (-s : ℂ)) =
      fun v ↦ E s v - L s v := by grind
  have h_value : err s - l * Real.log (s - 1) = ∑' v, E s v - ∑' v, L s v := by
    linear_combination -hlog_const s ⟨hs_gt, hs_le⟩
  rw [h_terms, h_value]
  exact (h_sum.of_norm_bounded (hE_le s hs_gt)).hasSum.sub
    (summable_log_one_add_neg_mul_cpow_of_norm_le_one ha hs_gt).hasSum

open _root_.Real

/-- Euler product: for `χ` multiplicative on the ideals of `𝓞 K` with `‖χ I‖ ≤ 1` and real `s > 1`,
the series `∑ I, χ I * N(I) ^ (-s)` converges to the Euler product with coefficients `χ v`. -/
lemma hasSum_eulerProd (χ : Ideal (𝓞 K) →* ℂ) (hχ : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1) (hs : 1 < s) :
    HasSum (fun I : Ideal (𝓞 K) ↦ χ I * I.absNorm ^ (-s : ℂ))
      (eulerProd (fun v : FinPlace K ↦ χ v.asIdeal) s) := by
  classical
  -- Sieve: multiplying the series by the factors `1 - χ v * N v ^ (-s)`, `v ∈ T`, removes the
  -- ideals divisible by a prime of `T`. As `T` grows only the term `1` of the unit ideal survives,
  -- so the sum of the series times the inverse of the Euler product is `1`.
  let t (I : Ideal (𝓞 K)) : ℂ := χ I * I.absNorm ^ (-s : ℂ)
  let sieved (T : Finset (FinPlace K)) (I : Ideal (𝓞 K)) : ℂ :=
    if ∀ v ∈ T, ¬v.asIdeal ∣ I then t I else 0
  have h_norm_le (I : Ideal (𝓞 K)) : ‖t I‖ ≤ (absNorm I : ℝ) ^ (-s) := by
    grw [norm_mul_le, hχ, norm_cpow_le]
    simp
  have h_summable : Summable t := (summable_absNorm_rpow hs).of_norm_bounded h_norm_le
  have h_sieve (T : Finset (FinPlace K)) :
      HasSum (sieved T) ((∑' I, t I) * ∏ v ∈ T, (1 - t v.asIdeal)) := by
    induction T using Finset.cons_induction with
    | empty => simpa [sieved] using h_summable.hasSum
    | cons v T hv ih =>
      -- The terms removed at `v` are those of the ideals `v * I`: they are `t v` times the old
      -- terms at `I`.
      let removed (I : Ideal (𝓞 K)) : ℂ := sieved T I - sieved (cons v T hv) I
      have h_mul (I : Ideal (𝓞 K)) : removed (v.asIdeal * I) = t v.asIdeal * sieved T I := by
        -- `t` is multiplicative; `v ∣ v * I`, and a prime `w ∈ T` (so `w ≠ v`) divides `v * I`
        -- if and only if it divides `I`.
        have h_t_mul : t (v.asIdeal * I) = t v.asIdeal * t I := by
          simp only [t, map_mul, Nat.cast_mul, natCast_mul_natCast_cpow]
          ring
        have h_cons_zero : sieved (cons v T hv) (v.asIdeal * I) = 0 :=
          ite_eq_right fun h ↦ h v (mem_cons_self v T) (dvd_mul_right v.asIdeal I)
        have h_iff : (∀ w ∈ T, ¬w.asIdeal ∣ v.asIdeal * I) ↔ ∀ w ∈ T, ¬w.asIdeal ∣ I := by
          refine forall₂_congr fun w hw ↦ ?_
          simp [(prime w).dvd_mul, prime_dvd_prime_iff_eq (prime w) (prime v),
            asIdeal_injective.ne (ne_of_mem_of_not_mem hw hv)]
        simp only [removed, h_cons_zero, sub_zero]
        simp only [sieved, h_iff, h_t_mul, mul_ite, mul_zero]
      have h_off : ∀ I ∉ Set.range fun J : Ideal (𝓞 K) ↦ v.asIdeal * J, removed I = 0 := by
        grind [dvd_def]
      have h_removed :
          HasSum removed (t v.asIdeal * ((∑' I, t I) * ∏ w ∈ T, (1 - t w.asIdeal))) :=
        ((mul_right_injective₀ v.ne_bot).hasSum_iff h_off).mp
          ((ih.mul_left (t v.asIdeal)).congr_fun h_mul)
      rw [prod_cons, mul_left_comm, one_sub_mul]
      exact (ih.sub h_removed).congr_fun fun I ↦ (sub_sub_self _ _).symm
  -- Termwise limit: a proper ideal lies in some prime, and is removed once `T` contains it.
  have h_term (I : Ideal (𝓞 K)) :
      Tendsto (fun T ↦ sieved T I) atTop (𝓝 (if I = ⊤ then 1 else 0)) := by
    split_ifs with hI
    · simp [sieved, t, hI, ← one_eq_top, (prime _).not_dvd_one]
    · obtain ⟨v, hI_le⟩ : ∃ v : FinPlace K, I ≤ v.asIdeal :=
        (ideal_ne_top_iff_exists (RingOfIntegers.not_isField K) I).mp hI
      have h_zero : ∀ T ≥ ({v} : Finset (FinPlace K)), sieved T I = 0 := by grind [dvd_iff_le]
      exact tendsto_atTop_of_eventually_const h_zero
  -- Dominated convergence: each sieved term is `t I` or `0`.
  have h_bound (T : Finset (FinPlace K)) (I : Ideal (𝓞 K)) : ‖sieved T I‖ ≤ ‖t I‖ := by
    grind [norm_zero]
  have h_lim_one : Tendsto (fun T : Finset (FinPlace K) ↦ (∑' I, t I) * ∏ v ∈ T, (1 - t v.asIdeal))
      atTop (𝓝 1) := by
    have h_dom := tendsto_tsum_of_dominated_convergence h_summable.norm h_term (.of_forall h_bound)
    rw [tsum_ite_eq] at h_dom
    exact h_dom.congr fun T ↦ (h_sieve T).tsum_eq
  -- The partial products of the factors `1 - t v` tend to the inverse of the Euler product.
  have h_lim_prod : HasProd (fun v : FinPlace K ↦ 1 - t v.asIdeal)
      (eulerProd (fun v : FinPlace K ↦ χ v.asIdeal) s)⁻¹ := by
    have h_ne : eulerProd (fun v : FinPlace K ↦ χ v.asIdeal) s ≠ 0 := by
      simp [eulerProd_eq_exp_neg_tsum_log_of_norm_le_one (fun v ↦ hχ v.asIdeal) hs]
    simpa only [inv_inv] using (hasProd_eulerProd (fun v ↦ hχ v.asIdeal) hs).inv₀ h_ne
  exact h_summable.hasSum_iff.mpr
    (eq_of_mul_inv_eq_one (tendsto_nhds_unique (h_lim_prod.const_mul _) h_lim_one))

/-- Densities are linear: if each `a i` has density `l i` over the primes of degree one, then
`∑ i, w i * a i` has density `∑ i, w i * l i`. -/
lemma HasPrimeDensity.sum {ι : Type*} [Fintype ι] {a : ι → FinPlace K → ℂ} (w : ι → ℂ) {l : ι → ℂ}
    (h : ∀ i : ι, HasPrimeDensity (a i) (l i)) :
    HasPrimeDensity (fun v : FinPlace K ↦ ∑ i : ι, w i * a i v) (∑ i : ι, w i * l i) := by
  -- Take the same combination of the bounded error terms.
  choose x h_bdd h_sum using show ∀ i, ∃ x : ℝ → ℂ, x =O[𝓝[>] 1] (1 : ℝ → ℝ) ∧
      ∀ᶠ s : ℝ in 𝓝[>] 1, HasSum (fun v : FinPlace K ↦ ite v.q.Prime (a i v) 0 * v.q ^ (-s : ℂ))
        (x s - l i * Real.log (s - 1)) from h
  refine ⟨∑ i, fun s ↦ w i * x i s, .sum fun i _ ↦ (h_bdd i).const_mul_left (w i), ?_⟩
  filter_upwards [eventually_all.mpr h_sum] with s hs
  have h_each : HasSum (fun v : FinPlace K ↦ ∑ i, w i * (ite v.q.Prime (a i v) 0 * v.q ^ (-s : ℂ)))
      (∑ i, w i * (x i s - l i * Real.log (s - 1))) :=
    hasSum_sum fun i _ ↦ (hs i).mul_left (w i)
  have h_terms (v : FinPlace K) : ite v.q.Prime (∑ i, w i * a i v) 0 * v.q ^ (-s : ℂ) =
      ∑ i, w i * (ite v.q.Prime (a i v) 0 * v.q ^ (-s : ℂ)) := by
    by_cases hq : v.q.Prime <;> simp [hq, Finset.sum_mul, mul_assoc]
  have h_value : ∑ i, w i * (x i s - l i * Real.log (s - 1)) =
      (∑ i, fun s ↦ w i * x i s) s - (∑ i, w i * l i) * Real.log (s - 1) := by
    simp [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
  rw [h_value] at h_each
  exact h_each.congr_fun h_terms

/-- Suppose `a` has density `l` and `b` has density `l'` in the Dirichlet sense of
`HasPrimeDensity`: over the primes `v` of degree one (prime norm `q_v`),
`∑ a v * q_v ^ (-s) = l * log (1 / (s - 1)) + O(1)` as `s ↓ 1`, and likewise for `b` and `l'`.
Suppose also that `Re (a v) ≤ Re (b v)` for all but finitely many primes `v` of degree one. Then
`Re l ≤ Re l'`. -/
lemma HasPrimeDensity.re_le_re (ha : HasPrimeDensity a l) (hb : HasPrimeDensity b l')
    (h_le : ∀ᶠ v : FinPlace K in cofinite, v.q.Prime → (a v).re ≤ (b v).re) :
    l.re ≤ l'.re := by
  -- Subtract the two series. Outside a finite set `S` the terms `d s v` have real part `≥ 0`, so
  -- `∑ v ∈ S, re (d s v) + re (l' - l) log (s - 1) ≤ ‖y s - x s‖`, which is bounded as `s ↓ 1`.
  -- If `re l' < re l` the left side tends to `+∞`.
  obtain ⟨x, hx_bdd, hx_sum⟩ : ∃ x : ℝ → ℂ, x =O[𝓝[>] 1] (1 : ℝ → ℝ) ∧ ∀ᶠ s : ℝ in 𝓝[>] 1,
      HasSum (fun v : FinPlace K ↦ ite v.q.Prime (a v) 0 * v.q ^ (-s : ℂ))
        (x s - l * Real.log (s - 1)) := ha
  obtain ⟨y, hy_bdd, hy_sum⟩ : ∃ y : ℝ → ℂ, y =O[𝓝[>] 1] (1 : ℝ → ℝ) ∧ ∀ᶠ s : ℝ in 𝓝[>] 1,
      HasSum (fun v : FinPlace K ↦ ite v.q.Prime (b v) 0 * v.q ^ (-s : ℂ))
        (y s - l' * Real.log (s - 1)) := hb
  by_contra! h_lt : l'.re < l.re
  -- `S`: the finitely many primes where the hypothesis `h_le` fails.
  let S : Finset (FinPlace K) := (eventually_cofinite.mp h_le).toFinset
  let d (s : ℝ) (v : FinPlace K) : ℂ :=
    ite v.q.Prime (b v) 0 * v.q ^ (-s : ℂ) - ite v.q.Prime (a v) 0 * v.q ^ (-s : ℂ)
  have h_nonneg (s : ℝ) (v : FinPlace K) (hv : v ∉ S) : 0 ≤ (d s v).re := by
    have h_real : (v.q : ℂ) ^ (-s : ℂ) = ((v.q : ℝ) ^ (-s) : ℝ) := by simp [ofReal_cpow]
    have h_coeff_nonneg : 0 ≤ (ite v.q.Prime (b v) 0).re - (ite v.q.Prime (a v) 0).re := by
      by_cases hq : v.q.Prime <;> simp_all [S]
    simp only [d, h_real, ← sub_mul, re_mul_ofReal, sub_re]
    exact mul_nonneg h_coeff_nonneg (by positivity)
  have h_bound : ∀ᶠ s : ℝ in 𝓝[>] 1,
      ∑ v ∈ S, (d s v).re + (l'.re - l.re) * (s - 1).log ≤ ‖y s - x s‖ := by
    filter_upwards [hx_sum, hy_sum] with s has hbs
    calc
      _ ≤ (y s - l' * (s - 1).log - (x s - l * (s - 1).log)).re + (l'.re - l.re) * (s - 1).log := by
        grw [sum_le_hasSum S (h_nonneg s) (hasSum_re (hbs.sub has))]
      _ = (y s - x s).re := by grind [sub_re, re_mul_ofReal]
      _ ≤ ‖y s - x s‖ := re_le_norm _
  have h_cont : ContinuousAt (fun s ↦ ∑ v ∈ S, (d s v).re) 1 := by fun_prop (disch := simp)
  have h_log : Tendsto (fun s : ℝ ↦ (s - 1).log) (𝓝[>] 1) atBot :=
    tendsto_log_nhdsGT_zero.comp (by simp [Tendsto, map_subRight_nhdsGT])
  -- As `re l' < re l`, the left side of `h_bound` tends to `+∞`, but the right side is bounded.
  have h_lhs_top : Tendsto (fun s : ℝ ↦ ∑ v ∈ S, (d s v).re + (l'.re - l.re) * (s - 1).log)
      (𝓝[>] 1) atTop :=
    h_cont.continuousWithinAt.tendsto.add_atTop (h_log.const_mul_atBot_of_neg (sub_neg.mpr h_lt))
  have h_rhs_bdd : IsBoundedUnder (· ≤ ·) (𝓝[>] 1) fun s : ℝ ↦ ‖y s - x s‖ :=
    (hy_bdd.sub hx_bdd).isBoundedUnder_le
  exact not_isBoundedUnder_of_tendsto_atTop h_lhs_top (h_rhs_bdd.mono_le h_bound)

/-- For `c ∈ ℂ` the constant family `v ↦ c` has density `c` over the primes of degree one of `K`, in
the sense of `New.HasPrimeDensity`. -/
lemma hasPrimeDensity_const (c : ℂ) : HasPrimeDensity (fun _ : FinPlace K ↦ c) c := by
  -- For `s > 1` the Euler product with coefficients `1` is `ζ_K(s)`: group the ideals by norm.
  have h_zeta (s : ℝ) (hs : 1 < s) : dedekindZeta K s = eulerProd (fun _ : FinPlace K ↦ 1) s := by
    have h_sum := (hasSum_eulerProd (K := K) 1 (fun I ↦ by simp) hs).tsum_fiberwise absNorm
    -- For each `n`: the term of `ζ_K` at `n` is the sum over the ideals of norm `n`.
    refine (h_sum.congr_fun fun n ↦ ?_).tsum_eq
    have h_fiber (I : absNorm ⁻¹' {n}) :
        (1 : Ideal (𝓞 K) →* ℂ) I.val * ((absNorm I.val : ℕ) : ℂ) ^ (-s : ℂ) =
          (n : ℂ) ^ (-s : ℂ) := by
      rw [I.property, MonoidHom.one_apply, one_mul]
    -- The `Nat.card` ideals of norm `n` each give `n ^ (-s)`; for `n = 0` both sides are `0`.
    rw [tsum_congr h_fiber, tsum_const, nsmul_eq_mul]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [zero_cpow (neg_ne_zero.mpr (ofReal_ne_zero.mpr (zero_lt_one.trans hs).ne'))]
    · simp [LSeries.term_of_ne_zero hn, cpow_neg, div_eq_mul_inv,
        Set.preimage, Set.coe_ofPred]
  -- The simple pole of `ζ_K` at `s = 1` gives the constant family `1` mean `1`; scale by `c`.
  have h_one : HasPrimeDensity (fun _ : FinPlace K ↦ 1) 1 := by
    refine hasPrimeDensity_of_tendsto (fun _ ↦ by simp)
      (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
      (tendsto_nhdsWithin_congr (fun s hs ↦ ?_) (tendsto_sub_one_mul_dedekindZeta_nhdsGT K))
    rw [cpow_one, h_zeta s hs]
  simpa using HasPrimeDensity.sum (ι := Unit) (fun _ ↦ c) fun _ ↦ h_one

/-- Let `L/K` be an extension of number fields and `c ∈ ℂ`. Consider the family that sends `v` to
`c` times the number of places `w` of `L` above `v` whose residue field has the same cardinality
`q_w = q_v`, that is, those of relative residue degree one. This family has density `c` over the
primes of degree one of `K`: the sum of its values times `q_v ^ (-s)` over the `v` of prime norm is
`c * log (1 / (s - 1))` plus a term bounded as `s ↓ 1`. -/
lemma hasPrimeDensity_card_degree_one (L : Type*) [Field L] [NumberField L] [Algebra K L] (c : ℂ) :
    HasPrimeDensity (fun v : FinPlace K ↦ c * {w : FinPlace L | w.below K = v ∧ w.q = v.q}.ncard)
      c := by
  -- The constant family `c` on the primes of `L` has mean `c`; group its series by the prime of
  -- `K` below.
  obtain ⟨x, hx, h_sum⟩ : HasPrimeDensity (fun _ : FinPlace L ↦ c) c := hasPrimeDensity_const c
  refine ⟨x, hx, h_sum.mono fun s hs ↦ ?_⟩
  -- It remains to compare, for each `v`, the term of `v` with the sum over the primes above `v`.
  have h_fiber (v : FinPlace K) :
      ite v.q.Prime (c * {w : FinPlace L | w.below K = v ∧ w.q = v.q}.ncard) 0 * v.q ^ (-s : ℂ) =
        ∑' w : (fun w : FinPlace L ↦ w.below K) ⁻¹' {v},
          ite (w : FinPlace L).q.Prime c 0 * (w : FinPlace L).q ^ (-s : ℂ) := by
    set S : Set (FinPlace L) := {w : FinPlace L | w.below K = v ∧ w.q = v.q}
    have hS : S ⊆ (fun w : FinPlace L ↦ w.below K) ⁻¹' {v} := fun _ ⟨h_below, _⟩ ↦ h_below
    -- A prime `w` above `v` of prime norm lies in `S`, because `w.q` is a power of `v.q`.
    have h_prime (w : FinPlace L) (hw : w.below K = v) (hq : w.q.Prime) : w ∈ S := by
      subst hw
      obtain ⟨h_q_eq, -⟩ :=
        hq.pow_eq_iff.mp ((Ideal.under (𝓞 K) w.asIdeal).absNorm_pow_inertiaDeg w.asIdeal)
      exact ⟨rfl, h_q_eq.symm⟩
    -- On `S` every term is the same, since `w.q = v.q` there.
    have h_term (w : S) : ite (w : FinPlace L).q.Prime c 0 * ((w : FinPlace L).q : ℂ) ^ (-s : ℂ) =
        ite v.q.Prime c 0 * (v.q : ℂ) ^ (-s : ℂ) := by
      obtain ⟨w, -, hw_q⟩ := w
      rw [hw_q]
    -- Only the `w ∈ S` contribute to the sum over the primes above `v`.
    have h_support : Function.support (fun w : (fun w : FinPlace L ↦ w.below K) ⁻¹' {v} ↦
        ite (w : FinPlace L).q.Prime c 0 * ((w : FinPlace L).q : ℂ) ^ (-s : ℂ)) ⊆
          Set.range (Set.inclusion hS) := fun w hw ↦
      have hq : (w : FinPlace L).q.Prime := of_not_not fun hq ↦ by simp [hq] at hw
      ⟨⟨w, h_prime w w.property hq⟩, rfl⟩
    calc ite v.q.Prime (c * S.ncard) 0 * (v.q : ℂ) ^ (-s : ℂ)
        = S.ncard • (ite v.q.Prime c 0 * (v.q : ℂ) ^ (-s : ℂ)) := by
          by_cases hq : v.q.Prime <;> simp [hq, mul_left_comm, mul_assoc]
      _ = ∑' w : S, ite (w : FinPlace L).q.Prime c 0 * ((w : FinPlace L).q : ℂ) ^ (-s : ℂ) := by
          rw [tsum_congr h_term, tsum_const, Nat.card_coe_set_eq]
      _ = _ := (Set.inclusion_injective hS).tsum_eq h_support
  exact (hs.tsum_fiberwise fun w : FinPlace L ↦ w.below K).congr_fun h_fiber

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeL.IdelicThetaSum
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Continuous end GRHReadable.Continuous
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Idelic theta sums over principal ideles as Riemann sums

This file proves the lattice-sum estimate behind the continuation of Hecke `L`-functions to
`s = 1`. Ideles are pairs of a unit of the Minkowski space `mixedSpace K` and a finite idele. The
file defines the principal ideles, the module of an idele, an adelic tent and its theta sum over
the principal ideles. It writes theta sums as Riemann sums over the image of `K`. It shows that
`thetaSum d (r / 3) b` depends, up to an error, only on the module of `b`.

## Main definitions and results

* `New.ZetaIntegral.principalIdeles`: the image of `Kˣ` in the idele group;
  `New.ZetaIntegral.ideleModule` is the module of an idele.
* `New.ZetaIntegral.adelicTent r d`: a tent of height and radius `r` at `1` times the indicator of
  `d * (x - 1) ∈ Ô`.
* `New.ZetaIntegral.thetaSum d r b`: the sum of the tent over the coset of `b` modulo the
  principal ideles. `New.ZetaIntegral.exists_abs_sub_thetaSum_le_mul_rpow`: `thetaSum d (r / 3) b`
  depends only on the module `l` of `b`, up to an error: for each `l > 0` some `i` has
  `|i - thetaSum d (r / 3) b| ≤ C * l ^ δ * thetaSum d r b` for all `b` of module `l`.

Notions from other files:
* `New.finIdeleAbs`: The module |x| of a finite idele x: the adelic absolute value of the idele with
  finite part x and component 1 at infinity.
* `New.Ô`: The subring Ô of finite adeles of K that are integral at every finite place.

## Relation to the literature

Known; see `Lib.ClassField.HeckeL.ContinuationAtOne` for sources.
-/

noncomputable section

section IdelicThetaSum

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Metric _root_.NumberField.mixedEmbedding _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.ENNReal _root_.Module _root_.Algebra _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.MeasureTheory.AddSubgroup _root_.ContinuousLinearMap _root_.MeasureTheory.Measure.ContinuousLinearMap _root_.Units _root_.NumberField.Units _root_.GRHReadable.Continuous _root_.Continuous _root_.Real

/-- Lowering a tent changes it little. Let `0 < r` and `0 < ε`, and let `D'` be within `ε * r / 3`
of `D`. Then the tent of height `(r - ε * r) / 3` at distance `D'` is within `ε * max (r - D) 0` of
the tent of height `r / 3` at distance `D`. -/
lemma abs_max_sub_max_le_mul_max {r ε D D' : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hD : |D' - D| ≤ ε * r / 3) :
    |max ((r - ε * r) / 3 - D') 0 - max (r / 3 - D) 0| ≤ ε * max (r - D) 0 := by
  obtain ⟨hD_lower, hD_upper⟩ := abs_le.mp hD
  have h_εr : 0 < ε * r := mul_pos hε hr
  rcases le_or_gt (r / 3) D with hD_ge | hD_lt
  · -- Both tents vanish.
    have h_max_low : max ((r - ε * r) / 3 - D') 0 = 0 := max_eq_right (by linarith)
    have h_max_mid : max (r / 3 - D) 0 = 0 := max_eq_right (by linarith)
    rw [h_max_low, h_max_mid, sub_zero, abs_zero]
    positivity
  · -- The tent loses at most `2 * ε * r / 3`, while `r - D > 2 * r / 3`.
    have h_max_mid : max (r / 3 - D) 0 = r / 3 - D := max_eq_left (by linarith)
    have h_max_top : max (r - D) 0 = r - D := max_eq_left (by linarith)
    have h_ε_le : ε * (2 * r / 3) ≤ ε * (r - D) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    have h_low_le : max ((r - ε * r) / 3 - D') 0 ≤ r / 3 - D := max_le (by linarith) (by linarith)
    rw [h_max_mid, h_max_top, abs_le]
    exact ⟨by linarith [le_max_left ((r - ε * r) / 3 - D') 0], by linarith⟩

end IdelicThetaSum

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.GeometricPoints
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsAbelianSchemeObjOverSchemePullback _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Geometric points, specialisation, separating products and integral abelian varieties

Let `k` be an algebraically closed field. For schemes and morphisms locally of finite type, points
with values in `k` detect nonempty locally closed sets and images of morphisms, and this is used to
spread properties over commutative group schemes.
Smooth morphisms are shown to be geometrically reduced, and abelian schemes over `k` are shown to be
integral. The file also records that flat morphisms are injective on stalks. Finally it gives
criteria for families of complex points to be separating over a stalk of the base and on a product
of flat schemes.

## Main definitions and results

* `New.exists_section_mem`, `New.exists_point_mem`: a nonempty locally closed set in a scheme
  locally of finite type over `k` contains a `k`-point.
* `New.IsDenseFamily.of_fibres`: if the complex points `η i` are dense in `S` and `A` is smooth over
  `S`, a family containing every complex point of `A` over the `η i` is dense in `A`.
* `New.AddObj.property_of_isOpenImmersion`: take a commutative group scheme (`New.AddObj`) locally
  of finite type over `k`. A property induced by a property of ring maps spreads from a nonempty
  open part to the whole scheme, by translation.
* `New.AddObj.smoothOfRelativeDimension_of_fibres`: the relative dimension of an abelian scheme can
  be read off the fibres through a dense family of points.
* `New.isSeparatingFamily_stalk`: for `A` and `S` reduced and dense points of `A` with finitely many
  images in `S`, the lifts of those that factor through a stalk of `S` separate the base change of
  `A` to that stalk.
* `New.IsSeparatingFamily.prod`: separating points of `B`, paired with dense points of the fibres of
  `A` over their images in `S`, separate `A ×_S B`, for `A`, `B` flat and locally of finite type,
  `A` reduced, and `S` reduced, locally noetherian, with finitely many dense complex points.

Notions from other files:
* `New.IsDenseFamily`: the images of a family of complex points are dense.
* `New.IsSeparatingFamily`: the family is dense and the scheme is reduced.
* `New.IsAbelianScheme`: a smooth proper commutative group scheme on which multiplication by every
  `m ≠ 0` is surjective.
* `New.translation`: translation x ↦ x + z by a section z of a commutative group scheme.

## Relation to the literature

Known; see `Lib.Shimura.AbelianScheme.IsogenyFlatness` for sources.
-/

/-! ## Points over algebraically closed fields -/

section GeometricPoints

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry.Scheme _root_.CategoryTheory.Over _root_.CategoryTheory.Limits.pullback _root_.Pullback _root_.AlgebraicGeometry.Scheme.Pullback _root_.GRHReadable.Set _root_.Set

namespace New

/-- Let `A` be an abelian scheme over `S` (`New.IsAbelianScheme`) with complex points `y i` over
`η i` whose images are dense in `A`. If `g` is the only possible relative dimension of each fibre
over `η i`, then `A` is smooth of relative dimension `g` over `S`. -/
lemma AddObj.smoothOfRelativeDimension_of_fibres {S : Scheme} {κ : Type} {g : ℕ} {A : Over S}
    [IsAbelianScheme A] {η : κ → (Spec (.of ℂ) ⟶ S)} {y : ∀ i : κ, Over.mk (η i) ⟶ A}
    (hy : IsDenseFamily fun i : κ ↦ (y i).left)
    (h_dim : ∀ (i : κ) (n : ℕ), SmoothOfRelativeDimension n (snd A.hom (η i)) → n = g) :
    SmoothOfRelativeDimension g A.hom := by
  -- Around each `x` there is an affine chart `V`, standard smooth of some relative dimension `n`.
  -- It contains some `y i`, so it gives a nonempty open part of the fibre over `η i` that has
  -- dimension `n`; by `property_of_isOpenImmersion` the whole fibre has dimension `n`, and `n = g`
  -- by `h_dim`.
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hU, V, hV, hxV, hVU, h_std⟩ := Smooth.exists_isStandardSmooth A.hom x
  obtain ⟨n, hn⟩ := exists_isStandardSmoothOfRelativeDimension h_std
  let c : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  obtain ⟨i, hi⟩ : ∃ i : κ, (y i).left c ∈ V := hy.exists_mem_open V.isOpen ⟨x, hxV⟩
  suffices h_fibre : SmoothOfRelativeDimension n (snd A.hom (η i)) by
    obtain rfl : n = g := h_dim i n h_fibre
    exact ⟨U, hU, V, hV, hxV, hVU, hn⟩
  -- Let `j` be the inclusion of the open part of the fibre that lies over `V`.
  let π : Limits.pullback A.hom (η i) ⟶ A.left := fst A.hom (η i)
  let j : Limits.pullback hV.fromSpec π ⟶ Limits.pullback A.hom (η i) := snd hV.fromSpec π
  -- It contains the point `p` of the fibre given by `y i`.
  let p : Spec (.of ℂ) ⟶ Limits.pullback A.hom (η i) := lift (y i).left (𝟙 _) (y i).w
  obtain ⟨p', -⟩ : p c ∈ range j := by
    rwa [range_snd, mem_preimage, ← Hom.comp_apply, show p ≫ π = (y i).left from lift_fst _ _ _,
      hV.range_fromSpec]
  -- `pullbackAddObj` is the group structure on the fibre.
  refine (pullbackAddObj (η i)).property_of_isOpenImmersion (snd A.hom (η i)) j ⟨p'⟩ ?_
  -- This open part of the fibre is the base change of the chart along `η i`.
  have h_square : IsPullback _ (j ≫ snd A.hom (η i)) (hV.fromSpec ≫ A.hom) (η i) :=
    (IsPullback.of_hasPullback hV.fromSpec π).paste_vert (IsPullback.of_hasPullback A.hom (η i))
  exact (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback h_square
    (smoothOfRelativeDimension_fromSpec_comp hU hV hVU hn)

end New

end GeometricPoints

/-!
## Geometric reducedness of smooth morphisms and integral abelian varieties

Two instances. A smooth morphism of schemes is geometrically reduced (locally it is étale over a
polynomial ring, `New.Variety.isReduced_of_algebra_etale`). An abelian scheme over an algebraically
closed field is integral. Here `New.IsAbelianScheme` asks a commutative group scheme to be smooth,
proper and divisible (multiplication by each `m ≠ 0` is onto); divisibility takes the place of the
usual connectedness of the fibres, and the second instance recovers it.
-/

/-!
## Specialisation to geometric points and flat morphisms on stalks

`New.Variety.AllSpecializeTo S Q` says that every point of `S` specialises to a geometric point with
the property `Q`.
-/

/-!
## Separating families of points over a stalk and on products of flat schemes

A family of complex points of a scheme is separating (`New.IsSeparatingFamily`) if the scheme is
reduced and the points are dense (`New.IsDenseFamily`); regular functions are then determined by
their values there.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.SUnitsAndClassNumber
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Principal ideal powers, S-units and a class number bound

For every ideal `I` of a ring of integers of a number field some power `I ^ n` with `n ≠ 0` is
principal. For ideals of norm greater than 1 the generators can be chosen large at every complex
embedding.

## Main definitions and results

* `New.ThetaTori.exists_pow_eq_span_inv_lt`: for an ideal of norm greater than 1, some power is
  principal with a non-unit generator of arbitrarily large absolute value at every complex
  embedding.
* `New.SUnit.dirichlet_unit_theorem`: for a finite set `S` of finite places of a number field `K`,
  the `S`-units are finitely generated of rank `#S + #(infinite places) - 1`. This follows from
  Mathlib's unit theorem and the finiteness of the class number, in the form
  `New.exists_valuation_eq_exp_mul`. Valuations are multiplicative, with values in `ℤᵐ⁰`, and a
  uniformiser has valuation `exp (-1)`.
* `New.eq_zero_of_forall_norm_lt_one`: an algebraic integer of absolute value below `1` at every
  infinite place is `0`. Here `Φ v`, from an instance of `New.PlaceEmbedding`, is a chosen complex
  embedding that induces the infinite place `v`.
* `New.classNumber_le`: a number field of degree `n` and discriminant `d` has class number at most
  `(2 ^ n * |d|) ^ (n + 1)`.

Minkowski's bound is at most `2 ^ n * |d|` (`New.minkowski_bound_le_two_pow_mul_discr`), so each
class has an integral ideal of norm `k ≤ 2 ^ n * |d|` as a member. Such an ideal is generated by
`k` and one more element, and the proof counts the possible pairs.

* `New.conj_mem_quadInt`: for a prime `d ≡ 7` mod `8`, the ring `New.quadInt d`, the image of the
  ring of integers of ℚ(√−d) in ℂ, is stable under complex conjugation.

## Relation to the literature

Dirichlet's `S`-unit theorem is deduced from the unit theorem in Mathlib, and the class number bound
is a crude explicit form of the finiteness of the class number, deduced from Minkowski's bound in
Mathlib.
-/

/-! ## Principal powers of ideals of a ring of integers -/

/-! ## Generators of ideal powers large at every complex embedding -/

/-!
## The ring of integers of an imaginary quadratic field in ℂ

The ring `New.quadInt d` (the integers of K = ℚ(√−d), inside ℂ) contains
ω = `New.quadGen d` = (1 + i√d)/2 and is stable under complex conjugation; ω + ω̄ = 1. For
membership in `quadInt d`, d is assumed to be a prime ≡ 7 mod 8 (`New.PrimeSevenModEight`).
-/

/-! ## Dirichlet's S-unit theorem -/

namespace New

open _root_.NumberField _root_.IsDedekindDomain _root_.Module _root_.WithZero _root_.Algebra _root_.Units _root_.NumberField.Units _root_.GRHReadable.Subgroup _root_.Subgroup

variable {K : Type*} [Field K] [NumberField K] {S : Set (FinPlace K)}

/-- Let `S` be a finite set of finite places of `K`. There is `n ≠ 0` such that for every family of
integers `e v`, `v ∈ S`, some `S`-unit has valuation `exp (n * e v)` at each `v ∈ S`. -/
lemma exists_valuation_eq_exp_mul (hS : S.Finite) :
    ∃ n ≠ (0 : ℕ), ∀ e : S → ℤ, ∃ x : S.unit K, ∀ v : S,
      (v : FinPlace K).valuation K ((x : Kˣ) : K) = exp (n * e v) := by
  -- Take for `n` the class number. Extend `e` by zero and choose an idele `a` with these
  -- valuations; its `n`-th power has the valuations of an element of `K`, which is an `S`-unit.
  refine ⟨classNumber K, classNumber_ne_zero K, fun e ↦ ?_⟩
  let e₀ : FinPlace K → ℤ := Subtype.val.extend e 0
  have h_supp : e₀.support ⊆ S := Function.support_extend_zero_subset.trans (by simp)
  obtain ⟨a, ha⟩ := exists_idele_eq_uniformizer_zpow e₀ (hS.subset h_supp)
  obtain ⟨x, hx⟩ : ∃ x : Kˣ, ∀ w ∉ (∅ : Set (FinPlace K)),
      w.valuation K x.val = Valued.v ((a ^ classNumber K).val w) :=
    exists_valuation_eq_of_mem_sup (pow_classNumber_mem_principal_sup a)
  have h_val (w : FinPlace K) : w.valuation K x.val = exp (classNumber K * e₀ w) := by
    simp [hx w (Set.notMem_empty w), ha, ← exp_nsmul, ← exp_zsmul]
  have hx_unit : x ∈ S.unit K := fun w hw ↦ by simp [h_val, e₀, Function.extend_apply', hw]
  exact ⟨⟨x, hx_unit⟩, by simp [h_val, e₀]⟩

/-- Dirichlet's `S`-unit theorem: for a finite set `S` of finite places (nonzero primes of `𝓞 K`),
the group of `S`-units is finitely generated, and its rank plus one is `#S` plus the number of
infinite places. -/
lemma SUnit.dirichlet_unit_theorem (hS : S.Finite) :
    Module.Finite ℤ (Additive (S.unit K)) ∧
    finrank ℤ (Additive (S.unit K)) + 1 = S.ncard + Fintype.card (InfinitePlace K) := by
  -- The valuations at `S` map the `S`-units to `ℤ^S`. The kernel is the unit group of `𝓞 K`, and
  -- the image has full rank by the finiteness of the class number.
  have : Fintype S := hS.fintype
  -- `g` sends an `S`-unit to the logarithms of its valuations at the places in `S`.
  let g : Additive (S.unit K) →ₗ[ℤ] S → ℤ := AddMonoidHom.toIntLinearMap <| .mk'
    (fun x v ↦ log ((v : FinPlace K).valuation K ((x.toMul : Kˣ) : K)))
    fun x y ↦ by ext; simp [log_mul]
  -- The kernel is the group of `∅`-units, since an `S`-unit has valuation `1` outside `S`.
  have h_ker :
      ((∅ : Set (FinPlace K)).unit K).subgroupOf (S.unit K) = g.ker.toAddSubgroup.toSubgroup' := by
    ext x
    have h_outside : x.1 ∈ Set.unit ∅ K ↔ ∀ v ∈ S, v.valuation K x.1 = 1 :=
      ⟨fun hx v _ ↦ hx v (Set.notMem_empty v), fun hx v _ ↦ (em (v ∈ S)).elim (hx v) (x.2 v)⟩
    simpa [funext_iff, g, ← exp_inj (M := ℤ), mem_subgroupOf] using h_outside
  let kerEquivEmpty : g.ker.toAddSubgroup.toSubgroup' ≃* (∅ : Set (FinPlace K)).unit K :=
    (MulEquiv.subgroupCongr h_ker.symm).trans
      (subgroupOfEquivOfLe fun x hx v _ ↦ hx v (Set.notMem_empty v))
  -- The `∅`-integers are `𝓞 K`, so the `∅`-units and hence the kernel form the unit group of `𝓞 K`.
  let integerEquiv : (∅ : Set (FinPlace K)).integer K ≃ₐ[𝓞 K] 𝓞 K :=
    (Subalgebra.equivOfEq _ _ (integer_empty (𝓞 K) K)).trans
      (botEquivOfInjective Subtype.val_injective)
  let unitEquiv : (∅ : Set (FinPlace K)).unit K ≃* (𝓞 K)ˣ :=
    (Set.unitEquivUnitsInteger ∅ K).trans (mapEquiv integerEquiv.toMulEquiv)
  let e : g.ker ≃ₗ[ℤ] Additive (𝓞 K)ˣ :=
    (kerEquivEmpty.trans unitEquiv).toAdditive.toIntLinearEquiv
  -- The group is an extension of a subgroup of `ℤ^S` by the finitely generated unit group.
  have h_finite : Module.Finite ℤ (Additive (S.unit K)) :=
    (isNoetherian_of_range_eq_ker (g.ker.subtype ∘ₗ e.symm.toLinearMap) g (by simp)).finite
  have h_range : finrank ℤ g.range = finrank ℤ (S → ℤ) := by
    refine g.range.finrank_le.eq_of_not_lt fun h_lt ↦ ?_
    -- Otherwise some `z` has no nonzero multiple in the image; but `c • z` is the image of an
    -- `S`-unit.
    obtain ⟨z, hz⟩ := g.range.exists_of_finrank_lt h_lt
    obtain ⟨c, hc, h_exists⟩ := exists_valuation_eq_exp_mul hS
    obtain ⟨x, hx⟩ := h_exists z
    have hx_image : g (.ofMul x) = (c : ℤ) • z := funext fun v ↦ by simp [g, hx v]
    exact hz c (mod_cast hc) ⟨.ofMul x, hx_image⟩
  -- Rank–nullity and Dirichlet's unit theorem.
  have h_rank_nullity :
      finrank ℤ (Additive (S.unit K)) = finrank ℤ g.range + finrank ℤ g.ker := by
    rw [← g.ker.finrank_quotient_add_finrank, g.quotKerEquivRange.finrank_eq]
  have h_card : finrank ℤ (S → ℤ) = S.ncard := by simp
  refine ⟨h_finite, ?_⟩
  rw [h_rank_nullity, h_range, h_card, e.finrank_eq, finrank_eq, rank, add_assoc,
    Nat.sub_add_cancel Fintype.card_pos]

end New

/-! ## Nonzero algebraic integers are large at some infinite place -/

/-! ## A crude upper bound for the class number -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Green.HallAlgebra
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.StableSubspace end GRHReadable.New.StableSubspace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hall algebra of class functions: induction product, Mackey formula, Frobenius reciprocity

`New.Hall k` is the space of complex-valued functions on similarity classes of square matrices of
all sizes over a field `k`. For finite `k` it is a commutative ℂ-algebra in which the constant
function `New.Hall.constOne` is invertible. From here on `k` is finite. Let δ denote the block
average `New.Hall.blockAverage` over block triangular matrices. Then δ is multiplicative (Mackey's
formula) and adjoint to the induction product. This yields the adjoint `New.Hall.skew` of
multiplication, a derivation for cuspidal functions, and Frobenius reciprocity along parabolic
subgroups.

## Main definitions and results

* `New.Hall k`: complex-valued functions on `New.SimClass k`. The product is
  `(f * h) g = ∑ W, f (g | W) * h (g | V / W)` over stable `W` (a `finsum`), and `1` is the
  indicator of size `0`. The constant function with value `1` is `New.Hall.constOne`.
* `New.Hall.blockAverage`, `New.Hall.IsCuspidal`: the average over block triangular maps;
  cuspidality.
* `New.Hall.blockAverage_mul`: Mackey's formula, `δ(F * H) = δF * δH`, by a bijection between the
  stable subspaces of the block maps and triples (pair of stable subspaces, map, shear).
* `New.Hall.rankInner_mul_eq_rankInner_skew`: for `f` supported in dimension `d`,
  `New.Hall.skew d f` is adjoint to multiplication by `f`.
* `New.Hall.skew_mul`: for cuspidal `c` and `d ≠ 0`, `New.Hall.skew d c` is a derivation. It follows
  from Mackey's formula `New.Hall.blockAverage_mul` and the degree-zero case
  `New.Hall.rankInner_mul_of_isCuspidal`.
* `New.classInner_evalGL_prod`: the inner product `New.classInner` of a product with a class
  function `Y` is a mean over the group `New.parabolic b` of matrices that are block upper
  triangular for the levels `b : n → ι`; `New.blockHom b a` is the diagonal block of level `a`.

Notions from other files:
* `New.finMean`: the average of a complex function `f` on a finite set `G`: the sum of its values
  divided by the cardinality of `G`.
* `New.classInner f h`: the average over a finite group of `conj (f g) * h g`.

## Relation to the literature

Known; see `Lib.LocalGL.Green.TauFunctions` and `Lib.LocalGL.Green.CuspidalFunctions` for sources.
-/

noncomputable section

namespace New

/-!
## Similarity classes of matrices and the induction product

* `New.SimClass k`: similarity classes of square matrices of any size, invertible or not.
  `New.simClassOf g` is the class of an endomorphism `g`, and `New.SimClass.dim` and
  `New.SimClass.charpoly` give its size and characteristic polynomial. The size does not depend on
  the representative (`New.SimClass.dim_mk`).
-/

/-!
## The commutative ring of class functions and invertibility of the constant function

* `New.simClassOf_eq_dualMap`: an endomorphism is similar to its transpose; this gives
  commutativity.
-/

section HallAlgebra

open _root_.Module _root_.GRHReadable.New.StableSubspace _root_.Submodule _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.LinearMap _root_.LinearEquiv _root_.Polynomial _root_.BilinForm _root_.LinearMap.BilinForm _root_.Module.AEval' _root_.Quot

section

variable {k V V' : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup V'] [Module k V'] [Module.Finite k V']
  {g : End k V} {g' : End k V'} {f h : Hall k}

/-! ### Similarity classes and stable subspaces -/

/-! ### Values of sums and products -/

variable [Finite k]

attribute [local simp] _root_.GRHReadable.New.Hall.mul_simClassOf
/-- Every endomorphism of a finite-dimensional space over a finite field is similar to its
transpose. -/
lemma simClassOf_eq_dualMap : simClassOf g = simClassOf g.dualMap := by
  classical
  -- By the structure theorem `V` is a product of cyclic modules `k[X] ⧸ (p i ^ n i)`, with `g`
  -- acting as `X`.
  obtain ⟨ι, h_fintype, p, -, n, ⟨e⟩⟩ :=
    equiv_directSum_of_isTorsion (AEval.isTorsion_of_finiteDimensional k V g)
  let E : V ≃ₗ[k] ∀ i, k[X] ⧸ k[X] ∙ p i ^ n i :=
    AEval'.of g ≪≫ₗ (e ≪≫ₗ DFinsupp.linearEquivFunOnFintype).restrictScalars k
  have h_fin : ∀ i, Module.Finite k (k[X] ⧸ k[X] ∙ p i ^ n i) := Finite.pi_iff.mp (.equiv E)
  -- Each factor is identified with its dual by a pairing `L i (x * y)`; summing over the factors
  -- identifies `V` with its dual.
  choose L hL using fun i ↦ exists_nondegenerate_mul_form (k[X] ∙ p i ^ n i)
  let D : V ≃ₗ[k] Dual k V :=
    E ≪≫ₗ piCongrRight (fun i ↦ toDual _ (hL i)) ≪≫ₗ lsum k _ k ≪≫ₗ E.dualMap
  -- Multiplication by `X` is self-adjoint for these pairings, so `D` carries `g` to its transpose.
  refine simClassOf_eq_of_equiv D ?_
  simp [D, toDual, LinearMap.ext_iff, E, ← AEval'.X_smul_of]

open scoped _root_.Classical in
/-- For finite `k`, the induction product makes the class functions a commutative ring. -/
instance instCommRingHall : CommRing (Hall k) := by
  refine' { mul_assoc := _, .. } <;> intros <;> ext _ g
  -- The laws of `0` and distributivity hold term by term; in `1 * a` only `W = ⊥` contributes,
  -- in `a * 1` only `W = ⊤`.
  any_goals solve
    | simp [simClassOf_endOnQuot (g' := g) 1 _ ⟨⊥, _⟩ surjective_id rfl,
        simClassOf_endOnSub (g := g) .id, finsum_eq_sum_of_fintype, injective_id, finrank_zero_iff,
        subsingleton_iff_eq_bot, Subtype.coe_eq_iff, mul_add, sum_add_distrib, add_mul]
  · -- Associativity. Both sides are sums over chains `U ≤ W` of stable subspaces: those of `W`
    -- are those of the whole space below `W`, those of a quotient are those above its kernel.
    have h_sums_sub (W : StableSubspace g) :=
      sum_comap (g := W.endOnSub) W.val.subtype (congrFun rfl)
    have h_sums_quot (W : StableSubspace g) :=
      sum_comap (g' := W.endOnQuot) W.val.mkQ (by aesop)
    simp_all [mul_assoc, sum_comm, sum_filter, finsum_eq_sum_of_fintype, sum_mul, mul_sum]
    -- For `U ≤ W`, the quotient of `W` by `U` is the image of `W` in the quotient by `U`.
    congr!
    apply simClassOf_endOnQuot ((mkQ _).submoduleComap _) ?h_comm _ ?h_surj
    case h_comm => tauto
    case h_surj =>
      rintro ⟨⟨x⟩⟩
      tauto
    simp [submoduleComap, ker_restrict]
    rfl
  · -- Commutativity. Replace `g` by its transpose on the right. Taking annihilators matches the
    -- stable subspaces of `g` and of its transpose, and exchanges restriction and quotient up to
    -- transposition.
    nth_rw 2 [simClassOf_eq_dualMap]
    rw [Hall.mul_simClassOf, Hall.mul_simClassOf, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype]
    refine sum_nbij' (⟨dualAnnihilator ·, by aesop⟩)
      (⟨dualCoannihilator ·, by grind [mem_dualCoannihilator, g.dualMap_apply]⟩) ?_ ?_ ?_ ?_ ?_
    all_goals simp_intro W [Subspace.dualCoannihilator_dualAnnihilator_eq]
    rw [simClassOf_eq_dualMap, mul_comm, simClassOf_eq_dualMap,
      simClassOf_endOnSub W.val.mkQ.dualMap, simClassOf_endOnQuot W.val.subtype.dualMap]
    · -- The transpose of the inclusion of `W` intertwines the transposes.
      aesop
    · exact dualMap_surjective_of_injective (Submodule.injective_subtype _)
    · -- The kernel of the transposed inclusion is the annihilator of `W`.
      aesop
    · -- The transpose of the quotient map intertwines the transposes.
      aesop
    · exact dualMap_injective_of_surjective (mkQ_surjective _)
    · -- The image of the transposed quotient map is the annihilator of `W`.
      aesop (add simp [range_dualMap_mkQ_eq])

/-! ### The constant function 1 is a unit -/

/-- The class functions form a `ℂ`-algebra: scalars act pointwise. -/
instance instAlgebraComplexHall : Algebra ℂ (Hall k) := by
  -- At each class, a scalar comes out of every term of the finite sum defining the product.
  refine Algebra.ofModule ?_ ?_ <;>
    aesop (add simp [mul_sum, finsum_eq_sum_of_fintype]) (add 1% (by ring))

end

end HallAlgebra

end New

namespace New.Hall

/-!
## Block averages, cuspidality and inner products

* `New.Hall.rankInner`, `New.Hall.skew`: the inner product in rank `n`, and the inner product of `F`
  with the block average of `H` in the second class.
* `New.Hall.brauerLift`, `New.Hall.mulMoebius`, `New.Hall.greenCuspidal`: the sum `β_η` of `η` over
  the eigenvalues, and the function `(β_η · μ) * constOne`, where μ = `New.Hall.moebius` is the
  inverse of `New.Hall.constOne`.
-/

section CoproductDefs

open _root_.Module _root_.ComplexConjugate _root_.Ring

variable {k : Type*} [Field k] [Finite k] (n : ℕ) (F H : Hall k)

/-- The inverse μ of the constant function `New.Hall.constOne` for the induction product. -/
abbrev moebius : Hall k := constOne⁻¹ʳ

/-- The pointwise product F·μ, where μ is the inverse, for the parabolic-induction product, of
the constant class function 1. -/
abbrev mulMoebius : Hall k := fun c ↦ F c * moebius c

variable (k) {K : Type*} [Field K] [Algebra k K] (η : K → ℂ)

/-- The class function C_η = (β_η·μ) ∗ 𝟙: the pointwise product of the eigenvalue sum β_η with
the inverse μ of 𝟙, multiplied in the induction product by the constant function 𝟙. -/
def greenCuspidal : Hall k := (brauerLift k η).mulMoebius * constOne

end CoproductDefs

/-! ## Mackey's formula for block averages -/

/-!
## Block averages as adjoint of the induction product

* `New.Hall.rankInner_eq_classInner_simClassOf`, `New.Hall.classInner_evalGL`: inner products over
  the automorphisms of any `V`, or over `GL ι k`, depend only on the dimension.
-/

/-!
## Adjoint of multiplication by a class function

* `New.Hall.skew_of_isCuspidal`: for cuspidal `c` and `d ≠ 0`, `New.Hall.skew d f c` is the scalar
  `New.Hall.rankInner d f c` times the unit.
-/

end New.Hall

/-!
## Frobenius reciprocity along parabolic subgroups

The proof removes the largest level and uses the adjunction
`New.Hall.rankInner_mul_eq_rankInner_skew`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Green.TauFunctions
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Green's characters of GL_n over a finite field: θ_x, τ_P, labels and their degrees

This file studies Green's characters of `GL n k` over a finite field `k` that are attached to
squarefree polynomials. These characters live in `New.Hall k`, the complex-valued functions on
similarity classes of square matrices of all sizes, with parabolic induction as product. A faithful
character `T` of the algebraic closure `K` gives characters `θ_x = New.thetaChar T Q x`. For a label
`c`, they also give the product `Ξ_c = New.labelChar T c` of the `τ_P` over the irreducible factors
`P` of `c`. The file proves the symmetries of `θ_x`. It shows that the `τ_P` are cuspidal and
orthonormal and do not depend on the chosen root.

## Main definitions and results

* `New.faithfulChar`, `New.thetaChar`: a faithful character `T` of the algebraic closure, and the
  power `θ_x` of `T` attached to an element `x` of the subfield with `Q` elements.
* `New.greenTau`, `New.labelChar`: the function `τ_P` of an irreducible `P`, and the product `Ξ_c`
  of the `τ_P` over the irreducible factors of `c`.
* `New.IsLabel`: labels of degree `r`, which are monic squarefree polynomials with nonzero constant
  term.
* `New.charName`: for `T` faithful, the isomorphism χ ↦ x_χ from the multiplicative characters of
  the finite field k onto k^×; its inverse sends a unit a to the restriction of θ_a to k.
* `New.rankInner_greenTau`: the `τ_P` are orthonormal.
* `New.labelChar_degree_bounds`: let `q = |k|`. Let `c` be a label of degree `r`
  (`New.IsLabel r c`), with `r = card n`. Let `Ξ = New.labelChar T c` on `GL n k`. Then the real
  part of `Ξ(1)` is non-negative. Also `Ξ(1) conj Ξ(1) / |GL n k|` is at least
  `(1 - r / q) / q ^ r`.

Notions from other files:
* `New.Hall.greenCuspidal`: The class function C_η = (β_η·μ) ∗ 𝟙: the pointwise product of the
  eigenvalue sum β_η with the inverse μ (`moebius`) of 𝟙 (for any F, `F.mulMoebius` is the pointwise
  product F·μ), multiplied in the induction product by the constant function 𝟙.
* `New.Hall.brauerLift`: The class function β_η sending an endomorphism to the sum of η over the
  roots in K of its characteristic polynomial, counted with multiplicity.
* `New.Hall.evalGL`: For a complex function F on similarity classes and an invertible matrix g in
  `GL n k`, indexed by a finite type n, the value of F at the class of the endomorphism of `n → k`
  given by g.
* `New.Hall.rankInner`: For n and complex functions F, H on similarity classes, the average over
  GL_n(k) of the conjugate of F times H.

## Relation to the literature

Known result: Green's characters of GL_n(F_q) and the parabolic-induction ring. Only cuspidal
characters and their products over squarefree polynomials are treated, named through a fixed
character of the algebraic closure, with cuspidality, orthonormality, independence of the chosen
root and a degree bound. Hall polynomials are not covered. Source: J. A. Green, The characters of
the finite general linear groups, Trans. AMS 80 (1955), Thms 2, 9, 12-14; for the ring on all
matrices, Z. Chen, arXiv 2408.06191, Prop. 3.2.
-/

noncomputable section

namespace New

/-!
## Green's characters of squarefree polynomials and their idempotents

Choices are made with `Classical.epsilon`.
-/

section LabelDefs

open _root_.Polynomial _root_.UniqueFactorizationMonoid _root_.GRHReadable.New.Hall _root_.Real _root_.Function

attribute [local instance low] Fintype.ofFinite

section

variable (k : Type*) [Field k] [Finite k]
  {K : Type*} [Field K] [Algebra k K] (T : MulChar K ℂ)
  {n : Type _} [Fintype n] [DecidableEq n]
  (Q r : ℕ) (P c : k[X]) (χ : MulChar k ℂ)

variable {k}

/-- The character `θ_x = T ^ j` of `K`, where `j = thetaExponent T Q x`. -/
def thetaChar (x : K) : MulChar K ℂ := T ^ thetaExponent T Q x

/-- Green's class function `τ_P`: `(-1) ^ d` times the rank `d` part of `greenCuspidal k θ_x`,
where `d = deg P`, `x = chosenRoot K P` and `θ_x` is formed with `Q = |k| ^ d`. -/
def greenTau : Hall k :=
  (-1 : ℂ) ^ P.natDegree •
    (greenCuspidal k (thetaChar T (Nat.card k ^ P.natDegree) (chosenRoot K P))).rankPart
      P.natDegree

open scoped _root_.Classical in
/-- The multiplicative map c ↦ Ξ_c: the product, by parabolic induction, of τ_P over the monic
irreducible factors P of c with multiplicity; Ξ_0 = 0. -/
def labelChar : k[X] →* Hall k where
  toFun c := if c = 0 then 0 else ((normalizedFactors c).map (greenTau T)).prod
  map_one' := by simp
  map_mul' c d := by
    by_cases hc : c = 0
    · simp [hc]
    by_cases hd : d = 0
    · simp [hd]
    simp [hc, hd, normalizedFactors_mul hc hd]

end

end LabelDefs

/-!
## The characters θ_x and the name x_χ of a character of k^×

Fix a multiplicative character `T : K → ℂ`. For x with x^(Q−1) = 1, `thetaChar T Q x` is the
character θ_x = T^e, where T(x) = exp(2πi/(Q−1))^e.

* `New.thetaChar_apply_pow`: the key symmetry, θ_x(z^m) = (T^a)(x) when T(z) = exp(2πi/N)^a and
  N = (Q − 1)m ≠ 0. It gives `New.thetaChar_mul` (θ_{xy} = θ_x θ_y on (Q−1)-th roots of unity) and
  `New.thetaChar_eq_apply_norm_pow` (the change from Q to Q^r is composition with a norm).
-/

/-!
## Green's functions τ_P: cuspidality, orthonormality, independence of the root

Up to the sign `(-1)^d`, `τ_P` is the part of rank `d = deg P` of `New.Hall.greenCuspidal k θ_x`.
Here `x` is a chosen root of `P` in `K` and `Q = |k|^d`. `rankPart d` keeps rank `d`, and
`rankInner d` is the inner product on `GL_d(k)`.
-/

section GreenTau

open _root_.Polynomial _root_.GRHReadable.New.Hall _root_.IsAlgClosed _root_.FiniteField _root_.LinearMap _root_.GRHReadable.Finset _root_.Finset _root_.minpoly _root_.Multiset _root_.Module _root_.UniqueFactorizationMonoid _root_.ComplexConjugate _root_.AdjoinRoot

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K] {T : MulChar K ℂ} {P : k[X]}

/-- Let `T : K → ℂ` be any multiplicative character of a field `K` over the finite field `k`. For
`P` monic and irreducible over `k`, the label character `labelChar T P` (the parabolic-induction
product of Green's class functions over the monic irreducible factors) is the single function
`τ_P = greenTau T P`. -/
@[simp]
lemma labelChar_eq_greenTau (T : MulChar K ℂ) (hP : Irreducible P) (hP_monic : P.Monic) :
    labelChar T P = greenTau T P := by
  classical
  simp [labelChar, normalizedFactors_irreducible hP, hP_monic.normalize_eq_self, hP.ne_zero]

end GreenTau

/-!
## Lower bound for the degrees of Green's characters

Idea: pair with the indicator function of the identity maps times `moebius`. Each factor
`New.greenTau T P` multiplies the pairing by `(-1) ^ d / (q ^ d - 1)`, with `d = deg P` and
`q = |k|`, by `mulMoebius_greenCuspidal_one_mul`.
-/

section LabelDegree

open _root_.Module _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.New.Hall _root_.Fintype _root_.ComplexOrder _root_.LinearMap _root_.Matrix.GeneralLinearGroup _root_.LinearMap.GeneralLinearGroup

variable {k n : Type*}
  {r : ℕ}
  (K : Type*)
  [Field k]
  [Finite k]
  [Field K]
  [Algebra k K]
  {T : MulChar K ℂ}
  [Fintype n]
  {c : Polynomial k}

omit [Finite k] in
/-- Induction on labels: start from `1` and multiply by monic irreducible polynomials other than
`X`. -/
@[elab_as_elim]
lemma IsLabel.induction_irreducible_mul [IsAlgClosed K] {p : ℕ → Polynomial k → Prop}
    (hc : IsLabel r c) (h_one : p 0 1)
    (h_step : ∀ (P : Polynomial k) (r : ℕ) (c : Polynomial k) (ξ : K), P.Monic → Irreducible P →
      P.coeff 0 ≠ 0 → P.aeval ξ = 0 → p r c →
      p (P.natDegree + r) (P * c)) :
    p r c := by
  -- Strong induction on the degree: split off a monic irreducible factor.
  induction r using Nat.strongRec generalizing c with
  | ind r ih =>
    obtain ⟨h_monic, h_sqfree, rfl, h_coeff⟩ := hc
    by_cases h_unit : IsUnit c
    · simpa [h_monic.isUnit_iff.1 h_unit] using h_one
    obtain ⟨P, hP_monic, hP_irred, c, rfl⟩ := c.exists_monic_irreducible_factor h_unit
    obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_aeval_eq_zero K P hP_irred.degree_pos.ne'
    have hc_monic : c.Monic := hP_monic.of_mul_monic_left h_monic
    rw [Polynomial.mul_coeff_zero, mul_ne_zero_iff] at h_coeff
    rw [hP_monic.natDegree_mul hc_monic] at ih ⊢
    exact h_step P _ c ξ hP_monic hP_irred h_coeff.left hξ
      (ih _ (Nat.lt_add_of_pos_left hP_irred.natDegree_pos)
        ⟨hc_monic, h_sqfree.of_mul_right, rfl, h_coeff.right⟩)

end LabelDegree

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.Charts
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isLocalGalois_padic _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.OC end GRHReadable.New.OC
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.OC end GRHReadable.New.Period.OC
namespace GRHReadable.New.Period.Witt end GRHReadable.New.Period.Witt
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Power series charts Λ⟦z⟧ in A_inf: Weierstrass division and fixed elements

A chart `c` presents a power series ring `S = Λ⟦z⟧` inside `New.Period.Ainf` (A_inf), the Witt
vectors of the tilt `New.Period.OFlat` of the integers of `ℂ_p`. Here `Λ` is the ring of Witt
vectors of the field with `p ^ f` elements, and `z = [ϖ^♭]` is the Teichmüller lift of the chart's
element `ϖ^♭ = c.varpiFlat` of the tilt (`c.seriesMap_X`). The chart sends `X ^ e * A + p`, where
`A` is the unit series `c.unitSeries`, to a generator `E` of the kernel of Fontaine's map `θ`
(`New.Period.theta`). ξ = `New.Period.xi` also generates the kernel of `θ`. `New.Gp p` = G_p, the
absolute Galois group of `ℚ_p`, acts on A_inf; the class `ThePrime p` fixes the prime `p`
throughout. The maps `θ ∘ φ^{-n}` show that elements of the tilt fixed by the Galois elements fixing
`S` are approximated from `S`. `S`-linear maps of A_inf extend to B^+ = `BPlus` = A_max[1/p], where
A_max = `Amax` has image `amaxImage` in B^+.

This file constructs charts and their ring `S`, and gives A_inf a topological basis over `S`. It
proves that Frobenius preserves `S` and proves Weierstrass division by `φ^n E`. It studies the maps
`θ ∘ φ^{-n}` and proves the approximation theorem for fixed elements of the tilt. The extension of
`S`-linear maps to B^+ is treated in `Lib.PadicHodge.Kisin.Bicommutant`.

## Main definitions and results

* `New.Lift.Chart.φ`: Frobenius preserves `S`. `New.Lift.Chart.weierstrass_division`: division by
  `φ^n E`.
* `New.Lift.thetaPhiInv`: the map `θ ∘ φ^{-n}` to the integers of `ℂ_p`. Modulo `p` it is the `n`-th
  component of the reduction modulo `p` (`New.Lift.mk_thetaPhiInv_eq_coeff`), and its kernel is
  generated by `φ^n E` (`New.Lift.frobE_dvd_iff`).
* `New.Lift.Chart.eventually_exists_coeff_eq_of_fixed`: the approximation theorem, from Ax's theorem
  (`New.Period.ax_mem_closure_fixedField`) and `New.Lift.Chart.mem_of_fixed_thetaPhiInvS`.

Notions from other files:
* `New.Lift.AdicBasis`: A topological basis of `M` over `S` for the `I`-adic topology: vectors `b i`
  whose finite combinations are dense, with linear forms `coord i` on `M` that read off the
  coefficients of a finite combination.
* `New.Period.FrobGal`: The monoid ℕ × G_p; the pair (n, g) acts on A_inf as φ^n g.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Lift

/-!
## Charts, Frobenius and Weierstrass division

* `New.Lift.Chart.dvd_smul_sub_of_fixesLambda`, `New.Lift.Chart.smul_theta_of_fixesThetaZ`: the
  Galois action on `S` is controlled by the action on `Λ` and on `z`.
-/

/-!
## The maps θφ^{-n} and approximation of fixed elements

An element of the tilt is a sequence of components `PreTilt.coeff n` in the integers of `ℂ_p` modulo
`p`, each the `p`-th power of the next; `constantCoeff` is reduction of Witt vectors modulo `p`.

* `New.Lift.thetaPhiInv`: the map θ ∘ φ^{-n}; modulo `p` it reads off the `n`-th component
  (`New.Lift.mk_thetaPhiInv_eq_coeff`), and its kernel is generated by φ^n E
  (`New.Lift.frobE_dvd_iff`).
* `New.Lift.Chart.mem_of_fixed_thetaPhiInvS`: Galois theory for the values of these maps on `S`,
  which are algebraic over `ℚ_p`.
* `New.Lift.Chart.eventually_exists_coeff_eq_of_fixed`: an element of the tilt fixed by the
  Galois elements that fix `S` has each component approximated by values on `S`.
-/

section ChartFixedPoints

open _root_.GRHReadable.New.Period _root_.GRHReadable.Ideal _root_.Ideal _root_.WittVector _root_.RingEquiv _root_.PreTilt _root_.GRHReadable.Set _root_.Set _root_.NeZero _root_.GRHReadable.New.OC _root_.GRHReadable.New.Period.OC _root_.Witt _root_.GRHReadable.New.Period.Witt _root_.Algebra _root_.Ideal.Algebra _root_.RingHom _root_.Algebra.RingHom _root_.nonZeroDivisors

variable {p : ℕ} [ThePrime p] (c : Chart) (n : ℕ)

namespace Chart

/-- For a chart and n ≥ 0, the Z_p-algebra homomorphism S → C_p given by restricting θ ∘ φ^{−n} to
the ring S of the chart. -/
abbrev thetaPhiInvS : c.S →ₐ[ℤ_[p]] ℂ_[p] := toPadicIntAlgHom ((thetaPhiInv n).comp c.S.val)

/-- Let K be a Q_p-subalgebra of C_p and y in Q̄_p. If every g in G_p fixing all those
θφ^{−n}(s), n ≥ 0, s in S, that lie in K also fixes y, then y lies in K. -/
lemma mem_of_fixed_thetaPhiInvS {K : Subalgebra ℚ_[p] ℂ_[p]} {y : PadicAlgCl p}
    (h : ∀ g : Gp p, (∀ n : ℕ, ∀ x ∈ (c.thetaPhiInvS n).range, x ∈ K → g • x = x) → g y = y) :
    ↑y ∈ K := by
  -- By Galois theory it suffices that every `g` fixing the algebraic elements of `K` fixes `y`;
  -- such a `g` fixes each `x ∈ K` in the range of `c.thetaPhiInvS n`, because `x` is algebraic.
  let L : IntermediateField ℚ_[p] (PadicAlgCl p) :=
    subalgebraEquivIntermediateField (K.comap (algHom ℚ_[p] (PadicAlgCl p) ℂ_[p]))
  suffices hy : y ∈ IntermediateField.fixedField L.fixingSubgroup from
    (InfiniteGalois.fixedField_fixingSubgroup L).le hy
  intro g
  refine h g fun n x hx hxK ↦ ?_
  -- The range of `c.thetaPhiInvS n` is finite over `ℤ_[p]`: dividing by `c.frobE n`, which is
  -- killed, leaves a polynomial in `c.z` of degree less than `p ^ n * c.e` over the finite
  -- `WittFq c.f`.
  let poly : (Fin (p ^ n * c.e) → WittFq c.f) →ₗ[WittFq c.f] c.S :=
    Fintype.linearCombination _ fun i ↦ c.z ^ i.val
  have h_rem (t : c.S) :
      ∃ w : Fin (p ^ n * c.e) → WittFq c.f, c.thetaPhiInvS n (poly w) = c.thetaPhiInvS n t := by
    obtain ⟨w, hw⟩ : ∃ w : Fin (p ^ n * c.e) → WittFq c.f,
        c.frobE n ∣ t - ∑ i : Fin (p ^ n * c.e), w i • c.z ^ i.val :=
      c.exists_dvd_sub_sum_z_pow n rfl t
    have h_ker : thetaPhiInv n (t.val - (poly w).val) = 0 :=
      frobE_dvd_iff.mp (c.dvd_iff_coe_dvd.mp hw)
    have h_eq : thetaPhiInv n t.val = thetaPhiInv n (poly w).val := (sub_mem_ker_iff _).mp h_ker
    exact ⟨w, congrArg (fun z : OC ↦ (z : ℂ_[p])) h_eq.symm⟩
  have h_fg : (c.thetaPhiInvS n).range.toSubmodule.FG :=
    (Submodule.fg_range ((c.thetaPhiInvS n).toLinearMap ∘ₗ poly.restrictScalars ℤ_[p])).of_le
      (forall_mem_range.mpr h_rem)
  obtain ⟨x', rfl⟩ : x ∈ (algebraMap (PadicAlgCl p) ℂ_[p]).range :=
    Variety.IsAbsIntegrallyClosed.mem_range_of_isIntegralElem
      (IsIntegral.of_mem_of_fg _ h_fg _ hx).tower_top
  -- `g` fixes `x'`, which lies in the field of `K`.
  have h_fix : (g : Gp p) x' = x' := g.property ⟨x', hxK⟩
  exact (smul_coe_Cp (g := (g : Gp p)) x').trans (congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) h_fix)

end Chart

end ChartFixedPoints

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.Bicommutant
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isLocalGalois_padic _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
namespace GRHReadable.New.Period.Witt end GRHReadable.New.Period.Witt
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The ring S_B of a chart and extension of S-linear maps of A_inf to B^+

This file works in B^+ = `BPlus` = A_max[1/p], where A_max = `Amax` has image `amaxImage` in B^+.
It defines the ring S_B of a chart, the elements of B^+ whose multiplication commutes with all
`S`-linear maps of B^+ that keep `amaxImage`. It shows that S_B is the closure of `S[E/p]` with `p`
inverted, and that every `S`-linear map of A_inf extends to an S_B-linear map of B^+ that keeps
`amaxImage`. Most identities for the extensions are checked on A_inf by a density principle: an
additive map of B^+ that keeps `amaxImage` and kills A_inf is zero
(`New.Lift.Chart.eq_zero_of_map_ainfToBPlus_eq_zero`). The file ends with results on divisibility
by `z` in B^+.

## Main definitions and results

* `New.Lift.Chart.bicommutant`: the ring S_B of the elements of B^+ whose multiplication commutes
  with all S-linear maps B^+ → B^+ that keep the image of A_max.
* `New.Lift.Chart.extendToBPlus`: an S-linear map of A_inf extends to an S_B-linear map of B^+
  keeping the image of A_max.

Notions from other files:
* `New.Period.Amax`: Colmez's period ring A_max, the p-adic completion of A_inf[X]/(pX − ξ).
* `New.Period.FrobGal`: The monoid ℕ × G_p; the pair (n, g) acts on A_inf as φ^n g.
* `New.Lift.Chart.S`: the ring `S`, the image in A_inf of the chart's map Λ[[X]] → A_inf.
* `New.Lift.Chart.E`: the image `E` in `S` of the series X^e A + p; it equals ξ times a unit.
* `New.Lift.Chart.adicBasis`: a chosen (p, z)-adic topological basis of A_inf over `S`, whose
  coordinate at `New.Lift.Chart.oneIndex` is the identity on `S`.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Lift

section ChartScalars

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.BPlus _root_.GRHReadable.New.Period.Amax _root_.GRHReadable.Ideal _root_.Ideal _root_.IsScalarTower _root_.Algebra _root_.Ideal.Algebra _root_.IsScalarTower.Algebra _root_.Witt _root_.GRHReadable.New.Period.Witt _root_.GRHReadable.New.Variety _root_.Filter _root_.NeZero

variable {p : ℕ} [ThePrime p] (c : Chart)

/-! ### Preliminaries on B^+ -/

namespace Chart

/-- Every `c.S`-linear map `f` from A_inf to itself extends along `ainfToBPlus` to a `c.S`-linear
map from B^+ to itself that keeps `amaxImage`, the image of A_max in B^+. Here `c.S` is the subring
of A_inf that is the image of the chart's map Λ⟦X⟧ → A_inf, and `BPlus` is B^+ = A_max[1/p], with
A_max the period ring `Amax`. -/
lemma exists_extendToBPlus (f : Ainf →ₗ[c.S] Ainf) :
    ∃ G : BPlus →ₗ[c.S] BPlus,
      (∀ a : Ainf, G (ainfToBPlus a) = ainfToBPlus (f a)) ∧ ∀ y ∈ amaxImage, G y ∈ amaxImage := by
  -- Extend `f` first to the `x` in `Amax` with `p ^ d * x` in `Ainf`, then to `Amax` by
  -- `p`-adic continuity, then to `BPlus` by inverting `p`.
  let i : Ainf →ₗ[c.S] Amax := (toAlgHom c.S Ainf Amax).toLinearMap
  -- `f` keeps `(p, E) ^ n = (p, ξ) ^ n`, hence divisibility by `p ^ n` in `Amax`.
  have h_dvd_f_of_dvd {n : ℕ} {a : Ainf} (ha : (p : Amax) ^ n ∣ algebraMap Ainf Amax a) :
      (p : Amax) ^ n ∣ algebraMap Ainf Amax (f a) := by
    have h_mem_pow : a ∈ span {↑p, xi} ^ n → f a ∈ span {↑p, xi} ^ n := by
      simpa [span_singleton_eq_span_singleton.mpr c.associated_E_xi, span_insert, Ideal.map_pow,
        Ideal.map_sup, map_span] using (span {↑p, c.E} ^ n).smul_top_le_comap_smul_top f (x := a)
    exact p_pow_dvd_of_mem_pow (h_mem_pow (mem_span_pow_of_p_pow_dvd ha))
  -- The pairs `(x, z)` with `p ^ d * (x, z) = (a, f a)`: the `x` fill `Amax` modulo `p`, and
  -- `x ↦ z` is `p`-adically continuous.
  have h_dense (y : Amax) : ∃ x : Amax,
      (∃ (z : Amax) (d : ℕ) (a : Ainf), algebraMap Ainf Amax a = p ^ d * x ∧
        algebraMap Ainf Amax (f a) = p ^ d * z) ∧ (p : Amax) ∣ x - y := by
    obtain ⟨d, a, w, hw⟩ : ∃ (d : ℕ) (a : Ainf) (w : Amax),
        algebraMap Ainf Amax a = p ^ d * (y - p ^ 1 * w) :=
      y.exists_algebraMap_eq_p_pow_mul_sub 1
    obtain ⟨z, hz⟩ : (p : Amax) ^ d ∣ algebraMap Ainf Amax (f a) :=
      h_dvd_f_of_dvd ⟨y - p ^ 1 * w, hw⟩
    exact ⟨y - p ^ 1 * w, ⟨z, d, a, hw, hz⟩, ⟨-w, by ring⟩⟩
  have h_cont (n : ℕ) (x z : Amax) (d : ℕ) (a : Ainf) (hx : algebraMap Ainf Amax a = p ^ d * x)
      (hz : algebraMap Ainf Amax (f a) = p ^ d * z) :
      (p : Amax) ^ (n + n) ∣ x → (p : Amax) ^ n ∣ z := by
    -- Already `p ^ n ∣ x` is enough: then `p ^ (d + n)` divides `a`, hence also `f a = p ^ d * z`,
    -- so `p ^ n` divides `z`.
    intro h_dvd_x
    have h_dvd_a : (p : Amax) ^ (d + n) ∣ algebraMap Ainf Amax a := by
      rw [hx, pow_add]
      exact mul_dvd_mul_left _ ((pow_dvd_pow _ (Nat.le_add_right n n)).trans h_dvd_x)
    have h_dvd_fa : (p : Amax) ^ d * p ^ n ∣ p ^ d * z := by
      rw [← pow_add, ← hz]
      exact h_dvd_f_of_dvd h_dvd_a
    exact (mul_dvd_mul_iff_left (pow_ne_zero d (NeZero.ne (p : Amax)))).mp h_dvd_fa
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : Amax →ₗ[c.S] Amax, ∀ (x z : Amax) (d : ℕ) (a : Ainf),
      algebraMap Ainf Amax a = p ^ d * x → algebraMap Ainf Amax (f a) = p ^ d * z → G₀ x = z := by
    -- These pairs form the `p`-saturation of the graph of `f`. By `exists_adic_extension` the
    -- second projection factors through the first, by `h_dense` and `h_cont`.
    let saturation : Submodule c.S (Amax × Amax) :=
      (primaryComponent _ (span {↑p})).comap (i.prod (i ∘ₗ f)).range.mkQ
    have h_mem (x z : Amax) : (x, z) ∈ saturation ↔ ∃ (d : ℕ) (a : Ainf),
        algebraMap Ainf Amax a = p ^ d * x ∧ algebraMap Ainf Amax (f a) = p ^ d * z := by
      simp [saturation, i, primaryComponent_mem, ← Submodule.Quotient.mk_smul,
        smul_def (A := Amax), span_singleton_pow]
    have h_smul_top (n : ℕ) (y : Amax) :
        y ∈ (span {(p : c.S)} ^ n • ⊤ : Submodule c.S Amax) ↔ (p : Amax) ^ n ∣ y := by
      simp [span_singleton_pow, map_span, mem_span_singleton]
    obtain ⟨G₀, hG₀⟩ : ∃ G₀ : Amax →ₗ[c.S] Amax, ∀ q : saturation, G₀ q.val.1 = q.val.2 := by
      refine exists_adic_extension (span {↑p}) (LinearMap.fst c.S Amax Amax ∘ₗ saturation.subtype)
        (LinearMap.snd c.S Amax Amax ∘ₗ saturation.subtype) ?_ fun n q hq ↦ ?_
      · rintro ⟨y⟩
        obtain ⟨x, ⟨z, d, a, ha, hz⟩, hxy⟩ := h_dense y
        refine ⟨⟨(x, z), (h_mem x z).mpr ⟨d, a, ha, hz⟩⟩, (Submodule.Quotient.eq _).mpr ?_⟩
        simpa using (h_smul_top 1 (x - y)).mpr (by simpa using hxy)
      · obtain ⟨d, a, ha, hz⟩ := (h_mem q.val.1 q.val.2).mp q.prop
        exact (h_smul_top n _).mpr (h_cont n _ _ d a ha hz ((h_smul_top (n + n) _).mp hq))
    exact ⟨G₀, fun x z d a ha hz ↦ hG₀ ⟨(x, z), (h_mem x z).mpr ⟨d, a, ha, hz⟩⟩⟩
  let j : Amax →ₗ[c.S] BPlus := (toAlgHom c.S Amax BPlus).toLinearMap
  have h_away : IsLocalization.Away (algebraMap c.S Amax p) BPlus := by
    simpa using (inferInstance : IsLocalization.Away (p : Amax) BPlus)
  -- `hG x`: the extension sends `j x` to `j (G₀ x)`.
  have hG := IsLocalizedModule.map_apply (.powers ↑p) j j G₀
  have hG₀_ainf (a : Ainf) : G₀ (algebraMap Ainf Amax a) = algebraMap Ainf Amax (f a) :=
    hG₀ _ _ 0 a (by simp) (by simp)
  refine ⟨IsLocalizedModule.map (.powers ↑p) j j G₀, fun a ↦ ?_, ?_⟩
  · -- On `Ainf` the extension is `G₀`, which is `f` there.
    exact (hG _).trans (congrArg j (hG₀_ainf a))
  · -- It sends the image of `x` in `Amax` to the image of `G₀ x` (`hG x`), so it keeps
    -- `amaxImage`.
    rintro _ ⟨x, rfl⟩
    exact ⟨G₀ x, (hG x).symm⟩

/-- For a `c.S`-linear map `f` of A_inf, a chosen `c.S`-linear extension of `f` to B^+ that
keeps `amaxImage`; it is even linear over S_B = `c.bicommutant`
(`New.Lift.Chart.extendToBPlus_mul`). -/
def extendToBPlus (f : Ainf →ₗ[c.S] Ainf) : BPlus →ₗ[c.S] BPlus := (c.exists_extendToBPlus f).choose

/-- On the image of A_inf the extension of `f` is `f`. -/
lemma extendToBPlus_ainfToBPlus (f : Ainf →ₗ[c.S] Ainf) (a : Ainf) :
    c.extendToBPlus f (ainfToBPlus a) = ainfToBPlus (f a) :=
  (c.exists_extendToBPlus f).choose_spec.left a

lemma extendToBPlus_mem_amaxImage (f : Ainf →ₗ[c.S] Ainf) :
    ∀ y ∈ amaxImage, c.extendToBPlus f y ∈ amaxImage :=
  (c.exists_extendToBPlus f).choose_spec.right

/-- Let `f` be a `c.S`-linear endomorphism of A_inf, and let `c.extendToBPlus f` be its chosen
`c.S`-linear extension to B^+ = A_max[1/p] that preserves the image of A_max. This extension is
linear over S_B = `c.bicommutant` (the elements of B^+ whose multiplication commutes with all such
maps): it commutes with multiplication by every `y` in S_B. -/
lemma extendToBPlus_mul {y : BPlus} (f : Ainf →ₗ[c.S] Ainf) (hy : y ∈ c.bicommutant) (x : BPlus) :
    c.extendToBPlus f (y * x) = y * c.extendToBPlus f x :=
  -- Multiplication by `y` commutes with every map that keeps `amaxImage`, such as the extension.
  c.mem_bicommutant_iff.mp hy (c.extendToBPlus f) (c.extendToBPlus_mem_amaxImage f) x

/-- For a chart and an index `i`, the extension to B^+ of the coordinate
`c.adicBasis.coord i : Ainf → c.S` followed by the inclusion into A_inf, as a `c.S`-linear map
B^+ → B^+. -/
abbrev extendedCoord (i : c.adicBasis.Index) : BPlus →ₗ[c.S] BPlus :=
  c.extendToBPlus (Algebra.linearMap c.S Ainf ∘ₗ c.adicBasis.coord i)

/-! ### The density principle and membership in S_B -/

/-- Density: an additive map `G` from B^+ to itself that keeps `amaxImage` (the image of A_max)
and vanishes on the image of A_inf is zero at every `y`. -/
lemma eq_zero_of_map_ainfToBPlus_eq_zero {y : BPlus} (G : BPlus →+ BPlus)
    (hG_amax : ∀ y ∈ amaxImage, G y ∈ amaxImage) (hG_ainf : ∀ a : Ainf, G (ainfToBPlus a) = 0) :
    G y = 0 := by
  -- From `p ^ m * y = ainfToBPlus a + p ^ (m + n) * w` we get `G y = p ^ n * G w` for every `n`.
  refine eq_zero_of_p_pow_amaxImage fun n ↦ ?_
  obtain ⟨m, a, w, hw, hy⟩ : ∃ (m : ℕ) (a : Ainf), ∃ w ∈ amaxImage,
      (p : BPlus) ^ m * y = ainfToBPlus a + (p : BPlus) ^ (m + n) * ainfToBPlus mu ^ 0 * w :=
    y.exists_Ainf_approx n 0
  refine ⟨G w, hG_amax w hw, ?_⟩
  -- Apply `G` to `hy`: it kills `a` and commutes with powers of `p`; then cancel `p ^ m`.
  have hG_eq : p ^ m * G y = p ^ m * (p ^ n * G w) := by
    rw [← map_p_pow_mul, hy, map_add, hG_ainf, zero_add, pow_zero, mul_one, map_p_pow_mul, pow_add,
      mul_assoc]
  exact mul_left_cancel₀ (pow_ne_zero m isUnit_p.ne_zero) hG_eq

/-- Let `m = (n, g)` in `FrobGal` act as `φ ^ n g`. If `m • f a` lies in `c.S` for every `a` in
A_inf, then `m • c.extendToBPlus f y` lies in S_B = `c.bicommutant` for every `y` in B^+. -/
lemma smul_extendToBPlus_mem_bicommutant {m : FrobGal} {y : BPlus} {f : Ainf →ₗ[c.S] Ainf}
    (hf : ∀ a : Ainf, m • f a ∈ c.S) :
    m • c.extendToBPlus f y ∈ c.bicommutant := by
  -- To show: multiplication by `t = m • c.extendToBPlus f y` commutes with every `c.S`-linear `G`
  -- keeping `amaxImage`.
  rw [mem_bicommutant_iff]
  intro G hG x
  -- On `w` in `amaxImage`: by density in `y`, since for `y` in `Ainf` the scalar lies in `c.S`.
  have h_on_amaxImage (w : BPlus) (hw : w ∈ amaxImage) :
      G (m • c.extendToBPlus f y * w) - m • c.extendToBPlus f y * G w = 0 := by
    let H : BPlus →+ BPlus :=
      (G * .mulRight c.S w - .mulRight c.S (G w)).toAddMonoidHom.comp (m • c.extendToBPlus f)
    have hH_amax : ∀ y ∈ amaxImage, H y ∈ amaxImage := by
      aesop (add simp [extendToBPlus_mem_amaxImage, smul_mem_amaxImage])
    have hH_ainf (a : Ainf) : H (ainfToBPlus a) = 0 := by
      simpa [H, extendToBPlus_ainfToBPlus, sub_eq_zero, smul_def] using
        G.map_smul (⟨m • f a, hf a⟩ : c.S) w
    exact eq_zero_of_map_ainfToBPlus_eq_zero H hH_amax hH_ainf
  -- Every `x` has a multiple `p ^ n * x` in `amaxImage`; cancel `p ^ n`.
  obtain ⟨n, b, hb⟩ : ∃ (n : ℕ) (b : Amax), (p : BPlus) ^ n * x = algebraMap Amax BPlus b :=
    x.exists_p_pow_mul_eq_amax
  have h_pow : G (m • c.extendToBPlus f y * (p ^ n * x)) -
      m • c.extendToBPlus f y * G (p ^ n * x) = 0 :=
    h_on_amaxImage (p ^ n * x) ⟨b, hb.symm⟩
  rw [sub_eq_zero, mul_left_comm, map_p_pow_mul, map_p_pow_mul, mul_left_comm] at h_pow
  exact mul_left_cancel₀ (pow_ne_zero n isUnit_p.ne_zero) h_pow

/-- For each index `i`, take the coordinate `c.adicBasis.coord i : A_inf → c.S` of the chosen
topological basis of A_inf over `c.S`, and extend it `c.S`-linearly to
`c.extendedCoord i : B^+ → B^+`, where B^+ = A_max[1/p]. This extension takes all its values in
S_B = `c.bicommutant`, the set of elements of B^+ whose multiplication commutes with every
`c.S`-linear endomorphism of B^+ that preserves the image of A_max. -/
lemma extendedCoord_mem_bicommutant (i : c.adicBasis.Index) (y : BPlus) :
    c.extendedCoord i y ∈ c.bicommutant := by
  rw [← one_smul FrobGal (c.extendedCoord i y)]
  -- The coordinate takes its values in `c.S`.
  exact c.smul_extendToBPlus_mem_bicommutant fun a ↦ by simp

/-- If `v ≠ 0` and `v * u` lie in S_B = `c.bicommutant`, so does `u`. -/
lemma mem_bicommutant_of_mul {u v : BPlus} (hv : v ∈ c.bicommutant) (hv_ne : v ≠ 0)
    (hvu : v * u ∈ c.bicommutant) : u ∈ c.bicommutant := by
  rw [mem_bicommutant_iff] at hv hvu ⊢
  intro G hG x
  -- `v * G (u * x) = G (v * u * x) = v * u * G x`, and `v ≠ 0` cancels.
  have h_v : G (v * (u * x)) = v * G (u * x) := hv G hG (u * x)
  have h_vu : G (v * u * x) = v * u * G x := hvu G hG x
  apply mul_left_cancel₀ hv_ne
  rw [← h_v, ← mul_assoc, h_vu, mul_assoc]

/-! ### Coordinates, Frobenius and decompositions on S_B -/

/-- Let B^+ = A_max[1/p], and let S_B = `c.bicommutant` be the set of elements of B^+ whose
multiplication commutes with every `c.S`-linear endomorphism of B^+ that preserves the image of
A_max. The coordinate at `c.oneIndex` of the chosen topological basis of A_inf over `c.S` is the
identity on `c.S`. Its `c.S`-linear extension `c.extendedCoord c.oneIndex` to B^+ fixes every `y` in
S_B. -/
lemma extendedCoord_oneIndex_eq_self {y : BPlus} (hy : y ∈ c.bicommutant) :
    c.extendedCoord c.oneIndex y = y := by
  -- The extension is linear over S_B, and the coordinate of `1` is `1`.
  have h_one : c.adicBasis.coord c.oneIndex 1 = 1 := c.coord₀_coe 1
  have h_ext_one : c.extendedCoord c.oneIndex 1 = 1 := by
    rw [← map_one ainfToBPlus, extendToBPlus_ainfToBPlus]
    simp [h_one]
  calc c.extendedCoord c.oneIndex y = y * c.extendedCoord c.oneIndex 1 := by
        simpa using c.extendToBPlus_mul (Algebra.linearMap c.S Ainf ∘ₗ
          c.adicBasis.coord c.oneIndex) hy 1
    _ = y := by rw [h_ext_one, mul_one]

/-- For `y` in B^+ and `m : ℕ`, for all large enough finite sets `F` of indices,
`y - ∑ i ∈ F, b i • c.extendedCoord i y` is `p ^ m` times an element of `amaxImage`, the image of
the period ring A_max in B^+. Here `b i = c.adicBasis.b i` is the topological basis of A_inf
over `c.S`, and `c.extendedCoord i` extends its `i`-th coordinate to B^+. -/
lemma eventually_approx_sum_extendedCoord (y : BPlus) (m : ℕ) :
    ∀ᶠ F : Finset c.adicBasis.Index in Filter.atTop, ∃ w ∈ amaxImage,
      y - ∑ i ∈ F, c.adicBasis.b i • c.extendedCoord i y = p ^ m * w := by
  -- Write `p ^ k * y = a + p ^ (k + m) * w` with `a` in `Ainf`, and expand `a` in the basis.
  obtain ⟨k, a, w, hw, hy⟩ : ∃ (k : ℕ) (a : Ainf), ∃ w ∈ amaxImage,
      (p : BPlus) ^ k * y = ainfToBPlus a + (p : BPlus) ^ (k + m) * ainfToBPlus mu ^ 0 * w :=
    y.exists_Ainf_approx m 0
  -- The remainder lies in `(p, z) ^ N ⊆ (p, ξ) ^ (k + m)`, so `p ^ (k + m)` divides it in `Amax`.
  obtain ⟨N, hN⟩ : ∃ N : ℕ,
      c.maxIdeal ^ N • (⊤ : Submodule c.S Ainf) ≤
        (span {(p : Ainf), xi} ^ (k + m)).restrictScalars c.S :=
    c.exists_maxIdeal_pow_le (k + m)
  filter_upwards [c.adicBasis.eventually_sub_sum_mem a N] with F hF
  obtain ⟨b, hb⟩ : (p : Amax) ^ (k + m) ∣
      algebraMap Ainf Amax (a - ∑ i ∈ F, c.adicBasis.coord i a • c.adicBasis.b i) :=
    p_pow_dvd_of_mem_pow (hN hF)
  have h_sum_mem : ∑ i ∈ F, ainfToBPlus (c.adicBasis.b i) * c.extendedCoord i w ∈ amaxImage :=
    sum_mem fun i _ ↦ mul_mem (amaxImage.algebraMap_mem (c.adicBasis.b i))
      (c.extendToBPlus_mem_amaxImage _ w hw)
  refine ⟨w - ∑ i ∈ F, ainfToBPlus (c.adicBasis.b i) * c.extendedCoord i w +
      algebraMap Amax BPlus b, add_mem (sub_mem hw h_sum_mem) ⟨b, rfl⟩, ?_⟩
  -- Apply `T = 1 - ∑ b i • extendedCoord i` to `hy`, insert `hb` for the part of `a`, cancel
  -- `p ^ k`.
  let T : BPlus →ₗ[c.S] BPlus := 1 - ∑ i ∈ F, c.adicBasis.b i • c.extendedCoord i
  have h_applied : T ((p : BPlus) ^ k * y) - algebraMap Amax BPlus ((p : Amax) ^ (k + m) * b) =
      T (ainfToBPlus a + (p : BPlus) ^ (k + m) * ainfToBPlus mu ^ 0 * w) -
        algebraMap Amax BPlus
          (algebraMap Ainf Amax (a - ∑ i ∈ F, c.adicBasis.coord i a • c.adicBasis.b i)) := by
    rw [hy, hb]
  -- `↓commutes`: without it the products `b i * coord i a` are left in two orders.
  simpa [T, ← mul_add, map_add, ← algebraMap_apply, ↓commutes (R := c.S), sub_eq_iff_eq_add,
    smul_def, map_p_pow_mul, pow_add, mul_assoc, extendToBPlus_ainfToBPlus, IsUnit.ne_zero] using
    h_applied

/-- Let `ν` in `c.S` have `ξ ∈ (p, ν)` in A_inf, and let `b` be in A_max. For every `M`, the
extended coordinate at `c.oneIndex` (the one that is the identity on `c.S`) satisfies
`p ^ M * c.extendedCoord c.oneIndex b = s + ν ^ M * w` with `s` in `c.S` and `w` in
S_B = `c.bicommutant`. -/
lemma exists_pow_mul_extendedCoord_eq_add (ν : c.S) (hν : ∃ b : Ainf, ν.val ∣ xi - p * b) (b : Amax)
    (M : ℕ) :
    ∃ s : c.S, ∃ w ∈ c.bicommutant,
      p ^ M * c.extendedCoord c.oneIndex (algebraMap Amax BPlus b) =
        ainfToBPlus s + ainfToBPlus ν ^ M * w := by
  -- Apply `extendedCoord oneIndex` to `p ^ M * b = a + ν ^ M * x`; it is `S`-linear and `ν ∈ S`.
  obtain ⟨a, x, hb⟩ : ∃ (a : Ainf) (x : Amax),
      (p : Amax) ^ M * b = algebraMap Ainf Amax a + algebraMap Ainf Amax ν ^ M * x :=
    exists_p_pow_mul_eq_add hν M b
  refine ⟨c.adicBasis.coord c.oneIndex a, c.extendedCoord c.oneIndex (algebraMap Amax BPlus x),
    c.extendedCoord_mem_bicommutant c.oneIndex (algebraMap Amax BPlus x), ?_⟩
  -- The image of `hb` in `BPlus`; the coordinate is linear over `c.S` and fixes `ν ^ M`.
  have h_image : (p : BPlus) ^ M * algebraMap Amax BPlus b =
      ainfToBPlus a + ainfToBPlus ν ^ M * algebraMap Amax BPlus x := by
    simpa [← algebraMap_apply] using congrArg (algebraMap Amax BPlus) hb
  rw [← map_p_pow_mul, h_image, map_add, extendToBPlus_ainfToBPlus,
    c.extendToBPlus_mul _ (pow_mem (ainfToBPlus_mem_bicommutant ν) M)]
  -- `algebraMap c.S Ainf s` is the inclusion `↑s`.
  rfl

/-- For every `y` in S_B = `c.bicommutant` and all large enough `m`, there are `w` in the ring
`WittFq c.f` of constants of the chart and `x` in S_B with `p ^ m * y = w + z * x`. -/
lemma eventually_exists_pow_mul_eq_add_z_mul {y : BPlus} (hy : y ∈ c.bicommutant) :
    ∀ᶠ m : ℕ in Filter.atTop, ∃ w : WittFq c.f, ∃ x ∈ c.bicommutant,
      p ^ m * y = ainfToBPlus (algebraMap (WittFq c.f) Ainf w) + ainfToBPlus c.z * x := by
  -- Let `p ^ k * y = b` lie in `Amax` and `m = k + 1 + n`. Apply
  -- `exists_pow_mul_extendedCoord_eq_add` to `p ^ n * b`, which `extendedCoord oneIndex` fixes, and
  -- split the constant off `s`.
  obtain ⟨k, b, hb⟩ : ∃ (k : ℕ) (b : Amax), (p : BPlus) ^ k * y = algebraMap Amax BPlus b :=
    y.exists_p_pow_mul_eq_amax
  filter_upwards [Ioi_mem_atTop k] with m hm
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k + 1 + n = m := Nat.le.dest hm
  obtain ⟨s, x, hx, h_dec⟩ : ∃ s : c.S, ∃ x ∈ c.bicommutant,
      p ^ 1 * c.extendedCoord c.oneIndex (algebraMap Amax BPlus (p ^ n * b)) =
        ainfToBPlus s + ainfToBPlus c.z ^ 1 * x :=
    c.exists_pow_mul_extendedCoord_eq_add c.z c.exists_z_dvd_xi_sub_p_mul (p ^ n * b) 1
  obtain ⟨w, r, hr⟩ : ∃ (w : WittFq c.f) (r : c.S), s = algebraMap (WittFq c.f) c.S w + c.z * r :=
    c.exists_eq_const_add_z_mul s
  refine ⟨w, ainfToBPlus r + x, add_mem (ainfToBPlus_mem_bicommutant r) hx, ?_⟩
  -- The coordinate fixes `p ^ n * b = p ^ (n + k) * y`, as `y` lies in S_B.
  have h_fix : c.extendedCoord c.oneIndex (algebraMap Amax BPlus (p ^ n * b)) =
      p ^ n * (p ^ k * y) := by
    rw [map_mul, map_pow, map_natCast, ← hb, map_p_pow_mul, map_p_pow_mul,
      c.extendedCoord_oneIndex_eq_self hy]
  calc (p : BPlus) ^ (k + 1 + n) * y = p ^ 1 * (p ^ n * (p ^ k * y)) := by ring
    _ = ainfToBPlus s + ainfToBPlus c.z ^ 1 * x := by rw [← h_fix, h_dec]
    _ = _ := by simp [hr, mul_add, add_assoc]

/-! ### Divisibility by z -/

end Chart

end ChartScalars

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.TateSen
attribute [-instance] _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tate's vanishing theorem, Hodge–Tate elimination and the filtration of B_dR

Let `χ` be the cyclotomic character `New.cyclotomicGp` of `New.Gp p = Gal(ℚ̄_p/ℚ_p)`, where the
class `[ThePrime p]` says that `p` is prime. The file also defines the filtration tⁿ B_dR⁺ of the de
Rham period field B_dR = `New.Period.BdR`.

## Main definitions and results

* `New.Period.tate_eq_zero_of_cyclotomicGp_twist`: the only `x` in `ℂ_p` with
  `χ(g) ^ u g x = χ(g) ^ v x` for all `g` near `1` is `0` when `u ≠ v`.
* `New.Period.le_of_hodgeTate_stable`: for a subspace of `ℂ_p ^ ι` stable under the Galois action
  twisted by `χ ^ u i` in the coordinate `i`, the vectors of minimal support can be taken algebraic,
  fixed and supported on one weight, by the theorems of Tate and Ax.
* `New.Period.hodgeFil`: the step tⁿ B_dR⁺, with t = `New.Period.tPeriod` a uniformiser of the
  discrete valuation ring B_dR⁺ = `New.Period.BdRPlus`, on which g acts by g t = χ(g) t
  (`New.Period.smul_tUnit_zpow`).
* `New.Period.forall_smul_eq_iff_mem_localFieldOf`: an open subgroup fixes in ℂ_p exactly its fixed
  field K in Q̄_p.
* `New.Period.BdR.exists_sub_mem_of_smul_sub_mem`: an element of B_dR that is invariant modulo a
  B_dR⁺-submodule S is congruent modulo S to an element of K; S = 0 gives the invariants of B_dR.

Notions from other files:
* `New.Period.OverGp`, `New.Period.localFieldOf Γ`: a homomorphism j = `toGp` from a group `Γ` to
  `New.Gp p` with open image, and the subfield of Q̄_p fixed by that image.

## Relation to the literature

Known result: The Ax–Sen–Tate theorem and Tate's vanishing of the invariants of C_p(i). Ax's theorem
is not proved in this file; it comes from an imported file, as `ax_mem_closure_fixedField` and
`exists_algebraic_of_fixed_near_one`, without the constant. Tate's theorem is stated for H⁰ only, on
any open subgroup, and is proved from the boundedness of the normalised trace to Q_p. A consequence
is that invariants of B_dR modulo a submodule come from the base field. Source: J. Ax, Zeros of
polynomials over local fields: the Galois action, J. Algebra 15 (1970); J. Tate, p-divisible groups
(1967), §3; proofs in Fontaine–Ouyang 3.3-3.5 and Brinon–Conrad §14.

See also `Lib.PadicHodge.Crystalline.Regularity` and `Lib.PadicHodge.PeriodRings.DeRhamPeriods`.
-/

/-! ## Tate's vanishing theorem for cyclotomic twists of ℂ_p -/

section TateVanishing

open _root_.Algebra _root_.GRHReadable.New.Selmer _root_.GRHReadable.Finset _root_.Finset _root_.Polynomial _root_.IntermediateField _root_.Submodule _root_.Units _root_.NeZero _root_.GRHReadable.Set _root_.Set _root_.IsUltrametricDist _root_.InfiniteGalois _root_.IntermediateField.AdjoinSimple _root_.NonarchimedeanGroup _root_.PadicComplex _root_.GRHReadable.Subgroup _root_.Subgroup

/-- There is a positive constant `C` bounding the normalised trace to `ℚ_p` of every root of unity
of `p`-power order in `Q̄_p`. The traces of the `p`-th roots of unity are bounded, as there are
finitely many; for any other root of order `p ^ (n + 1)` the trace vanishes. -/
lemma New.Period.exists_norm_normalizedTrace_le_of_pow_eq_one (p : ℕ) [ThePrime p] :
    ∃ C > 0, ∀ (n : ℕ) (η : PadicAlgCl p), η ^ p ^ (n + 1) = 1 →
      ‖normalizedTrace ℚ_[p] (PadicAlgCl p) η‖ ≤ C := by
  classical
  set T : PadicAlgCl p →ₗ[ℚ_[p]] ℚ_[p] := normalizedTrace ℚ_[p] (PadicAlgCl p)
  -- There are finitely many `p`-th roots of unity.
  obtain ⟨C, hC_pos, hC⟩ : ∃ C > 0, ∀ η : PadicAlgCl p, η ^ p = 1 → ‖T η‖ ≤ C := by
    simpa [NeZero.pos] using ((nthRoots p 1).map T).finite_toSet.isBounded.exists_pos_norm_le
  refine ⟨C, hC_pos, fun n η hη ↦ ?_⟩
  by_cases hp : η ^ p = 1
  · exact hC η hp
  -- `η ^ a` is a Galois conjugate of `η` for `a` prime to `p`.
  have h_conj (a : ℕ) (ha : p.Coprime a) : T (η ^ a) = T η := by
    obtain ⟨g, -, hg⟩ := exists_inertia_cyclotomicGp_eq a ha
    have h_smul : g • η = η ^ a :=
      cyclotomicCharMod_eq_iff.mp (by simp [cyclotomicCharMod_prime_pow_eq, hg]) η hη
    rw [← h_smul]
    exact normalizedTrace_map ℚ_[p] (PadicAlgCl p) g.toAlgHom η
  -- The `p ^ n` conjugates `η ^ (1 + p * i)` sum to `η` times a vanishing geometric sum.
  have h_geom : T (η * ∑ i ∈ range (p ^ n), (η ^ p) ^ i) =
      T (η * (((η ^ p) ^ p ^ n - 1) / (η ^ p - 1))) := by
    rw [geom_sum_eq hp]
  have h_zero : T η = 0 := by
    simpa [← pow_mul, mul_sum, h_conj, ← pow_succ', NeZero.ne, hη] using h_geom
  simp [h_zero, hC_pos.le]

/-- An element of `Q̄_p` fixed by the stabilizer of a primitive root of unity `ζ` of order
`p ^ (n + 1)` is a `ℚ_p`-combination of the powers `(ζ - 1) ^ i` with `i` below
`(p ^ (n + 1)).totient`: the polynomial `Φ(X + 1)` is monic of that degree and kills `ζ - 1`. -/
lemma New.Period.exists_sum_smul_sub_one_pow_eq {p : ℕ} [ThePrime p] {n : ℕ}
    {ζ z : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (h_fix : ∀ g : Gp p, g ζ = ζ → g z = z) :
    ∃ a : ℕ → ℚ_[p], ∑ i ∈ .range (p ^ (n + 1)).totient, a i • (ζ - 1) ^ i = z := by
  classical
  have h_mem : z ∈ ℚ_[p]⟮ζ - 1⟯ := by
    refine (fixedField_fixingSubgroup _).le fun g ↦ h_fix g ?_
    -- `g` fixes `ζ - 1`, hence `ζ`
    simpa using g.property (gen ℚ_[p] (ζ - 1))
  have h_poly : aeval (ζ - 1) ((cyclotomic (p ^ (n + 1)) ℚ_[p]).comp (X + .C 1)) = 0 := by
    rw [aeval_comp]
    simpa [← eval_map_algebraMap] using isRoot_cyclotomic_iff.mpr hζ
  have h_deg : ((cyclotomic (p ^ (n + 1)) ℚ_[p]).comp (X + .C 1)).natDegree =
      (p ^ (n + 1)).totient := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_cyclotomic]
  have h_span : z ∈ span ℚ_[p] ((Finset.range (p ^ (n + 1)).totient).image
      (fun i ↦ (ζ - 1) ^ i) : Set (PadicAlgCl p)) := by
    rw [← h_deg]
    exact (span_range_natDegree_eq_adjoin ((cyclotomic.monic _ ℚ_[p]).comp_X_add_C 1) h_poly).ge
      ((adjoin_toSubalgebra _).le h_mem)
  -- `-coe_range` keeps `Finset.range` from turning into `Set.Iio`.
  simpa [mem_span_image_finset_iff_exists_fun', -coe_range] using h_span

/-- Tate: there is a constant C, depending only on p, such that every z in Q̄_p fixed by the
kernel of the cyclotomic character, that is z in Q_p(μ_{p^∞}), has normalised trace to Q_p
of absolute value at most C·|z|. -/
lemma New.Period.exists_norm_normalizedTrace_le (p : ℕ) [ThePrime p] :
    ∃ C : ℝ, ∀ z : PadicAlgCl p, z ∈ fixedField cyclotomicGp.ker →
      ‖normalizedTrace ℚ_[p] (PadicAlgCl p) z‖ ≤ C * ‖z‖ := by
  classical
  -- Write `z` as a polynomial in the uniformiser `π = ζ - 1` of `ℚ_p(ζ)`. Its terms have distinct
  -- norms, so each is at most `‖z‖`; and the trace of `π ^ i` is bounded because the traces of all
  -- `p`-power roots of unity are.
  obtain ⟨C, hC_pos, h_root⟩ := New.Period.exists_norm_normalizedTrace_le_of_pow_eq_one p
  set T : PadicAlgCl p →ₗ[ℚ_[p]] ℚ_[p] := normalizedTrace ℚ_[p] (PadicAlgCl p)
  refine ⟨C * p, fun z hz ↦ ?_⟩
  -- By compactness `z` is fixed by the stabilizer of a single root of unity `ζ`.
  obtain ⟨n, ζ, hζ, h_fix⟩ : ∃ (n : ℕ) (ζ : PadicAlgCl p),
      IsPrimitiveRoot ζ (p ^ (n + 1)) ∧ ∀ g : Gp p, g ζ = ζ → g z = z := by
    by_contra! h
    -- Each primitive root of unity of `p`-power order is fixed by some `g` that moves `z`; the
    -- form `ζ ^ 1` is that of `exists_cyclotomicGp_eq_of_isClosed` for the character value `1`.
    have h_pow (k : ℕ) (ζ : PadicAlgCl p) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) :
        ∃ g ∈ {g : Gp p | g • z ≠ z}, g ζ = ζ ^ 1 := by
      refine (h k ζ hζ).imp fun g hg ↦ ?_
      simpa [and_comm] using hg
    obtain ⟨g, hgz, hg⟩ : ∃ g ∈ {g : Gp p | g • z ≠ z}, ((cyclotomicGp g : ℤ_[p]ˣ) : ℤ_[p]) = 1 :=
      exists_cyclotomicGp_eq_of_isClosed 1 (isClosed_setOf_smul z fun w ↦ w ≠ z) h_pow
    exact hgz (hz ⟨g, by simpa using hg⟩)
  -- With `π = ζ - 1`: `‖π‖ ^ e = ‖p‖`, and `z` is a polynomial in `π` of degree below `e`.
  let e : ℕ := (p ^ (n + 1)).totient
  have hπ_pow : ‖ζ - 1‖ ^ e = (↑p)⁻¹ := (norm_zeta_sub_one_pow hζ).trans norm_p_eq_inv
  have hπ_pos : 0 < ‖ζ - 1‖ := norm_sub_pos_iff.mpr (hζ.ne_one (by simp [Fact.out]))
  have hπ_lt : ‖ζ - 1‖ < 1 := by
    by_contra! h_ge
    exact (one_le_pow₀ h_ge).not_gt ((norm_zeta_sub_one_pow hζ).trans_lt norm_p_lt_one)
  obtain ⟨a, rfl⟩ : ∃ a : ℕ → ℚ_[p], ∑ i ∈ .range e, a i • (ζ - 1) ^ i = z :=
    New.Period.exists_sum_smul_sub_one_pow_eq hζ h_fix
  -- Each nonzero term has norm a power of `‖π‖`, as `‖a i‖ = p ^ (-v(a i))` and `p = ‖π‖ ^ (-e)`;
  -- so nonzero terms have distinct norms: their exponents of `‖π‖` differ modulo `e`.
  have h_norm_term (i : ℕ) (ha_ne : a i ≠ 0) :
      ‖a i • (ζ - 1) ^ i‖ = ‖ζ - 1‖ ^ ((e : ℤ) * (a i).valuation + i) := by
    simp [norm_smul, Padic.norm_eq_zpow_neg_valuation ha_ne, inv_eq_iff_eq_inv.mp hπ_pow.symm,
      ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hπ_pos.ne']
  let s : Finset ℕ := {i ∈ Finset.range e | a i • (ζ - 1) ^ i ≠ 0}
  have h_ne : (s : Set ℕ).Pairwise fun j k ↦ ‖a j • (ζ - 1) ^ j‖ ≠ ‖a k • (ζ - 1) ^ k‖ := by
    intro j hj k hk hjk h
    obtain ⟨⟨hj_lt, haj⟩, hk_lt, hak⟩ : (j < e ∧ a j ≠ 0) ∧ k < e ∧ a k ≠ 0 := by simp_all [s]
    have h_exp : e * (a j).valuation + j = e * (a k).valuation + k := by
      rwa [h_norm_term j haj, h_norm_term k hak, zpow_right_inj₀ hπ_pos hπ_lt.ne] at h
    have h_mod : ((e : ℤ) * (a j).valuation + j) % e = ((e : ℤ) * (a k).valuation + k) % e := by
      rw [h_exp]
    have h_jk : j = k := by simpa [Int.emod_eq_of_lt, hj_lt, hk_lt] using h_mod
    exact hjk h_jk
  -- The binomial expansion writes `π ^ i` as a sum of integer multiples of powers of `ζ`.
  have h_trace (i : ℕ) : ‖T ((ζ - 1) ^ i)‖ ≤ C := by
    have h_zeta (j : ℕ) : ‖T (ζ ^ j)‖ ≤ C := h_root n _ <| by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [sub_pow, map_sum]
    refine norm_sum_le_of_forall_le_of_nonneg hC_pos.le fun j _ ↦ ?_
    -- each summand is an integer multiple of `T (ζ ^ j)`
    calc ‖T ((-1) ^ (j + i) * ζ ^ j * 1 ^ (i - j) * (i.choose j : PadicAlgCl p))‖
        = ‖((-1) ^ (j + i) * i.choose j : ℤ) • T (ζ ^ j)‖ := by
          rw [← map_zsmul, zsmul_eq_mul]
          simp [mul_right_comm]
      _ ≤ ‖T (ζ ^ j)‖ := norm_zsmul_le _ _
      _ ≤ C := h_zeta j
  -- Each term is bounded alone; `‖π‖ ^ i ≥ 1 / p` costs the factor `p` in the constant.
  rw [← sum_filter_ne_zero, map_sum]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦ ?_
  calc ‖T (a i • (ζ - 1) ^ i)‖ ≤ ‖a i‖ * C := by grw [map_smul, norm_smul, h_trace]
    _ = C * p * (‖a i‖ * ‖ζ - 1‖ ^ e) := by simp [hπ_pow, field]
    _ ≤ C * p * ‖a i • (ζ - 1) ^ i‖ := by
      grw [norm_smul, norm_pow, pow_le_pow_of_le_one hπ_pos.le hπ_lt.le
        (mem_range.mp (mem_filter.mp hi).left).le]
    _ ≤ _ := by grw [norm_sum_eq_sup'_of_pairwise_ne ⟨i, hi⟩ h_ne, ← le_sup' _ hi]

/-- Tate's theorem for the whole group: `ℂ_p` has no nonzero vector on which `Gal(ℚ̄_p/ℚ_p)` acts
through a nonzero power of the cyclotomic character. -/
lemma New.Period.eq_zero_of_smul_eq_cyclotomicGp_zpow_smul {p : ℕ} [ThePrime p] {y : ℂ_[p]} {n : ℤ}
    (hn : n ≠ 0) (hy : ∀ g : Gp p, g • y = cyclotomicGp g ^ n • y) :
    y = 0 := by
  obtain ⟨C, hC⟩ := exists_norm_normalizedTrace_le p
  -- By Ax's theorem a bound `1 ≤ C * ‖f w‖`, with `f` continuous, passes from the algebraic
  -- elements fixed by the kernel of `cyclotomicGp` to all fixed elements of `ℂ_p`.
  have h_ax (f : C(ℂ_[p], ℂ_[p])) (hf : ∀ w ∈ fixedField cyclotomicGp.ker, 1 ≤ C * ‖f w‖)
      (x : ℂ_[p]) (hx : ∀ g ∈ cyclotomicGp.ker, g • x = x) : 1 ≤ C * ‖f x‖ :=
    closure_minimal (t := {x | 1 ≤ C * ‖f x‖}) (image_subset_iff.mpr hf)
      (isClosed_le continuous_const (by fun_prop)) (ax_mem_closure_fixedField cyclotomicGp.ker hx)
  -- For algebraic `w` fixed by the kernel, which is normal, `1 - (γ w - w)` is fixed too and has
  -- normalized trace `1`.
  have h_trace (γ : Gp p) (z : ℂ_[p]) (hz : ∀ g ∈ cyclotomicGp.ker, g • z = z) :
      1 ≤ C * ‖1 - (γ • z - z)‖ := by
    refine h_ax (1 - (γ • ContinuousMap.id ℂ_[p] - ContinuousMap.id ℂ_[p])) (fun w hw ↦ ?_) z hz
    -- `γ w` has the trace of `w`, so `1 - (γ w - w)` has trace `1`.
    have h_trace_one : normalizedTrace ℚ_[p] (PadicAlgCl p) (1 - (γ w - w)) = 1 := by
      rw [map_sub, map_sub,
        show normalizedTrace ℚ_[p] (PadicAlgCl p) (γ w) = normalizedTrace ℚ_[p] (PadicAlgCl p) w
          from normalizedTrace_map ℚ_[p] (PadicAlgCl p) γ.toAlgHom w]
      simpa using normalizedTrace_algebraMap_apply_eq_self ℚ_[p] (PadicAlgCl p) 1
    have h_mem : 1 - (γ w - w) ∈ fixedField cyclotomicGp.ker :=
      sub_mem (one_mem _) (sub_mem (smul_mem_fixedPoints_of_normal γ hw) hw)
    have h_bound : 1 ≤ C * ‖1 - (γ w - w)‖ := by simpa [h_trace_one] using hC _ h_mem
    simpa [← UniformSpace.Completion.coe_one, ← UniformSpace.Completion.coe_sub] using h_bound
  -- It suffices to bound `1 - y * w` for algebraic `w`: pass to `w = y⁻¹`, where it is `0`.
  suffices key : ∀ w ∈ fixedField cyclotomicGp.ker, 1 ≤ C * ‖1 - y * w‖ by
    by_contra hy₀
    have h_inv_fixed (g : Gp p) (hg : g ∈ cyclotomicGp.ker) : g • y⁻¹ = y⁻¹ := by
      simp [hy g, MonoidHom.mem_ker.mp hg]
    have h_at_inv : 1 ≤ C * ‖1 - y * y⁻¹‖ := by
      simpa using h_ax (1 - y • ContinuousMap.id ℂ_[p]) (by simpa using key) y⁻¹ h_inv_fixed
    simp [mul_inv_cancel₀ hy₀, zero_lt_one.not_ge] at h_at_inv
  intro w hw
  -- A positive power of an element with character `p + 1` fixes `w`, since the stabilizer of `w`
  -- is open; and `p + 1` has infinite order.
  obtain ⟨γ, hγw, hγ⟩ : ∃ γ : Gp p, γ w = w ∧
      (((cyclotomicGp γ ^ n : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) ≠ 1 := by
    obtain ⟨γ, -, hγ⟩ :
        ∃ g ∈ inertiaGroup (Gp p) (intQpBar p), cyclotomicGp g = (↑(p + 1) : ℤ_[p]) :=
      exists_inertia_cyclotomicGp_eq (p + 1) (by simp)
    -- `1` is a cluster point of the powers of `γ`, and the stabilizer of `w` is open.
    obtain ⟨N, hN, h_stab⟩ : ∃ N ≥ (1 : ℕ), (γ ^ N) w = w :=
      ((mapClusterPt_one_atTop_pow γ).frequently
        ((stabilizer_isOpen_of_isIntegral w).mem_nhds rfl)).forall_exists_of_atTop 1
    refine ⟨γ ^ N, h_stab, fun h ↦ ?_⟩
    have h_unit : cyclotomicGp (γ ^ N) ^ n.natAbs = 1 :=
      pow_natAbs_eq_one.mpr (Units.ext (PadicInt.ext h))
    have h_pow : ((p + 1) ^ N) ^ n.natAbs = 1 :=
      Nat.cast_injective (R := ℤ_[p]) (by simpa [hγ] using Units.ext_iff.mp h_unit)
    -- `(p + 1) ^ N` with `N ≥ 1` has no nonzero power equal to `1`
    simp [pow_eq_one_iff, hn, NeZero.ne, Nat.ne_of_gt hN] at h_pow
  -- For `z = y * w / (a - 1)` with `a = cyclotomicGp γ ^ n` one has `γ • z - z = y * w`.
  let z : ℂ_[p] := ((((cyclotomicGp γ ^ n : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1)⁻¹ • y * w
  have hz : ∀ g ∈ cyclotomicGp.ker, g • z = z := by
    simp +contextual [z, hy, (mem_fixedField_iff (H := cyclotomicGp.ker) (x := w)).mp hw,
      smul_comm _ _⁻¹]
  have h_diff : γ • z - z = y * w := by
    simp only [z, smul_mul_assoc, smul_comm _ _⁻¹, smul_mul', hy, Units.smul_def, smul_coe_Cp, hγw]
    match_scalars
    simp [field]
  simpa only [h_diff] using h_trace γ z hz

/-- Tate's theorem: if `χ(g) ^ u • g • x = χ(g) ^ v • x` for all `g` near `1` in `Gal(ℚ̄_p/ℚ_p)`,
with `χ` the cyclotomic character and integers `u ≠ v`, then `x = 0` in `ℂ_p`. This is
`H⁰(U, ℂ_p(u - v)) = 0` for every open subgroup `U`, as the relation is asked only near `1`. -/
lemma New.Period.tate_eq_zero_of_cyclotomicGp_twist {p : ℕ} [ThePrime p] {x : ℂ_[p]} {u v : ℤ}
    (hu : u ≠ v)
    (hx : ∀ᶠ g : Gp p in nhds 1, (cyclotomicGp g ^ u).val • g • x = (cyclotomicGp g ^ v).val • x) :
    x = 0 := by
  -- An open subgroup `U` on which the relation holds.
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup (Gp p), (U : Set (Gp p)) ⊆
      {g | (cyclotomicGp g ^ u).val • g • x = (cyclotomicGp g ^ v).val • x} :=
    is_nonarchimedean _ hx
  -- The semilinear action `y ↦ (cyclotomicGp g ^ (-u + v))⁻¹ • g • y` on `ℂ_p` fixes `x` for
  -- `g ∈ U`.
  let τ : Representation ℤ_[p] (Gp p) ℂ_[p] :=
    smulMonoidHom.comp
      ((cyclotomicGp ^ (-u + v))⁻¹.prod (actionRep ℤ_[p] ℂ_[p] (MonoidHom.id (Gp p))))
  have h_semilinear (g : Gp p) (a : PadicAlgCl p) (y : ℂ_[p]) : τ g (a • y) = (g • a) • τ g y := by
    simp [τ, smul_def', ← coe_eq, mul_smul_comm]
  have h_fix (g : Gp p) (hg : g ∈ U) : τ g x = x := by
    have h_rel : cyclotomicGp g ^ u • g • x = cyclotomicGp g ^ v • x := hU hg
    simpa [τ, inv_smul_eq_iff, zpow_add, mul_smul] using h_rel
  -- Galois descent (`U` is the fixer of its fixed field): `x` is a `ℚ̄_p`-combination of vectors
  -- fixed by every `τ g`, and these vanish by Tate's theorem for the whole group.
  have h_span : x ∈ span (PadicAlgCl p) {y | ∀ g, τ g y = y} :=
    mem_span_fixed (U := U) (MonoidHom.id (Gp p)) τ h_semilinear h_fix
      (fixingSubgroup_fixedFieldOf _).le
  have h_span_bot : span (PadicAlgCl p) {y : ℂ_[p] | ∀ g, τ g y = y} = ⊥ :=
    Submodule.span_eq_bot.mpr fun y hy ↦
      eq_zero_of_smul_eq_cyclotomicGp_zpow_smul (n := -u + v) (by omega)
        (by simpa [τ, inv_smul_eq_iff] using hy)
  rwa [h_span_bot, Submodule.mem_bot] at h_span

end TateVanishing

/-!
## Elimination by vectors of minimal support

Elimination: a submodule `W` of a free module is contained in `W'` as soon as `W'` contains enough
vectors of `W` of minimal support.

* `New.Period.le_of_echelon`: the linear algebra, by induction on the support.
-/

section Elimination

open _root_.UniformSpace.Completion _root_.Submodule _root_.Units

/-- Let `b` give coordinates on `V`. Suppose that for each nonzero `v ∈ W` to which all vectors of
`W` supported within `v` are proportional, some `u ∈ W ⊓ W'` supported within `v` has a
coordinate equal to `1`. Then `W ≤ W'`. -/
lemma New.Period.le_of_echelon {A V ι : Type*} [CommRing A] [AddCommGroup V] [Module A V]
    (b : V ≃ₗ[A] ι →₀ A) {W W' : Submodule A V}
    (h_exists_pivot : ∀ v ∈ W, v ≠ 0 →
      (∀ y ∈ W, (∀ i : ι, b v i = 0 → b y i = 0) → ∀ k : ι, b v k • y = b y k • v) →
      ∃ u ∈ W ⊓ W', (∃ k : ι, b u k = 1) ∧ ∀ i : ι, b v i = 0 → b u i = 0) :
    W ≤ W' := by
  -- Both steps are inductions on the support. If `y` is supported within `w` and `b w k ≠ 0`,
  -- eliminating the `k`-th coordinate makes the support strictly smaller.
  have h_elim (w y : V) (k : ι) (hy : ∀ i : ι, b w i = 0 → b y i = 0) (hk : b w k ≠ 0) :
      (b (b y k • w - b w k • y)).support < (b w).support := by
    refine ⟨fun i ↦ not_imp_not.mp (by simp +contextual [hy]), fun h_sub ↦ ?_⟩
    -- the `k`-th coordinate of the combination vanishes, but that of `w` does not
    simpa [mul_comm] using h_sub (Finsupp.mem_support_iff.mpr hk)
  have wf := InvImage.wf (fun w : V ↦ (b w).support) (wellFounded_lt (α := Finset ι))
  -- Every nonzero `w ∈ W` has a vector `u` as in `h_exists_pivot`, without the proportionality
  -- assumption.
  have h_pivot (w : V) (hw : w ∈ W) (hw₀ : w ≠ 0) :
      ∃ u ∈ W ⊓ W', (∃ k : ι, b u k = 1) ∧ ∀ i : ι, b w i = 0 → b u i = 0 := by
    induction w using wf.induction with | _ w ih =>
      by_contra h_none
      -- Every `y ∈ W` supported within `w` is proportional to `w`: otherwise eliminating a
      -- coordinate gives a smaller nonzero vector of `W`, whose `u` would serve for `w`.
      have h_prop : ∀ y ∈ W, (∀ i : ι, b w i = 0 → b y i = 0) →
          ∀ k : ι, b w k • y = b y k • w := by
        intro y hy h_supp k
        by_contra h_ne
        apply h_none
        have hk : b w k ≠ 0 := fun hk_zero ↦ h_ne (by simp [hk_zero, h_supp k hk_zero])
        obtain ⟨u, hu, h_one, hu_supp⟩ := ih _ (h_elim w y k h_supp hk)
          (sub_mem (W.smul_mem _ hw) (W.smul_mem _ hy)) (sub_ne_zero.mpr (Ne.symm h_ne))
        exact ⟨u, hu, h_one, fun i hi ↦ hu_supp i (by simp [hi, h_supp i hi])⟩
      exact h_none (h_exists_pivot w hw hw₀ h_prop)
  -- Subtracting `b w k • u` from `w` gives an element of `W` of smaller support.
  intro w hw
  induction w using wf.induction with | _ w ih =>
    obtain rfl | hw₀ := eq_or_ne w 0
    · exact zero_mem _
    obtain ⟨u, ⟨huW, huW'⟩, ⟨k, hk⟩, h_supp⟩ := h_pivot w hw hw₀
    -- If `b w k = 0` then `1 = b u k = 0` in `A`, which would force `w = 0`.
    have hwk : b w k ≠ 0 := fun h_zero ↦
      hw₀ (by rw [← one_smul A w, ← hk, h_supp k h_zero, zero_smul])
    have h_diff : b u k • w - b w k • u ∈ W' :=
      ih _ (h_elim w u k h_supp hwk) (sub_mem (W.smul_mem _ hw) (W.smul_mem _ huW))
    rwa [hk, one_smul, sub_mem_iff_left _ (smul_mem _ _ huW')] at h_diff

/-- Let `ι` be finite and let `F` be a filter on `Gal(ℚ̄_p/ℚ_p)` with `nhds 1 ≤ F` (`hF`). Let the
subspace `W` of `ℂ_p ^ ι` be stable along `F` under `a ↦ (χ(g) ^ u i • g • a i)ᵢ` (`hW`). Suppose
that `W'` contains every vector `a` of `W` with coordinates in `ℚ̄_p` such that, for some `k`,
(a) `‖a i‖ ≤ 1`, (b) `a i = 0` whenever `u i ≠ u k`, (c) `a k = 1` and (d) each `a i` is fixed
along `F` (`h_pure`). Then `W ≤ W'`. -/
lemma New.Period.le_of_hodgeTate_stable {p : ℕ} [ThePrime p] {ι : Type*} [Finite ι]
    {F : Filter (Gp p)} (hF : nhds 1 ≤ F) (u : ι → ℤ) (W W' : Submodule ℂ_[p] (ι → ℂ_[p]))
    (hW : ∀ a ∈ W, ∀ᶠ g : Gp p in F, (fun i : ι ↦ (cyclotomicGp g ^ u i).val • g • a i) ∈ W)
    (h_pure : ∀ (a : ι → PadicAlgCl p) (k : ι), (↑) ∘ a ∈ W →
      -- (a) the coordinates are integral
      (∀ i : ι, ‖a i‖ ≤ 1) →
      -- (b) those of another weight than `u k` vanish
      (∀ i : ι, u i = u k ∨ a i = 0) →
      -- (c) the `k`-th one is `1`
      a k = 1 →
      -- (d) each is fixed by `g`, eventually along `F`
      (∀ i : ι, ∀ᶠ g : Gp p in F, g (a i) = a i) →
      (↑) ∘ a ∈ W') :
    W ≤ W' := by
  -- Apply `le_of_echelon`: for `v` as there, normalise by a coordinate `v k` of largest norm.
  refine le_of_echelon (Pi.basisFun ℂ_[p] ι).repr fun v hv hv₀ h_prop ↦ ?_
  have h_nonempty : Nonempty ι := (Function.ne_iff.mp hv₀).nonempty
  obtain ⟨k, h_max⟩ : ∃ k : ι, ∀ i : ι, ‖v i‖ ≤ ‖v k‖ := Finite.exists_max _
  have hk : v k ≠ 0 := fun hk_zero ↦ hv₀ <| funext fun i ↦ by simpa [hk_zero] using h_max i
  let w : ι → ℂ_[p] := fun i ↦ (v k)⁻¹ * v i
  have h_mem : w ∈ W := W.smul_mem _ hv
  -- The twisted conjugate of `w` lies in `W` with the same support, so is proportional to it; the
  -- factor is its `k`-th coordinate `χ(g) ^ u k`.
  have h_twist (i : ι) :
      ∀ᶠ g : Gp p in F,
        (cyclotomicGp g ^ u i).val • g • w i = (cyclotomicGp g ^ u k).val • w i := by
    filter_upwards [hW _ h_mem] with g hg
    -- `h_prop` for the twisted conjugate of `w`, at the coordinates `k` and `i`
    have h_supp (j : ι) : (Pi.basisFun ℂ_[p] ι).repr v j = 0 →
        (Pi.basisFun ℂ_[p] ι).repr (fun l ↦ (cyclotomicGp g ^ u l).val • g • w l) j = 0 := by
      simp +contextual [w]
    have h_coord : v k * ((cyclotomicGp g ^ u i).val • g • w i) =
        ((cyclotomicGp g ^ u k).val • g • w k) * v i := by
      simpa using congrFun (h_prop _ hg h_supp k) i
    rw [← mul_right_inj' hk, h_coord]
    simp [w, hk]
  -- By Tate's theorem the coordinates with `u i ≠ u k` vanish; the others are fixed, so
  -- algebraic by Ax's theorem.
  have h_zero (i : ι) (hi : u i ≠ u k) : w i = 0 :=
    tate_eq_zero_of_cyclotomicGp_twist hi (hF (h_twist i))
  have h_fixed (i : ι) : ∀ᶠ g : Gp p in F, g • w i = w i := by
    by_cases hi : u i = u k
    · exact (h_twist i).mono fun g hg ↦ isSMulRegular _ _ (by simpa only [hi] using hg)
    · simp [h_zero i hi]
  choose a ha using fun i ↦ exists_algebraic_of_fixed_near_one (hF (h_fixed i))
  -- Restate these facts for the algebraic vector `a`.
  have ha_mem : ((↑) ∘ a : ι → ℂ_[p]) ∈ W := by
    simpa only [funext ha, Function.comp_def] using h_mem
  have ha_fixed (i : ι) : ∀ᶠ g : Gp p in F, g (a i) = a i := by
    simpa only [ha, smul_coe_Cp, coe_inj] using h_fixed i
  have h_one : a k = 1 := coe_inj.mp (by simp [← ha, w, hk, coe_one])
  have h_norm (i : ι) : ‖a i‖ ≤ 1 := by simp [← norm_coe (a i), ← ha, w, field, h_max]
  have h_weight (i : ι) : u i = u k ∨ a i = 0 :=
    (eq_or_ne (u i) (u k)).imp_right fun hi ↦ by simpa only [ha, coe_eq_zero_iff] using h_zero i hi
  refine ⟨(↑) ∘ a, ⟨ha_mem, h_pure a k ha_mem h_norm h_weight h_one ha_fixed⟩, ⟨k, ?_⟩, ?_⟩
  · simp [h_one, coe_one]
  · simp +contextual [← ha, w]

end Elimination

/-!
## The filtration of B_dR and its Galois invariants

The relevant subgroup of `Gal(ℚ̄_p/ℚ_p)` is the image of `j = toGp : Γ → Gp p`, and K is
`New.Period.localFieldOf Γ`.
-/

namespace New.Period

variable {p : ℕ} [ThePrime p] (Γ : Type*) [Group Γ] [𝒥 : OverGp Γ p] {m n : ℤ} {x : BdR}
  {y : BdRPlus}

/-- Ax–Sen–Tate: if `j : Γ → G_p` has open image, an element of `ℂ_p` is fixed by every `j(g)` if
and only if it lies in the subfield `K` of `ℚ̄_p` fixed by that image. -/
lemma forall_smul_eq_iff_mem_localFieldOf {x : ℂ_[p]} :
    (∀ g : Γ, 𝒥.toGp g • x = x) ↔ ∃ a ∈ localFieldOf Γ, x = a := by
  constructor
  · intro hx
    -- by Ax's theorem `x` is algebraic
    have h_near : ∀ᶠ g : Gp p in Filter.map toGp (nearOne Γ), g • x = x := by simp [hx]
    obtain ⟨a, rfl⟩ := exists_algebraic_of_fixed_near_one (nhds_one_le_map_nearOne Γ h_near)
    exact ⟨a, by simpa [smul_coe_Cp] using hx, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    simpa [smul_coe_Cp] using ha

open _root_.GRHReadable.New.Period.BdRPlus _root_.Algebra _root_.IsDiscreteValuationRing _root_.IsFractionRing _root_.Submodule _root_.algebraMap

/-! ### Galois action and invariants -/

/-- An element `g` of `G_p` acts on `tᵏ` by `χ(g) ^ k`, for every integer `k`. -/
lemma smul_tUnit_zpow (g : Gp p) (k : ℤ) :
    g • ((tUnit ^ k : BdRˣ) : BdR) =
      ((cyclotomicGp g ^ k : ℤ_[p]ˣ) : ℤ_[p]) • ((tUnit ^ k : BdRˣ) : BdR) := by
  -- `g • t = χ(g) • t`, raised to a nonnegative or a negative power
  cases k <;>
    simp [smul_tPeriod, mul_pow, mul_comm, ← IsScalarTower.algebraMap_apply, tUnit, smul_def']

/-- Let `j = toGp : Γ → Gal(ℚ̄_p/ℚ_p)` have open image (`OverGp Γ p`, `p` prime) and let
`K = localFieldOf Γ` be the subfield of `ℚ̄_p` fixed by `j(Γ)`. If `x ∈ B_dR` and `j(g) • x - x`
lies in the B_dR⁺-submodule `S` of B_dR for every `g`, then `x - a ∈ S` for some `a ∈ K`. This is a
B_dR form of the Ax–Sen–Tate theorem; the case `S = 0` says that every element of B_dR fixed by
`j(Γ)` lies in `K`. -/
lemma BdR.exists_sub_mem_of_smul_sub_mem (S : Submodule BdRPlus BdR) {x : BdR}
    (hx : ∀ g : Γ, toGp g • x - x ∈ S) :
    ∃ a : localFieldOf Γ, x - a.val ∈ S := by
  -- Suppose no `x - a`, `a` in the fixed field, lies in `S`. Then each `x - a` is a unit of
  -- `BdRPlus` with residue in the fixed field (`h_sub_eq_unit`). Take `a = 0`, then `a` the
  -- residue of `x`: the unit `x - a` has residue `0`.
  by_contra! hS
  have h_smul_tPeriod_zpow (g : Gp p) (k : ℤ) :
      ((g • tPeriod : BdRPlus) : BdR) ^ k = (cyclotomicGp g ^ k).val • ↑tPeriod ^ k := by
    simpa [tUnit] using smul_tUnit_zpow g k
  have h_sub_eq_unit (a : localFieldOf Γ) :
      ∃ u : BdRPlusˣ, x - a.val = u.val ∧ ∃ b ∈ localFieldOf Γ, thetaBdR u = .coe' b := by
    have ha_fix : ∀ g : Γ, toGp g • (a.val : BdR) = a.val := by
      simpa using (mem_localFieldOf (Γ := Γ)).mp a.property
    -- `BdRPlus` is a discrete valuation ring with uniformiser `t = tPeriod`: `x - a = u tⁿ`.
    obtain ⟨n, u, hu⟩ : ∃ (n : ℤ) (u : BdRPlusˣ), x - a.val = u • (tPeriod : BdR) ^ n :=
      exists_units_eq_smul_zpow_of_irreducible prime_tPeriod.irreducible
        (S.zero_mem.ne_of_notMem (hS a)).symm
    -- As `g x - x = (χ(g)ⁿ g u - u) tⁿ` is in `S` and `u tⁿ` is not, the bracket is no unit.
    have h_nonunit (g : Γ) :
        ¬ IsUnit ((cyclotomicGp (toGp g) ^ n).val • toGp g • u.val - u) := by
      intro h_unit
      apply hS a
      rw [hu]
      refine S.smul_mem u ((S.smul_mem_iff_of_isUnit h_unit).mp ?_)
      have h_diff : toGp g • x - x =
          ((cyclotomicGp (toGp g) ^ n).val • toGp g • u.val - u) • (tPeriod : BdR) ^ n := by
        simp [h_smul_tPeriod_zpow, ha_fix, ← sub_smul, smul_distrib_smul,
          smul_algebra_smul_comm, eq_add_of_sub_eq hu, ← smul_assoc, Units.smul_def]
      simpa only [h_diff] using hx g
    have h_res (g : Γ) :
        (cyclotomicGp (toGp g) ^ n).val • toGp g • thetaBdR u = thetaBdR u := by
      simpa [sub_eq_zero, smul_def'] using h_nonunit g
    -- Tate: the residue of `u` is not zero, so `n = 0`. Ax: it then lies in the fixed field.
    have h_near : ∀ᶠ g : Gp p in Filter.map toGp (nearOne Γ),
        (cyclotomicGp g ^ n).val • g • thetaBdR u = (cyclotomicGp g ^ (0 : ℤ)).val • thetaBdR u :=
      Filter.eventually_map.mpr (.of_forall fun g ↦ by simpa using h_res g)
    obtain rfl : n = 0 := by
      by_contra hn
      exact isUnit_iff.mp u.isUnit
        (tate_eq_zero_of_cyclotomicGp_twist hn (nhds_one_le_map_nearOne Γ h_near))
    have h_res_fixed : ∀ g : Γ, toGp g • thetaBdR u = thetaBdR u := by simpa using h_res
    refine ⟨u, ?_, (forall_smul_eq_iff_mem_localFieldOf Γ).mp h_res_fixed⟩
    simpa [Units.smul_def, smul_def'] using hu
  obtain ⟨u, hu, a, ha, h_res⟩ := h_sub_eq_unit 0
  obtain ⟨v, hv, -⟩ := h_sub_eq_unit ⟨a, ha⟩
  have h_unit : IsUnit (u.val - algebraMap (PadicAlgCl p) BdRPlus a) :=
    ⟨v, IsFractionRing.injective _ BdR (by simp [← hu, ← hv, ← IsScalarTower.algebraMap_apply])⟩
  simpa [h_res] using isUnit_iff.mp h_unit

end New.Period
end GRHReadable
end


