-- Prove2me | Definitions.hex_2b.hex_8e.Def_GRHReadableT046
-- name    : GRHReadableT046
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:15:37.242471+00:00
-- url     : https://prove2.me/theorems/2b8e7964-b2cf-5885-8cb0-cbc1f99620fd
-- title:
--   Definitions bundle GRHReadableT046 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 119 declarations of that development: 44 definitions, 4 inductive types or structures, 6 instances and 65 theorems. The definitions and types are `GRHReadable.New.Filling`, `GRHReadable.New.Filling.Classes`, `GRHReadable.New.Filling.G`, `GRHReadable.New.Filling.GFin`, `GRHReadable.New.Filling.IsResidueDomain`, `GRHReadable.New.Filling.M`, `GRHReadable.New.Filling.ResidueGL`, `GRHReadable.New.Filling.adelicToFin`, `GRHReadable.New.Filling.adelicToInf`, `GRHReadable.New.Filling.basisScale`, `GRHReadable.New.Filling.basisScaleGL`, `GRHReadable.New.Filling.classCutoff`, `GRHReadable.New.Filling.classRep`, `GRHReadable.New.Filling.classUnipotent`, `GRHReadable.New.Filling.classUnipotent₀`, `GRHReadable.New.Filling.frameProducts`, `GRHReadable.New.Filling.frameScaleSq`, `GRHReadable.New.Filling.ideleM`, `GRHReadable.New.Filling.inclHFin`, `GRHReadable.New.Filling.latticeBasis`, `GRHReadable.New.Filling.latticeMiddle`, `GRHReadable.New.Filling.latticeStabilizer`, `GRHReadable.New.Filling.levelMultiples`, `GRHReadable.New.Filling.principalLevel`, `GRHReadable.New.Filling.ratMiddle`, `GRHReadable.New.Filling.ratToAdelic`, `GRHReadable.New.Filling.ratToFin`, `GRHReadable.New.Filling.ratToInf`, `GRHReadable.New.Filling.ratTriangle`, `GRHReadable.New.Filling.realM`, `GRHReadable.New.Filling.reducedIndicator`, `GRHReadable.New.Filling.reducedPoints`, `GRHReadable.New.Filling.reduction`, `GRHReadable.New.Filling.selfDualChar`, `GRHReadable.New.Filling.toLatticeBasis`, `GRHReadable.New.Filling.translateByClassReps`, `GRHReadable.New.Fock.pairHom`, `GRHReadable.New.Lift.KummerChart`, `GRHReadable.New.Lift.KummerChart.IsChartFor`, `GRHReadable.New.Lift.KummerChart.IsUnramified` and 8 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.SemilocalProducts`, `Lib.Adelic.AutomorphicForms.Basic`, `Lib.Adelic.Reduction.FiniteVolume`, `Lib.Adelic.Reduction.FirstMinimumShortBases`, `Lib.Adelic.Unitary.RationalPoints`, `Lib.ClassField.Global.AlbertBrauerHasseNoether`, `Lib.ClassField.Global.ArtinMap`, `Lib.ClassField.Global.ArtinReciprocity`, `Lib.ClassField.Global.ExistenceTheorem`, `Lib.ClassField.Places.DecompositionCompletion`, `Lib.GaloisRep.Main.SelmerModules`, `Lib.General.NumberTheory.CoefficientRings`, `Lib.PadicHodge.Crystalline.FixedRatios`, `Lib.PadicHodge.Crystalline.HodgeTateForms`, `Lib.PadicHodge.Crystalline.HodgeTateJumps`, `Lib.PadicHodge.Crystalline.Regularity`, `Lib.PadicHodge.Kisin.KummerChartExistence`, `Lib.Weil.Construction.AdelicRepresentation`, `Lib.Weil.Fock.OscillatorPair`, `Lib.Weil.MixedModel.SchwartzBruhat`, `New.Spanning.Unfolding.Setup`.
--
--   **Imports.** It imports the bundles `GRHReadableT032`, `GRHReadableT033` and `GRHReadableT034` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT061`, `GRHReadableT062`, `GRHReadableT063`, `GRHReadableT064`, `GRHReadableT065`, `GRHReadableT066`, `GRHReadableT067`, `GRHReadableT068`, `GRHReadableT070`, `GRHReadableT071`, `GRHReadableT072`, `GRHReadableT074` and `GRHReadableT075`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_8e.hex_87.Def_GRHReadableT032
import Definitions.hex_ad.hex_90.Def_GRHReadableT033
import Definitions.hex_98.hex_7a.Def_GRHReadableT034

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.FiniteVolume
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adelic reduction theory, Mahler's criterion and finite volume of the arithmetic quotient

This file develops reduction theory for `GL_n` over the adeles: every adelic frame `y` has a
rational basis `Y` such that `y⁻¹ Y` lies in one fixed compact set after its columns are scaled by
powers of `2` at the infinite places. For a hermitian space `V` (`New.Space`), a weighted Haar
measure on the adelic unitary group `G` computes integrals over `[G] = V.Γ \ G`.

## Main definitions and results

* `New.Core.exists_isCompact_profileBases`: one compact set `M` bounds a reduced basis at every `y`.
* `New.exists_isBoundedDualBasis`: Mahler's criterion for frames of forms that may vary. The
  criterion for the unitary group of one space is `New.Space.mahler_criterion` in
  `Lib.Adelic.Reduction.DefiniteClassSums`.
* `New.Space.quotMeasure`: for a space `V` with rational points `New.Space.Γ`, the measure
  `Subgroup.quotMeasure` on `G` for counting measure on `Γ`. It integrates `Γ`-invariant functions
  over `[G] = Γ \ G`.
* `New.Space.lintegral_encard_ne_top`: the count of rational `n × t` matrices is integrable over
  `V.Γ \ G` if `2 t < n`.
* `New.Space.isFiniteMeasure_quotMeasure`: finite volume, the case `t = 0`.

Notions from other files:
* `New.𝔸`: the ring `ℂ ^ f × 𝔸_f`, one copy of `ℂ` for each infinite place of `E` times the finite
  adeles. It is the adele ring of `E` when `E` is totally complex; `New.toAdele` embeds `E` in it.
* `New.ideleAbs`: the module (adelic absolute value) of an idele.
* `New.Core.twoAtInfinity`: the idele of `E` that is `2` at all infinite places and `1` at the
  finite places.
* `New.Core.profileBases M x y`: the `Y` in `GL_n(E)` with `y⁻¹ Y (D x)⁻¹ ∈ M`, where
  `D x = New.Core.dyadicDiag x` is diagonal with entries `twoAtInfinity E ^ x i`. The integer vector
  `x` is called the profile of such a basis.
* `New.Space`: a matrix `J` over `E` and a point `x` in `GL_n(𝔸)` with `xᴴ J x` equal to `diag s` at
  the infinite places, for signs `s`, and `1` at the finite places.

## Relation to the literature

Known results: reduction theory for adele groups (the compactness criterion of Mahler and Godement,
finite covolume) and Weil's convergence criterion. Finite volume is proved here only for unitary
groups over CM fields, by counting reduced bases, and Weil's criterion only when twice the number of
vectors is below the rank. The adelic Minkowski theorems come from
`Lib.Adelic.Reduction.MinkowskiTheorems`, with crude explicit constants. Source: A. Borel, Some
finiteness properties of adele groups over number fields, Publ. IHES 16 (1963), 4.5-5.8; A. Weil,
Sur la formule de Siegel dans la théorie des groupes classiques, Acta Math. 113 (1965), Prop. 8;
Bombieri-Vaaler, On Siegel's lemma, Invent. Math. 73 (1983).

For the adelic points of unitary groups and their Haar measures, see
`Lib.Adelic.Unitary.WeakApproximation`.
-/

/-! ## Reduced rational bases in a compact set of adelic matrices -/

/-!
## Mahler's criterion for frames of varying forms

Let an adelic frame `y` of a rational form `J` have its Gram matrix in a compact set. Take the
basis dual to a reduced basis at `y` (`New.Core.exists_isCompact_profileBases`), with some of its
columns set to zero. This matrix is bounded at `y` and has one of finitely many Gram matrices
(`New.exists_isBoundedDualBasis`).
-/

/-!
## Haar measure on the adelic unitary group and integration over [G]

The `volume` on the adelic unitary group `New.G` is a Haar measure: `G` is a product whose first
factor `GInf` carries a product (pi) Haar measure, and `volume` on `G` is the product measure.
-/

section GroupMeasure

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.NumberField

namespace New

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ}

/-- The measure on `G E s` that computes integrals over the quotient `V.Γ \ G E s` by the rational
points of the space `V`: Haar measure weighted by a cutoff for counting measure on `V.Γ`, chosen so
that integrating `∑ γ : V.Γ, F (γ • g)` against it gives `∫⁻ F` for `volume`. -/
noncomputable abbrev Space.quotMeasure {E : Type} [Field E] [CMType E]
    (V : Space E n s) : Measure (G E s) :=
  V.Γ.quotMeasure

end New

end GroupMeasure

/-! ## Finite volume of [G] and integrability of counts of rational matrices -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.RationalPoints
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Rational points and vectors of spaces under sums, moves and block embeddings

Elementary facts on adelic unitary groups and hermitian spaces.

* `New.U.mem_range_sum_left`, `New.U.mem_range_sum_right`: which unitary matrices for a block
  diagonal form come from one block.
* `New.Space.mem_Gamma_iff_range`: `g` is a rational point iff `x g x⁻¹` has rational entries.
* `New.Space.witt`: Witt's theorem for the form of a space.
* `New.Space.stdForm_vecAtPoint`: in the coordinates of the point, the form `J` becomes
  `New.stdForm`.

A space `V` (`New.Space`) is a rational matrix `J` with an adelic point `x` such that `xᴴ J x` is
the standard form of signs `s`; `New.G E s` is the adelic unitary group of that form. Rational
unitary matrices and rational vectors are read in these coordinates by `V.ratEmbed γ = x⁻¹ γ x`,
with image `V.Γ`, and `V.vecAtPoint y = x⁻¹ y`.

Notions from other files:
* `New.G`: The adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places; `g.adeleMatrix` is the adelic matrix of `g`.
* `New.Space.sum`, `New.Space.reindex`, `New.Space.move`: the block diagonal sum of two spaces, the
  relabelling of the indices, and the space `(J, x a)` for `a` in G.
* `New.signedSpace`: the standard space with matrix diag(s), defined when E has a primitive 5040th
  root of unity (`New.HasPrimitiveRoot5040`).

## Relation to the literature

Witt's extension theorem for hermitian forms is classical; `New.Space.witt` is its matrix form
`New.witt` applied to the matrix of a space.
-/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Topology

namespace New

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ}

/-! ### Block embeddings and continuity -/

namespace Space

variable {E : Type*} [Field E] [CMType E] (V : Space E n s) (W : Space E m t)

/-! ### Rational points and vectors of a space -/

/-! ### Sums, relabelling and moves -/

attribute [local simp] _root_.GRHReadable.New.Space.mem_Gamma_iff_range
/-- The rational embedding of a block sum of spaces sends `diag(γ₁, γ₂)` to the block diagonal sum
of the images of `γ₁` and `γ₂`. -/
lemma sum_ratEmbed (γ : U V.J × U W.J) :
    (V.sum W).ratEmbed (U.sum rfl γ) = G.sum (V.ratEmbed γ.1, W.ratEmbed γ.2) := by
  apply G.ext_adeleMatrix
  -- The ascription identifies `(V.sum W).J` with the block diagonal matrix of `V.J` and `W.J`.
  calc _ = (V.sum W).x⁻¹ * (U.sum rfl γ : U (V.sum W).J).val.val.map toAdele * (V.sum W).x :=
        adeleMatrix_ratEmbed _ _
    _ = _ := by simp [sum, blockGL, U.sum, fromBlocks_map, fromBlocks_multiply,
      adeleMatrix_ratEmbed]

end Space

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.FirstMinimumShortBases
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Transference, first minima and short bases of lattices of hermitian spaces

Minkowski's bound and weak transference in a Euclidean space `E` of dimension `m` give short vectors
and a covering radius for a subgroup `Λ` whose dual has no nonzero vectors shorter than `ρ > 0`. For
a hermitian space `V` with a point, the lattice of `V` defines a first minimum, cut off at `1`, and
a height on the adelic unitary group, against which growth and decay are measured.

## Main definitions and results

* `New.weak_transference`: if `m ≥ 1`, `Λ` has a nonzero vector shorter than `2 m / ρ`.
* `New.weak_transference_covering_radius`: every vector is within `m ^ 2 / ρ` of `Λ`.
* `New.Space.archCoords`, `New.Space.firstMinimum`, `New.Space.height`: the archimedean coordinates
  of a rational vector, the first minimum of the lattice cut off at `1`, and the inverse of the
  first minimum of the moved space `V.move g`, the height at `g`.
* `New.Space.IsModerate`, `New.Space.IsRapid`: moderate growth and rapid decay against the height.
* `New.Space.form_eq_zero_of_norm_mul_lt_one`, `New.Space.firstMinimum_move_eq_one`,
  `New.Space.firstMinimum_pos`: lattice vectors whose lengths have product below `1` are orthogonal;
  the minimum is `1` in a definite space, and positive in any space as the lattice is discrete. The
  comparison of heights on `Γ g Ξ` for compact `Ξ` is `New.Space.exists_height_le_mul` in
  `Lib.Adelic.AutomorphicForms.Basic`.
* `New.Space.exists_short_basis`: the lattice contains a basis of vectors of length at most a
  constant over the first minimum.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over a CM field E (class
  `CMType E`) and x in GL_n(𝔸) with xᴴJx equal to diag(s) at the infinite places and 1 at the finite
  places; `V.move g` is (J, xg).
* `New.G`: the adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places.
* `New.Space.vecAtPoint`: for a space (J, x), the adelic coordinates x⁻¹y of a vector y in E^n.
* `New.Space.baseLattice`: for a space (J, x), the lattice E^n ∩ x_f Ô^n, as an additive subgroup of
  E^n.
* `New.Space.sum`: for spaces V, W with signs s, t, the space with concatenated signs whose matrix
  and point are the block diagonal sums of those of V and W.

## Relation to the literature

Known result: Transference theorem for the covering radius of a lattice against its dual's first
minimum. The constant here is m squared in dimension m, where the sharp forms have a constant linear
in m. The result holds for any subgroup of a Euclidean space whose dual has no short nonzero vector,
and is proved by projecting along a short vector. Source: Lagarias-Lenstra-Schnorr, Korkin-Zolotarev
bases and successive minima of a lattice and its reciprocal lattice, Combinatorica 10 (1990); sharp
forms in Banaszczyk, Math. Ann. 296 (1993), and Miller-Stephens-Davidowitz, Kissing numbers and
transference theorems from generalized tail bounds, SIAM J. Discrete Math. 33 (2019).

See also `Lib.Adelic.AutomorphicForms.Cuspidality` and `Lib.Adelic.Reduction.FiniteVolume`.
-/

noncomputable section

/-!
## Weak transference: Minkowski's bound and the covering radius

Geometry of numbers in a Euclidean space `E` of dimension `m`, for a subgroup `Λ` whose dual has no
nonzero vectors shorter than `ρ > 0`. This hypothesis forces `Λ` to span `E`, but `Λ` need not be
discrete.
-/

/-!
## Dilations, first minimum, height, moderate and rapid functions

* `New.dilationGroup`: pairs `(g, c)` of a unitary matrix `g` and a unit `c` such that `g` scales
  the columns of a matrix `A` by `c` and satisfies `wᴴ J (g v) = wᴴ J v` for `v`, `w` orthogonal to
  `A`, that is, acts trivially on the orthogonal complement modulo its radical.
-/

section Height

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix

namespace New

variable {n : Type _} [Fintype n] [DecidableEq n]
  {R : Type _} [CommRing R] [StarRing R] {m : Type _} (A : Matrix n m R)
  {E : Type*} [Field E] [CMType E]

namespace Space

variable {s : n → ℤˣ} (V : Space E n s)

/-- The set of vectors `y` of the lattice `V.baseLattice` whose length `‖V.archCoords y‖` is at most
`r`. -/
abbrev latticeBall (r : ℝ) : Set (n → E) := {y ∈ V.baseLattice | ‖V.archCoords y‖ ≤ r}

/-- The height `ht(g) = 1 / λ`, with `λ` the first minimum cut off at 1 (`New.Space.firstMinimum`)
of the moved space `V.move g`. -/
def height (g : G E s) : ℝ := (V.move g).firstMinimum⁻¹

end Space

end New

end Height

/-!
## The first minimum: bounds, positivity, orthogonality of short vectors

A space `V` (`New.Space`) with point `x` gives a lattice `New.Space.baseLattice` in `E ^ n` and a
length `‖V.archCoords y‖` (`New.Space.archCoords`), from the finite and the infinite part of the
coordinates `x⁻¹ y` (`New.Space.vecAtPoint`) respectively.

* `New.Space.form_eq_zero_of_norm_mul_lt_one`: lattice vectors with product of lengths below `1` are
  orthogonal, as the value of the form is an algebraic integer (`New.Space.isIntegral_form`) that
  is small at every infinite place (`New.Space.norm_form_le_norm_archCoords_mul`).
-/

section FirstMinimum

open _root_.EuclideanSpace _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.ComplexOrder _root_.Matrix.Norms.L2Operator _root_.Prod

namespace New.Space

variable {E : Type*} [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]
variable {s : n → ℤˣ} {V : Space E n s}
variable {m : Type*} [Fintype m]

/-! ### The first minimum and comparison of lengths -/

/-! ### Lower bounds for the first minimum -/

variable (V) in
/-- The lattice of `V` is discrete: only finitely many of its vectors have length at most `r`. -/
lemma finite_latticeBall (r : ℝ) : (V.latticeBall r).Finite := by
  -- The coordinates of these vectors lie in a compact box, and `E ^ n` is discrete in `𝔸 ^ n`.
  let box : Set (n → 𝔸 E) := Set.univ.pi fun _ ↦ Metric.closedBall 0 r ×ˢ Ô E
  have h_box : IsCompact box :=
    isCompact_univ_pi fun _ ↦ (isCompact_closedBall 0 r).prod isCompact_Ô
  have h_finite : (V.vecAtPoint ⁻¹' box).Finite :=
    isCovolOneLattice_ratVectors.finite_preimage (h_box.preimage_smul V.x⁻¹)
  refine h_finite.subset fun y ⟨h_mem, h_le⟩ i _ ↦ ⟨?_, h_mem i⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonempty]
  exact fun w ↦ (PiLp.norm_apply_le (V.archCoords y) (w, i)).trans h_le

/-- A nonzero rational vector has positive length. -/
lemma norm_archCoords_pos {y : n → E} (hy_ne : y ≠ 0) : 0 < ‖V.archCoords y‖ := by
  refine norm_pos_iff.2 fun h_zero ↦ hy_ne ?_
  exact eq_zero_of_vecAtPoint_fst_eq_zero (w := Classical.ofNonempty)
    (funext fun i ↦ show V.archCoords y (Classical.ofNonempty, i) = 0 by simp [h_zero])

/-- The first minimum of `V`, cut off at `1`, is positive. -/
lemma firstMinimum_pos : 0 < V.firstMinimum := by
  -- By discreteness only finitely many lengths are at most `1`. Let `l` be the least of `1` and
  -- the nonzero ones among them.
  let S : Set ℝ := insert 1 ((fun y : n → E ↦ ‖V.archCoords y‖) '' {y ∈ V.latticeBall 1 | y ≠ 0})
  have hS : S.Finite := (((V.finite_latticeBall 1).sep _).image _).insert 1
  obtain ⟨l, hl_mem, hl_least⟩ := Set.exists_min_image S id hS (Set.insert_nonempty _ _)
  have hl_pos : 0 < l := by
    obtain rfl | ⟨y, ⟨-, hy_ne⟩, rfl⟩ := hl_mem
    exacts [one_pos, norm_archCoords_pos hy_ne]
  have hl_one : l ≤ 1 := hl_least 1 (Set.mem_insert _ _)
  refine hl_pos.trans_le (le_firstMinimum_iff.2 ⟨hl_one, fun y hy hy_ne ↦ ?_⟩)
  obtain h_short | h_long := le_total ‖V.archCoords y‖ 1
  · exact hl_least _ (Set.mem_insert_of_mem _ ⟨y, ⟨⟨hy, h_short⟩, hy_ne⟩, rfl⟩)
  · exact hl_one.trans h_long

end New.Space

end FirstMinimum

/-!
## Short bases of lattices by transference

The lattice `L` of a hermitian space `V` contains a basis of `E ^ n` whose lengths are bounded by a
constant over the first minimum. For a nonzero `d` in the different, the dual of `2 d⁻¹ L` has no
nonzero vector shorter than the first minimum, as `L` is unimodular. So transference applies to
`2 d⁻¹ L`.
-/

/-! ## The first minimum of the lattice of an orthogonal sum of spaces -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.SemilocalProducts
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Products of completions at finite sets of places and approximation of adeles by elements of E

Let `S` be a finite set of finite places of the number field `E`. The ring `New.LocProd S` is the
product of the completions `E_w` for `w ∈ S`, and `O` is the product of their rings of integers. The
file relates `New.LocProd S` to the finite adeles through the projection `New.evalPlaces S` and the
extension by zero `New.adeleOfLocal S`. It computes the projection of Haar measure and the
generalized index of an element of `New.LocProd S`, and it bounds the zeta function of `O`. For a CM
field `E` and `S` stable under conjugation it defines the involution of `New.LocProd S`.

## Main definitions and results

* `New.exists_principal_near_of_mem_differentIdeal`: approximation of an adele by an element of `E`.
* `New.integralOff`, `New.locProd_O_eq_map_evalPlaces`, `New.map_evalPlaces_restrict_volume`: the
  adeles integral off `S`, and the effect of the projection `New.evalPlaces S` on the integral
  adeles `New.Ô E` and on Haar measure.
* `New.idealZeta_locProd_le`, `New.genIndex_eq_inv_prod_norm`, `New.sqrt_genIndex_le_prod_norm`: the
  zeta function of `O` and the generalized index.

Notions from other files:
* `𝔸f E`, `New.Ô E`: the finite adeles of `E` and the subring of those integral at every place.
* `New.LocField w`, `New.LocInt w`: the completion `E_w` at the finite place `w` and its integers.
* `New.genIndex a`: the inverse of the factor by which the unit `a` scales Haar measure, and `0` if
  `a` is not a unit.
* `Φ w`: the chosen complex embedding of `E` at the infinite place `w`, given by
  `New.PlaceEmbedding E`, which is part of `New.CMType E`.
* `New.HasPrimitiveRoot5040 E`: the CM field `E` contains a primitive `5040`-th root of unity.

## Relation to the literature

Known; see `Lib.Adelic.Adeles.Basic` for sources.
-/

noncomputable section

/-!
## Effective approximation of adeles by elements of E

`New.exists_principal_near_of_mem_differentIdeal`: every adele of the CM field `E` differs from an
element of `E` by an adele that is integral at the finite places and of explicitly bounded size at
the infinite ones. The bound comes from the covering radius of the dual of the lattice `𝓞 E`.
-/

namespace New

/-!
## Projection to finitely many places and extension by zero

For a finite set `P` of finite places, `New.evalPlaces P` sends a finite adele to its components in
the product `New.LocProd P` of the completions at `P`, and `New.adeleOfLocal P` extends such
components by zero. Both are continuous, `evalPlaces P ∘ adeleOfLocal P` is the identity
(`New.evalPlaces_adeleOfLocal`), and `adeleOfLocal P ∘ evalPlaces P` is multiplication by the
idempotent `New.idem P` (`New.adeleOfLocal_evalPlaces`).
-/

/-!
## Measure, zeta function and generalized index of the product of completions

Here `O` is the subring `New.SemilocalField.O` of `New.LocProd S`, the product of the rings of
integers; it is compact, open and of volume one. The units of `New.LocProd S` embed openly into
`New.LocProd S` (`IsOpenUnits`). For `S` stable under conjugation, `New.LocProd S` has a continuous
involution, and `O` satisfies `New.IsAdelic` under `New.HasPrimitiveRoot5040 E`: it is open,
compact, stable under `star` and a valuation pair, and it contains a skew unit and an element of
norm `-1`.
-/

section SemilocalPlace

open _root_.GRHReadable.New.Filling _root_.NumberField _root_.NumberField.FinitePlace _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Valued _root_.Pi _root_.MeasureTheory.Pi _root_.Pointwise _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.Floors _root_.ENNReal _root_.GRHReadable.Function _root_.Function _root_.Pi.Function _root_.GRHReadable.Finset _root_.Finset

variable {E : Type} [Field E] [NumberField E] (S : Finset (FinPlace E))

/-! ### Zeta function and measure -/

/-! ### The generalized index and the product formula -/

/-! ### The involution -/

variable {S} in
lemma star_mem_of_starStable [IsCMField E] [hS : S.StarStable] {w : FinPlace E} (hw : w ∈ S) :
    star w ∈ S :=
  hS.out w hw

variable [IsCMField E] [S.StarStable]

/-- The involution of `LocProd S`: the component of `star x` at `w` is the conjugate of the
component of `x` at `star w`. -/
instance instStarRingLocProd : StarRing (LocProd S) :=
  starRingOfInvolution
    (.pi fun w ↦ (conjLoc (star_star w.val)).comp
      (evalRingHom _ (⟨star w.val, star_mem_of_starStable w.prop⟩ : S)))
    fun x ↦ by
      obtain ⟨y, rfl⟩ : ∃ y : 𝔸f E, evalPlaces S y = x := ⟨_, evalPlaces_adeleOfLocal S x⟩
      simp [funext_iff, ← finAdele_star_apply]

@[simp]
lemma star_evalPlaces (x : 𝔸f E) : star (evalPlaces S x) = evalPlaces S (star x) := rfl

end SemilocalPlace

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.Basic
attribute [-instance] _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Automorphic forms on adelic unitary groups, the Petersson product and rapid decay

This file studies functions on the adelic unitary group G = G_∞ × G_f of a hermitian space V over E
with signs s. Here Γ = `V.Γ` is its group of rational points, and `V.quotMeasure` is the measure for
integrals over Γ\G. The forms of type e (see `New.Space.IsForm` below) make up an inner product
space under the Petersson product and carry an action of G_f. The height `New.Space.height` is the
inverse of the first minimum `New.Space.firstMinimum`, cut off at `1`. Moderate growth and rapid
decay are measured against the height, and the rapidly decaying automorphic functions form a
subrepresentation. When Γ is cocompact, in particular when all signs of V are equal, every
automorphic function has rapid decay.

## Main definitions and results

* `New.Space.IsAutomorphic`: continuous, left Γ-invariant functions with a level.
* `New.Space.IsForm`: bounded automorphic functions that are fixed by convolution with a kernel e if
  e is integrable (for e not integrable this condition is empty). A form is bounded and measurable
  (`IsBoundedMeasurable`, which follows from bounded and continuous), hence lies in L²(Γ\G).
* `New.Space.Form`: the space of these forms, an inner product space under the Petersson product
  `New.Space.petersson`, with the action `New.Space.formRep` of G_f.
* `New.Space.rapidFunctions`: the automorphic functions of rapid decay form a subrepresentation.
* `New.Space.isRapid_of_isCocompact`: continuous Γ-invariant functions are rapid when Γ is
  cocompact.
* `New.Space.IsAutomorphic.mem_rapidFunctions`: automorphic functions are rapid when all signs are
  equal.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.Space.Γ`: for a space (J, x), the subgroup x^{-1} U(J)(E) x of G, the image of the rational
  unitary group.
* `New.GInf`: the archimedean unitary group G_∞ for signs s: one copy of the complex unitary group
  U(diag s) for each infinite place of E.
* `New.Space.IsModerate`, `New.Space.IsRapid`: |F| ≤ C·ht^B for some C and B; |F|·ht^B is bounded
  for every B.

## Relation to the literature

Known result: automorphic forms on unitary groups and their rapid decay. Cusp forms are treated in
`Lib.Adelic.AutomorphicForms.Cuspidality`.
-/

noncomputable section

/-!
## Automorphic functions, automorphic forms and the Petersson product

* `New.typeKernel`, `New.realConv`: the product kernel on G_∞ of given parameters, and right
  convolution over G_∞.
* `New.ThetaKernel`: the data of a kernel on the product of two groups that is invariant under the
  rational points; it is used for theta lifts of forms.
-/

section Defs

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Submodule

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s) (e : GInf E s → ℂ) (F F' : G E s → ℂ)

variable (E s) in
/-- The representation of G_f on complex functions on G by right translation. -/
abbrev finRightRep : Representation ℂ (Gf E n) (G E s → ℂ) :=
  (rightRegular ℂ (G E s) ℂ).comp (MonoidHom.inr (GInf E s) (Gf E n))

end New

end Defs

/-!
## Heights and rapidly decaying functions

* `New.Space.exists_height_le_mul`: the height changes by a bounded factor under rational points on
  the left and a compact set on the right.
-/

/-! ## Rapid decay on definite spaces -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.DecompositionCompletion
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instInfiniteFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isGalois_fixedFieldOf _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.DiscreteUnits.val_ofBase _root_.GRHReadable.New.DiscreteUnits.val_unitsRep _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_ofSplitPlace _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalAt_singleGL _root_.GRHReadable.New.evalAt_singleGL_of_ne _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.volume_LocInt _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.Valuation end GRHReadable.Valuation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Decomposition groups of places above p as Galois groups of local fields in ℚ̄_p

Let `Ω` be an algebraic closure of a number field `K` and `Γ` its Galois group. A place of `Ω` is a
valuation subring `A` of `Ω` (the type `ClosurePlace`), and `New.IsPlaceOver A v` says that it lies
over the prime `v` of `K`.

`New.decompGroup Γ A` is the stabiliser of `A`, `New.Gp p` is `Gal(ℚ̄_p/ℚ_p)`, and `New.intQpBar p`
is the valuation ring of `ℚ̄_p`. Every place above `p` is induced by an embedding `Ω → ℚ̄_p`, and
the decomposition group then embeds as an open subgroup of `New.Gp p`, acting as the Galois group
over the completion at `v`.

## Main definitions and results

* `New.Period.isLocalGalois_of_isOpenEmbedding`: let `j` be an open embedding of a group in
  `Gal(ℚ̄_p/ℚ_p)`. Then the group is the absolute Galois group of the subfield of `ℚ̄_p` fixed by
  the image of `j`.
* `New.exists_comap_intQpBar_eq`: every place of an algebraic closure of `ℚ` above `p` is induced by
  an embedding in `ℚ̄_p`.
* `New.IsCompletionEmb`: the decomposition group of `A` acts on `ℚ̄_p` as the Galois group over the
  completion at `v`, compatibly with an embedding `j : Ω → ℚ̄_p` that induces `A`.
* `New.IsPlaceOver.exists_isCompletionEmb`: such data exist for every place `A` of `Ω` over `v`.
* `New.IsPlaceOver.isLocalGalois_and_residueCard_eq_and_isUniformiser`: the fixed field is local
  (`New.IsLocalGalois`), with the same residue order, and uniformisers of `K` remain uniformisers.
* `New.IsPlaceOver.ramification_in_tower`: ramification index and residue degree in a finite
  extension of `K`.

Notions from other files:
* `New.IsLocalGalois Γ K A`: `Γ` acts as the profinite Galois group of the algebraically closed
  field `Ω` over `K` and stabilises the valuation ring `A`, and `A ∩ K` (`New.valRingBelow`) is a
  discrete valuation ring with finite residue field.
* `New.PadicField F p`: a normed field `F` that is a normed algebra over `ℚ_p`, not necessarily
  complete.
* `New.residueCard K A`: the number of elements of the residue field of the valuation ring of `K`
  induced by `A` (zero if infinite).
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.
* `New.ordRat K A`: the order normalised on `K`: a chosen additive f : Ω^× → ℚ with n f(x) = a
  exactly when x^n and π^a have equal valuation, for uniformisers π of `K`.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

namespace New

/-!
## Decomposition groups above p as open subgroups of the Galois group of ℚ_p
-/

/-!
## Places of number fields from p-adic embeddings

`New.placeOfEmb σ` is the prime induced by an embedding `σ`, and `New.LocField v` is the completion
at `v`.
-/

/-!
## The decomposition group as a local Galois group; orders and towers

For a map `x : G → M` with `x(gk) = x(g) + a(g)x(k)`, the zero set of `x` is a subgroup when `a` is
a monoid homomorphism (`New.cocycleKer`).

For a place `A` of `Ω` over the prime `v` of `K`, the field fixed by `decompGroup Γ A` is a local
field with the residue field of `v`.
-/

section DecompositionLocal

/-! ### Maps with the cocycle relation -/

variable {G : Type*} {R : Type*} {M : Type*} [Group G] [AddCommGroup M] {a : G → R} {x : G → M}

variable [Ring R] [Module R M]

namespace IsPlaceOver

open _root_.NumberField _root_.Pointwise _root_.Rat _root_.Units _root_.NumberField.Units _root_.GRHReadable.New.DiscreteUnits _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.WithZero _root_.GRHReadable.New.Cohomology _root_.IsLocalRing _root_.RingHom _root_.GRHReadable.Valuation _root_.Valuation

variable (Γ : Type*)
  {K : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {A : ClosurePlace} {v : FinPlace K}

/-! ### The decomposition field -/

/-- If A lies over v, the residue field of the field fixed by the decomposition group of A has
`v.q` elements, as many as that of v. -/
lemma residueCard_fixedFieldOf_decompGroup (h : IsPlaceOver A v) :
    residueCard (fixedFieldOf (decompGroup Γ A)) A = v.q := by
  obtain ⟨-, h_card, -⟩ := h.isLocalGalois_and_residueCard_eq_and_isUniformiser Γ
  exact h_card

/-- If A lies over v, the order on Ωˣ normalised on the field fixed by the decomposition group of A
agrees with the order normalised on K. -/
lemma ordRat_fixedFieldOf_decompGroup (h : IsPlaceOver A v) :
    ordRat (fixedFieldOf (decompGroup Γ A)) A = ordRat K A := by
  -- Both sides are chosen by a property quantified over uniformisers; the two properties agree.
  obtain ⟨π₀, hπ₀_val, hπ₀⟩ := h.exists_uniformiser Γ
  unfold ordRat
  congr! with f
  constructor
  · -- A uniformiser of `K` stays a uniformiser in the fixed field.
    exact fun hf π hπ ↦ hf _ (h.isUniformiser_map_fixedFieldOf_decompGroup Γ hπ)
  · -- A uniformiser `π` of the fixed field has the same valuation as the uniformiser `π₀` of `K`.
    intro hf π hπ
    have h_val : valuationVia K A π₀ = valuationVia (fixedFieldOf (decompGroup Γ A)) A π :=
      ((hπ _).mp hπ₀.valuationVia_lt_one).antisymm ((hπ₀ _).mp hπ.valuationVia_lt_one)
    rw [← h_val]
    exact hf π₀ (h.isUniformiser_iff.mpr hπ₀_val)

/-- If A lies over v, then Γ contains an arithmetic Frobenius at A: an element that stabilises A
and acts as x ↦ x ^ v.q modulo the maximal ideal of A (`IsFrob`). -/
lemma exists_isFrob (h : IsPlaceOver A v) : ∃ φ : Γ, IsFrob A v.q φ := by
  -- A Frobenius of the decomposition field, for its residue order `v.q`, is one in `Γ`.
  obtain ⟨φ, hφ⟩ :
      ∃ φ : decompGroup Γ A, IsFrob A (residueCard (fixedFieldOf (decompGroup Γ A)) A) φ :=
    (h.isLocalGalois_decompGroup Γ).frobenius_spec.left
  rw [h.residueCard_fixedFieldOf_decompGroup Γ] at hφ
  exact ⟨φ, hφ⟩

/-! ### The normalised order -/

variable {Γ}

/-- Let `K` be a number field inside the field `Ω` (the fixed algebraic closure of ℚ), `Γ` the
Galois group of `Ω/K`, and `A` a place of `Ω` over the prime `v` of `K`. For x in Kˣ, the order
at A, normalised on K, of the image `ofBase` of x in Ωˣ is minus the logarithm of the v-adic
valuation of x. -/
lemma ordRat_ofBase (h : IsPlaceOver A v) (x : Kˣ) :
    ordRat K A (ofBase Γ Ω (Additive.ofMul x)) = -(v.valuation K x).log := by
  -- With `π` a uniformiser and `a = -log (v x)`, the elements `x` and `π ^ a` have equal valuation.
  obtain ⟨π, hπ, h_unif⟩ := h.exists_uniformiser Γ
  set a : ℤ := -(v.valuation K x).log
  -- `v (π ^ a) = exp (-1) ^ a = exp (-a) = exp (log (v x)) = v x`.
  have h_val : v.valuation K x = v.valuation K (π ^ a) := by
    rw [map_zpow₀, hπ, ← exp_zsmul, _root_.smul_eq_mul, mul_neg_one]
    simp [a, exp_log]
  -- By `IsUniformiser.valuation_pow_eq_zpow_iff_mul_ordRat_eq` with exponent `1`, the order of `x`
  -- is `a`.
  have h_ord_eq :
      ((1 : ℕ) : ℚ) * ordRat (fixedFieldOf (decompGroup Γ A)) A (ofBase Γ Ω (.ofMul x)) = a := by
    apply (h_unif.valuation_pow_eq_zpow_iff_mul_ordRat_eq (h.isLocalGalois_decompGroup Γ) 1 a).mp
    -- `ofBase` is the map `K → Ω` on units, and the fixed field sits between `K` and `Ω`.
    have h_image : ((ofBase Γ Ω (.ofMul x) : DiscreteUnits Ω).toMul : Ω) = algebraMap K Ω x := rfl
    simpa [h_image, valuationVia, ← IsScalarTower.algebraMap_apply] using
      h.isEquiv.eq_iff.mpr h_val
  simpa [a, h.ordRat_fixedFieldOf_decompGroup Γ] using h_ord_eq

/-! ### Towers and generation of the decomposition group -/

end IsPlaceOver

end DecompositionLocal

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.ArtinMap
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.PeriodPair.IsIsogeny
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

namespace IsPlaceOver

/- `A` is a place of `Ω` over the finite place `v` of `K` (hypothesis `h`), `χ` a character of
`Γ`, `L ⊂ Ω` a finite Galois extension of `K`, and `U` the subgroup Gal(Ω/L) of `Γ`. -/
variable {A : ClosurePlace} {v : FinPlace K} (χ : QZChar Γ)
  {L : Type*} [Field L] [EmbeddedNumberField L] [Algebra K L]
  (h : IsPlaceOver A v) [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]
  (U : Subgroup Γ) [IsGalois K L] [IsScalarTower K L Ω] [Fact U.IsOpen] [IsProGalois U L Ω]

include h

/-! ### One place: splitting and the local symbol -/

variable {U}

/-- Let `A` be a place of `Ω` over `v`. The values of a character `χ` on the local symbols at `v`
are its values on the decomposition group of `A`. -/
lemma range_abelianLift_comp_artinAt :
    ((abelianLift χ).comp (New.artinAt Γ v)).range = (decompGroup Γ A).map (toHom χ) := by
  apply le_antisymm
  · -- The local symbol of `x` is the class of some `g` in the decomposition group.
    rintro _ ⟨x, rfl⟩
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (localArtin Γ A v x)
    have h_art : New.artinAt Γ v x = ((g : Γ) : TopologicalAbelianization Γ) :=
      h.artinAt_eq_of_localArtin_eq hg.symm
    refine ⟨g, g.property, ?_⟩
    rw [MonoidHom.comp_apply, h_art, toHom_eq_abelianLift]
  · -- `localArtin` has dense range, so it meets the open fibre of `χ` through `g`.
    rintro _ ⟨g, hg, rfl⟩
    let ψ : QZChar (decompGroup Γ A) := comap (subgroupIncl (decompGroup Γ A)) χ
    -- Every subset of `ℚ/ℤ` is open.
    have fibre_open : IsOpen (abelianLift ψ ⁻¹' {toHom χ g}) :=
      (continuous_abelianLift ψ).isOpen_preimage _ trivial
    have g_mem : (⟦⟨g, hg⟩⟧ : TopologicalAbelianization (decompGroup Γ A)) ∈
        abelianLift ψ ⁻¹' {toHom χ g} := by
      simp [ψ, QZChar.comap, toHom_eq_abelianLift, subgroupIncl]
    obtain ⟨x, hx : abelianLift ψ (localArtin Γ A v x) = toHom χ g⟩ :=
      h.denseRange_localArtin.exists_mem_open fibre_open ⟨_, g_mem⟩
    exact ⟨x, (h.abelianLift_artinAt χ x).trans hx⟩

/-- Let `A` be a place of `Ω` over `v`. A character `χ` kills all local symbols at `v` exactly when
it is trivial on the decomposition group of `A`. -/
lemma artinAt_trivial_iff_decompGroup_le :
    (∀ x : (LocField v)ˣ, abelianLift χ (New.artinAt Γ v x) = 1) ↔ decompGroup Γ A ≤ ker χ := by
  simp [← Subgroup.map_eq_bot_iff, ← h.range_abelianLift_comp_artinAt, Subgroup.eq_bot_iff_forall]

end IsPlaceOver

/-! ### The global Artin map -/

/- `χ` is a character of `Γ` and `L` a number field over `K`. -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.AlbertBrauerHasseNoether
attribute [-instance] _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Real place symbols, the second inequality and Albert–Brauer–Hasse–Noether

Let `K` be a number field and let `Γ` act as the Galois group of `Ω/K`, where `Ω` (`New.Ω`) is the
algebraic closure of `ℚ`. The first section treats complex conjugations in `Γ` and the symbols of
totally positive elements of `K`. The second section proves the second inequality for a Galois
extension `L / K`; the proof compares Dirichlet densities of primes of degree one. In the last
section `L` is the field cut out by a character `χ` of `Γ`; it treats local norms and Artin symbols,
proves Hasse's norm theorem in prime degree when the real places of `K` stay real in `L` and deduces
the Albert–Brauer–Hasse–Noether theorem.

## Main definitions and results

* `New.IsTotallyPositive.exists_resH2_cyclicClass_eq_zero`: the symbol of a totally positive `x`
  restricts to zero on an open subgroup containing every complex conjugation.
* `New.second_inequality`: for `L / K` Galois, an open subgroup `W` of the finite ideles that
  contains the totally positive principal ideles and the norms from `L` has index at most `[L : K]`.
  Each of its cosets contains the uniformiser idele `ϖ_v` for infinitely many `v` of prime norm
  (`New.frequently_prime_uniformizer_div_mem_of_adeleNorm_mem`).
* `New.exists_hasPrimeDensity_addChar_uniformizer`: the values of a character `f` of the quotient by
  `W` at the `ϖ_v` have mean `1 - m` if `f` is trivial and `-m` otherwise, for some `m : ℕ`.
* `New.exists_localNorm_of_abelianLift_artinAt`: an element of a completion with trivial local
  symbol is a local norm.
* `New.albert_brauer_hasse_noether`: a class in H²(Γ, Ωˣ) is zero if it dies at every finite place
  and over a finite extension in which the real places stay real.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.
* `New.QZChar.abelianLift`: The homomorphism induced by the continuous character χ on the
  topological abelianisation of Γ, with values in ℚ/ℤ written multiplicatively.
* `New.artinAt`: The local Artin map K_v^× → Γ^ab: the Artin map to the abelianised decomposition
  group of the chosen place above v, followed by the map induced by inclusion.

## Relation to the literature

Known result: Global class field theory, comprising Albert–Brauer–Hasse–Noether, reciprocity,
existence and norms. Only finite ideles are used, with real places handled by total positivity, and
existence is proved only for totally complex fields. Reciprocity starts from cyclotomic characters
of prime conductor, with the auxiliary character chosen by B. H. Neumann's covering lemma. Source:
J. S. Milne, Class Field Theory (v4.03, 2020), VI 4.9, VII 4–9, VIII 4; Tate, Global class field
theory, in Cassels–Fröhlich 1967, ch. VII; H. Hasse, Die Struktur der R. Brauerschen
Algebrenklassengruppe, Math. Ann. 107 (1933) (reciprocity from the sum formula).

See also `Lib.ClassField.Places.LocalFields` and `Lib.ClassField.HeckeL.ContinuationAtOne`.
-/

/-!
## Symbols of totally positive elements at the real places

`New.IsComplexConj c` says that `c` acts as complex conjugation under some embedding of `Ω` in `ℂ`.
`New.cyclicClass _ χ w` is the class in `H²` of the cocycle `(g, h) ↦ carry (χ g) (χ h) • w`, which
stands for `δχ ∪ w`. For `w` coming from `x : Kˣ` with coefficients `Ωˣ`, it is the symbol `(χ, x)`.
-/

namespace New

open _root_.NumberField _root_.Complex _root_.GRHReadable.New.DiscreteUnits _root_.GRHReadable.New.Cohomology _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.DiscreteModule _root_.NumberField.ComplexEmbedding _root_.NeZero _root_.PadicInt _root_.Units _root_.NumberField.Units

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K]

variable {c : Γ} [Algebra K Ω] [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]

/-- Let `c` act on `Ω` as complex conjugation under the embedding `j : Ω →+* ℂ` (`hj`). Then `j`
restricted to `K` is a real embedding, since `c` fixes `K`. -/
lemma Cohomology.isReal_comp_algebraMap {j : Ω →+* ℂ} (hj : ∀ x : Ω, j (c • x) = star (j x)) :
    IsReal (j.comp (algebraMap K Ω)) := by
  ext
  simp [← hj, ← star_def]

end New

/-! ## The second inequality and equidistribution of primes in norm cosets -/

/-!
## Albert–Brauer–Hasse–Noether with a stronger hypothesis at real places

Γ is the Galois group of an algebraic closure Ω of a number field K, and χ is a character of Γ
(`New.QZChar`). L is the field cut out by χ, that is, the fixed field of its kernel. The local
symbol of x at v is `New.QZChar.abelianLift χ (New.artinAt Γ v x)`, and `New.adeleNorm` is the
adelic norm.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.ArtinReciprocity
attribute [-instance] _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
namespace GRHReadable.Valuation end GRHReadable.Valuation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Artin's reciprocity law and the sign law

Global reciprocity for a number field `K` with absolute Galois group `Γ`, on finite ideles.

## Overview of this theory

Class field theory, local duality and Hecke `L`-functions, in the cases that the proof uses. Here
`K` is a number field and `Γ` an absolute Galois group.

* `New.IsHeckeOfType.eulerProd_ne_zero`: for a Hecke character `ψ` of `K` whose infinity type is
  given by an integer at each infinite place, with `ψ ^ 2 ≠ 1`, and a finite set `S` of primes, the
  partial `L`-function `L^S(s, ψ)` is nonzero for real `s ≥ 1`.
* `New.IsLocalGalois.classOfInvariant_bijective`: for a henselian local field `k` of characteristic
  `0`, not necessarily complete, the map from `ℚ/ℤ` to `H²(Γ, k̄ˣ)` is bijective. So the Brauer
  group of `k` is `ℚ/ℤ`.
* `New.exists_comp_artinMap`: for totally complex `K`, a continuous homomorphism from the finite
  ideles `𝔸_fˣ` to a `T₁` group that is trivial on `Kˣ` factors continuously through `Art`.
* `New.card_mul_card_le_of_orthogonal`: let `k` be local with valuation ring `O`, `l` a prime with
  `#(O/l) = l ^ d`, and `M` a finite Galois module killed by `l ^ r`. Suppose `M` is fixed by a
  subgroup `Q` containing an `l`-power of every element. If groups of 1-cocycles `X` in
  `Hom(M, k̄ˣ)` and `W` in `M` are orthogonal under cup product, then `#X · #W ≤ #M ^ (2 + d)`.
* `New.RelationSetting.exists_card_cocycles_le`: let `K` be totally complex and `M` finite, killed
  by `ℓ ^ r`, unramified outside a finite set `S`, with local conditions at `S` that contain the
  coboundaries. Relations are equivariant homomorphisms from an open normal subgroup `U` to the dual
  of `M` that obey the reciprocity law at the primes split for `U`. If some element is central
  modulo `U`, fixes the roots of unity of `ℓ`-power order and fixes no nonzero vector, the number of
  relations is bounded from below by the number of Selmer cocycles and the local terms.

These replace local and global class field theory (finite ideles only, no Weil group), local Tate
duality and the Greenberg–Wiles formula (inequalities for cocycles; no perfect pairing, no dual
Selmer group), and the continuation of Hecke `L`-functions (infinity type given by integers, real
`s` only).

`Places` and `GaloisCohomology` give the setting. `Local` builds the invariant and the local Artin
map, and `LocalDuality` counts by Kummer theory and dévissage. In `Global`, prime densities from
`HeckeL` give the second inequality. This gives Chebotarev and, with Tate's index formula for
`S`-units, Albert–Brauer–Hasse–Noether. Norm and existence theorems come next. `GreenbergWiles`
counts cocycles by `S`-units and power residue reciprocity. `Grunwald`, `Avatar` and
`HeckeCharacter` hold applications. `New.exists_avatar` is in `Lib.PadicHodge.Characters`.

## This file

* `New.artin_reciprocity`: if the symbol `(ξ, x)` dies on an open subgroup containing the complex
  conjugations, the character `ξ` kills the Artin symbol of `x ∈ Kˣ`. This applies when `ξ` kills
  the conjugations (`New.abelianLift_artinMap_principalIdele_eq_one`) or `x` is totally positive
  (`New.artinMap_principalIdele_eq_one_of_isTotallyPositive`).
* `New.abelianLift_artinMap_principalIdele_eq_one_iff`: the sign law for characters nontrivial on
  all conjugations.

The case `K(μ_q)` is `New.artin_reciprocity_cyclotomic`. Characters `χ : New.QZChar Γ` are
continuous with values in `ℚ/ℤ`. `New.QZChar.abelianLift χ` is the induced map on the
abelianisation, written multiplicatively. `artinMap Γ (principalIdele x)` is the Artin symbol of the
finite idele of `x`. Only `Γ` is an explicit argument of `artinMap`; `ideleAt v` takes the component
at `v` of an idele. There are no components at the real places.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K (Ω the fixed algebraic
  closure of ℚ; `EmbeddedNumberField K` puts the number field `K` inside Ω) as its Galois group,
  with open stabilisers.
* `New.cyclicClass`: The symbol (χ, w) = δχ ∪ w in H²(Γ, M) of a character χ : Γ → ℚ/ℤ and an
  invariant w; here M = Ωˣ (`New.unitsModule`), and `DiscreteUnits.ofBase` sends `x ∈ Kˣ` to an
  invariant of Ωˣ, and `resH2` restricts classes to a subgroup.
* `New.artinAt`: The local Artin map K_v^× → Γ^ab, through the decomposition group of the chosen
  valuation subring `New.placeOver v` over v.

## Relation to the literature

Known; see `Lib.ClassField.Global.AlbertBrauerHasseNoether` for sources.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.QZ _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.Algebra _root_.IsCyclotomicExtension _root_.GRHReadable.New.Cohomology _root_.MulSemiringAction _root_.NumberField.HeightOneSpectrum _root_.Polynomial _root_.GRHReadable.Valuation _root_.Valuation _root_.IsAlgClosed _root_.ZMod

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

/-! ### The law in general -/

omit [MulSemiringAction Γ Ω] in
lemma QZChar.apply_pow (χ : QZChar Γ) (g : Γ) (n : ℕ) : χ.val (g ^ n) = n • χ.val g := by
  apply Multiplicative.ofAdd.injective
  simpa only [ofAdd_nsmul, toHom_apply] using map_pow (toHom χ) g n

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.ExistenceTheorem
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kummer characters, power indices and the existence theorem for totally complex fields

This file proves the existence theorem of class field theory for a totally complex number field `K`:
a continuous homomorphism from the finite ideles of `K` to a `T₁` group that is trivial on `Kˣ`
factors through the Artin map. The proof uses Kummer theory when `K` contains the `n`-th roots of
unity; otherwise it passes to a cyclic extension of `K` inside `K(μ_n)` and composes with the norm.

`Γ` is the Galois group of `Ω/K`, where `Ω` is the fixed algebraic closure of `ℚ`.
`New.idelesPowAt S n` is the group of finite ideles that are `n`-th powers at the places of `S`.

* `New.exists_comp_artinMap`: the existence theorem.
* `New.exists_kummer_chars`: Kummer characters, and the ideles killed by those of the `S`-units.
* `New.index_pow_local_le`, `New.index_idelesPowAt_ne_zero_and_le`: bounds on the index of local
  `n`-th powers.
* `New.QZChar.eq_zero_of_unramified_off`, `New.sum_ord_smul_frob_eq_zero`: consequences of the
  product formula for `New.artinMap`.
* `New.OddPart.exists_detecting_points_hom`: finitely many points of `Γ` that detect the characters
  killed by `m` and unramified off `S`.

Notions from other files:
* `New.artinMap`: the global Artin map from the finite ideles of `K` to the topological
  abelianisation of `Γ`.
* `New.QZChar.abelianLift`: the homomorphism that a character χ of Γ induces on Γ^ab, with values in
  ℚ/ℤ written multiplicatively.
* `New.idelesUnitOff S`: the finite ideles whose components at the finite places outside `S` are
  units.
* `New.cyclotomicCharMod`: the cyclotomic character Γ → (ℤ/n)^×; it is trivial iff Γ fixes μ_n.

## Relation to the literature

Known; see `Lib.ClassField.Global.AlbertBrauerHasseNoether` for sources.
-/

namespace New

open _root_.NumberField _root_.QuotientGroup _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.QZ _root_.GRHReadable.New.DiscreteUnits _root_.NeZero _root_.Module _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.Pi _root_.Fact

attribute [local instance low] Fintype.ofFinite

section

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] (n : ℕ) [NeZero n]
  (S : Set (FinPlace K))
  {L M : Type*} [Field L] [NumberField L] [Algebra K L] [Field M] [NumberField M]

/-- The norm maps of finite adeles compose along a tower `K ⊆ L ⊆ M`: the norm from `M` to `L`
followed by the norm from `L` to `K` is the norm from `M` to `K`. -/
@[simp]
lemma adeleNorm_adeleNorm [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    ∀ y : 𝔸f M, adeleNorm K L (adeleNorm L M y) = adeleNorm K M y := by
  -- Both sides are continuous and agree on the dense image of `M`, by the tower law for norms.
  exact denseRange_algebraMap_finAdele.eq fun x ↦ by simp [Algebra.norm_norm]

/-! ### Indices of local powers -/

variable {n} [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

/-! ### Characters with prescribed local behaviour -/

/-- The map `a ↦ ζ ^ a` from `ℤ/n` to `Ωˣ` of `New.rootPowHom`, for the primitive `n`-th root of
unity `ζ` chosen there, is injective. -/
lemma rootPowHom_injective : Injective (rootPowHom Ω n).val := (rootPowHom Ω n).property.left

end

universe u_1 u_2 u_3

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.SelmerModules
attribute [-instance] _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Selmer modules, Tate twists, components of cocycles and places above a prime

`E` is a CM field and `Ω ⊇ E` is an algebraic closure of `ℚ`. The class `New.CMFieldWithRoot5040`
bundles these hypotheses on `E` with a primitive root of unity of order `5040`. Linear conditions on
functions `Gal(Ω/E) → n → B` are sets of relations, and `New.obeying R B` is the module of functions
that obey all of `R`. Over `ℚ` we define modules of cocycles for the inverses of characters
`Υ = cyc ^ e * ψ`, into which Selmer groups over cyclotomic fields decompose, and we prove basic
facts on places of `Ω` above a rational prime for use with Gauss sums.

## Main definitions and results

* `New.IsFromU1`: Galois characters that come from idele class characters through `x ↦ x / x̄`.
* `New.selmerModule`: locally constant cocycles, unramified outside `S`, that obey the relations
  `L`.
* `New.Selmer.tateTwist`, `New.Selmer.shaOdd`: the Tate twist `Λ(-e)` and a module of cocycles that
  for `e ≠ 0` describes the odd part of `Ш¹`.
* `New.cyclotomicPowDirichlet l e ψ`: the character of `Gal(Ω/ℚ)` with values in `Oˣ` that is the
  `e`-th power of the `l`-adic cyclotomic character times the Dirichlet character `ψ` modulo `N`.
  The latter is read through the action on `N`-th roots of unity.
* `New.OddPart.component l e ψ ν`: the component for `Υ = cyc ^ e * ψ`, with values in `O / l ^ ν`.

Notions from other files:
* `New.cyclotomicChar`, `New.cyclotomicCharIn Λ`: the `ℓ`-adic cyclotomic character `cyc`, with
  values in `ℤ_[ℓ]ˣ` and in `Λˣ`.
* `New.cycloGalGroup`: The subgroup of Gal(ℚ̄/ℚ) fixing all N-th roots of unity: the absolute Galois
  group of ℚ(ζ_N).
* `New.IsPlaceOver`: The valuation subring A of Ω lies over the prime w of E: an integer of E is in
  the maximal ideal of A exactly when it lies in w.
* `Set.conjClosure`: The set S ∪ S̄ of the finite places in S and their complex conjugates.

## Relation to the literature

Known; see `Lib.Cyclotomic.OddSha`, `Lib.ClassField.Global.CMSplittingCharacters`,
`Lib.Cyclotomic.Kolyvagin.ReciprocityComponentBounds`,
`Lib.ClassField.GaloisCohomology.KummerCyclicClasses` and `Lib.ClassField.Places.LocalFields` for
sources.
-/

noncomputable section

/-!
## Selmer modules, Tate twists and the odd part of Ш

* `New.cmConj`, `New.conjGal`: a chosen complex conjugation `c` and the map `g ↦ c g c`.
-/

namespace New

variable {ℓ : ℕ} [Fact ℓ.Prime]
  (E : Type) [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] {C : Type*} [CommMonoid C]

/-! ### Valuation, places and complex conjugation -/

/-- The valuation −log_ℓ|x| in [0, ∞], normalised by v(ℓ) = 1; it is ∞ at 0, and 0 for |x| ≥ 1. -/
def ellVal (x : PadicAlgCl ℓ) : ENNReal := if ‖x‖ = 0 then ⊤ else ENNReal.ofReal (-Real.logb ℓ ‖x‖)

/-- For a natural number N, the set of finite places of E whose prime ideal contains N. -/
def placesDividing (N : ℕ) : Set (FinPlace E) := {v : FinPlace E | ↑N ∈ v.asIdeal}

/-! ### Characters that come from the norm-one torus -/

/-! ### Twists and Selmer modules -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.CoefficientRings
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraAinfWittCFlat _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAlgebraPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instAlgebraWittVector_solutions _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharPResidueFieldOFlat _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteAinfSpanInsertSetSingletonXi _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgClosedCFlat _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instMulSemiringActionCFlat _root_.GRHReadable.New.Period.instPerfectRingMultiplicativeOfModuleNNRat_solutions _root_.GRHReadable.New.Period.instSMulCommClassPadicIntOfIsScalarTowerOfSMulDistribClassAinf _root_.GRHReadable.New.Period.instSMulCommClassPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpOfFrobGal _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finiteDimensional_fixedFieldOf _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteDimensionalPadicSubtypeMemIntermediateFieldAdjoinRangeCoeRingHom_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.OC.coe_smul _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.epsPow_one _root_.GRHReadable.New.Period.frobEnd_algebraMap _root_.GRHReadable.New.Period.frobEnd_tau _root_.GRHReadable.New.Period.frobEnd_teichmuller _root_.GRHReadable.New.Period.not_p_dvd_xi _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.smul_frobEnd _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.Period.theta_iterate_frobEnd_mu _root_.GRHReadable.New.Period.theta_smul _root_.GRHReadable.New.Period.theta_tau_ne_zero _root_.GRHReadable.New.Period.theta_teichmuller _root_.GRHReadable.New.Period.theta_xi _root_.GRHReadable.New.Period.untilt_epsTilt _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Coefficient rings of ℓ-adic lattices, and length versus cardinality of modules

The coefficient rings over which ℓ-adic lattices are taken, and, for modules over an ℓ-adic
integer ring, a comparison of length with cardinality.

* `New.card_eq_pow_length`: over an ℓ-adic integer ring R with residue field k, a module of finite
  length has #k ^ length elements.
* `New.length_le_of_card_le`, `New.length_le_of_card_dvd`: an inequality of cardinalities (the
  smaller module being finite) or a divisibility of cardinalities gives an inequality of lengths.
* `New.CoeffRing ℓ`: the rings of integers O of finite Galois extensions of ℚ_ℓ inside ℚ̄_ℓ. Each is
  a finite ℤ_ℓ-module, compact, and a discrete valuation ring with divisibility read from the norm
  (`New.CoeffRing.dvd_iff_norm_le`).
* `New.CoeffRing.eventually_mem`: an element of norm at most 1 lies in all sufficiently large
  coefficient rings. That the rings are directed by inclusion is an instance.

Three imported notions occur in the statements:

* `New.ThePrime ℓ`: the class saying that ℓ is prime, which fixes the prime ℓ in scope;
* `New.DVR O`: O is an integral domain and a discrete valuation ring;
* `New.PadicIntegerRing R ℓ`: R is a discrete valuation ring of characteristic 0, finite and free
  over ℤ_ℓ, with finite quotients by nonzero ideals.
-/

-- These instances on subalgebras get priority 10, so that other instances are tried first.
open _root_.Subalgebra in
attribute [instance 10] instSMulSubtypeMem instMulActionSubtypeMem moduleLeft
  instDistribMulActionSubtypeMem instSMulWithZeroSubtypeMem instMulActionWithZeroSubtypeMem

namespace New

open _root_.PadicInt _root_.IsDiscreteValuationRing _root_.NeZero _root_.IsLocalRing _root_.Module _root_.IntermediateField _root_.minpoly _root_.GRHReadable.Finite _root_.Finite _root_.Module.Finite _root_.GRHReadable.Nat _root_.Nat

variable {R : Type*} (ℓ : ℕ) [ThePrime ℓ] {X Y : Type} [CommRing R]

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ}

instance instFaithfulSMulPadicIntPadicAlgCl_solutions : FaithfulSMul ℤ_[ℓ] (PadicAlgCl ℓ) := .trans ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)

/-- An element of ℚ̄_ℓ of norm at most 1 is integral over ℤ_ℓ. -/
lemma isIntegral_padicInt_of_norm_le_one {x : PadicAlgCl ℓ} (hx : ‖x‖ ≤ 1) :
    IsIntegral ℤ_[ℓ] x := by
  -- the norm of `x` is the spectral value of its minimal polynomial, so all coefficients have norm
  -- at most `1` and the polynomial lifts to a monic one over `ℤ_[ℓ]`, the unit ball of `ℚ_[ℓ]`
  have h_monic : (minpoly ℚ_[ℓ] x).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have h_coeff : ∀ n : ℕ, ‖(minpoly ℚ_[ℓ] x).coeff n‖ ≤ 1 :=
    (spectralValue_le_one_iff h_monic).mp hx
  -- `ℤ_[ℓ]` is by definition the subring `subring ℓ` of `ℚ_[ℓ]`
  let p : Polynomial ℤ_[ℓ] := Polynomial.int (subring ℓ) (minpoly ℚ_[ℓ] x) h_coeff
  have hp_root : p.eval₂ (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) x = 0 :=
    (Polynomial.int_eval₂_eq (subring ℓ) _ h_coeff x).trans (minpoly.aeval ℚ_[ℓ] x)
  exact ⟨p, (Polynomial.int_monic_iff _ _ h_coeff).mpr h_monic, hp_root⟩

/-- A coefficient ring O, the ring of integers of a finite Galois extension of ℚ_ℓ inside ℚ̄_ℓ, is
a finite ℤ_ℓ-module. -/
instance instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions : Module.Finite ℤ_[ℓ] O := by
  -- `O` lies in the image of the integral closure of `ℤ_[ℓ]` in `K`, which is a finite module
  obtain ⟨K, hK⟩ := CoeffRing.exists_mem_iff O
  have h_fin : Module.Finite ℤ_[ℓ] (integralClosure ℤ_[ℓ] K.toIntermediateField) :=
    IsIntegralClosure.finite ℤ_[ℓ] ℚ_[ℓ] K (integralClosure ℤ_[ℓ] K)
  let incl : integralClosure ℤ_[ℓ] K.toIntermediateField →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ :=
    (K.val.restrictScalars ℤ_[ℓ]).comp (integralClosure ℤ_[ℓ] K).val
  refine .of_fg ((h_fin.fg_top.map incl.toLinearMap).of_le (S := O.val.toSubmodule) fun x hx ↦ ?_)
  obtain ⟨h_norm, h_mem⟩ := (hK x).mp hx
  exact ⟨⟨⟨x, h_mem⟩, coe_isIntegral_iff.mp (isIntegral_padicInt_of_norm_le_one h_norm)⟩,
    trivial, rfl⟩

/-- In a coefficient ring, x divides y exactly when the norm of y is at most the norm of x. -/
lemma CoeffRing.dvd_iff_norm_le (x y : ↑O) : x ∣ y ↔ ‖y.val‖ ≤ ‖x.val‖ := by
  obtain ⟨K, hK⟩ := CoeffRing.exists_mem_iff O
  refine ⟨?_, fun h_le ↦ ?_⟩
  · rintro ⟨c, rfl⟩
    simp [mul_le_of_le_one_right, norm_le_one]
  · -- the quotient `y / x` has norm at most `1` and lies in the field `K`
    have h_mem (z : ↑O) : z.val ∈ K.toIntermediateField := ((hK z).mp z.prop).2
    have h_norm : ‖y.val / x.val‖ ≤ 1 := by simpa using div_le_one_of_le₀ h_le (norm_nonneg _)
    have h_quot : y.val / x.val ∈ O.val := (hK _).mpr ⟨h_norm, div_mem (h_mem y) (h_mem x)⟩
    have h_zero (hx : x.val = 0) : y.val = 0 := by simpa [hx] using h_le
    exact ⟨⟨y.val / x.val, h_quot⟩, Subtype.ext (mul_div_cancel_of_imp' h_zero).symm⟩

/-- A coefficient ring O is a discrete valuation ring (`New.DVR O`: a domain and a DVR): it is a
Noetherian valuation ring, and it is not a field. -/
instance instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars : DVR O :=
  have : IsNoetherianRing O := .of_finite ℤ_[ℓ] O
  have h_total (x y : ↑O) : x ∣ y ∨ y ∣ x := by simp [CoeffRing.dvd_iff_norm_le, le_total]
  have : ValuationRing O := ValuationRing.iff_dvd_total.2 ⟨h_total⟩
  -- the maximal ideal of `O` lies over that of `ℤ_[ℓ]`, which is not zero
  { not_a_field' := Ideal.ne_bot_of_liesOver_of_ne_bot (not_a_field ℤ_[ℓ]) _ }

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.HodgeTateForms
attribute [-instance] _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Semilinear forms of given weight: independence, finiteness, and jumps read off a basis

`New.Period.hodgeTateMaps ρ γ u` is the `PadicAlgCl p`-space of `γ`-semilinear maps `f : T → ℂ_[p]`
with `f (ρ g x) = χ(g) ^ (-u) • toGp g • f x` for `g` near `1`. Here `toGp` is the map to `Gp p`
given by the instance `[OverGp Γ p]`, and the instance `[ThePrime p]` fixes `p` as a prime. For
`toGp` of open image and `T` finite over `R`:
* `New.Period.hodgeTateMaps.mem_span_same_weight`: a map of weight `u` in the `ℂ_[p]`-span of maps
  `f i` of weights `k i` lies in the `PadicAlgCl p`-span of those with `k i = u`;
* `New.Period.finite_hodgeTateMaps`: each space has finite dimension;
* `New.Period.hasJumps_of_basis`: the weights of a `ℂ_[p]`-basis of such maps are the jumps
  (`New.Period.HasJumps`).

The input is that an element of `ℂ_[p]` fixed near `1` is algebraic, and is zero if it is fixed
after twisting by a nonzero power of `χ`.

Notions from other files:
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along `toGp : Γ → G_p` of the filter
  of neighbourhoods of the identity.
* `New.cyclotomicGp`: The p-adic cyclotomic character χ of G_p = Gal(Q̄_p over Q_p) (`New.Gp`); for
  `g : Γ`, `χ g` means χ applied to `toGp g`.
* `New.Period.jump`, `New.Period.HasJumps`: the multiplicity of the jump u is the dimension over
  `PadicAlgCl p` of `hodgeTateMaps ρ γ u`; a multiset J of integers gives the jumps if each u occurs
  in J with that multiplicity.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity` for sources.
-/

namespace New.Period

open _root_.Filter _root_.Module _root_.Submodule _root_.LinearMap _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Set _root_.Set _root_.RingHomClass _root_.FaithfulSMul

variable {p : ℕ} [ThePrime p] {Γ R T : Type*}
  {ι : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R] [OverGp Γ p]
  {ρ : Representation R Γ T} {γ : R →ₐ[ℤ_[p]] ℂ_[p]}

variable (γ) in
/-- If R is algebraic over Z_p, every Z_p-algebra homomorphism γ: R → C_p factors through a
Z_p-algebra homomorphism δ: R → Q̄_p. -/
lemma exists_algHom_lift [Algebra.IsAlgebraic ℤ_[p] R] :
    ∃ δ : R →ₐ[ℤ_[p]] PadicAlgCl p, ∀ r : R, γ r = δ r := by
  -- The values of `γ` are algebraic over `ℤ_[p]`, so they lie in the algebraically closed subfield
  -- `PadicAlgCl p` of `ℂ_[p]`; restrict the codomain of `γ` to it.
  let incl : PadicAlgCl p →ₐ[ℤ_[p]] ℂ_[p] := IsScalarTower.toAlgHom ℤ_[p] (PadicAlgCl p) ℂ_[p]
  have h_range (r : R) : γ r ∈ incl.range := by
    have h_alg : IsAlgebraic (PadicAlgCl p) (γ r) := ((Algebra.IsAlgebraic.isAlgebraic r).algHom
      γ).extendScalars (algebraMap_injective ℤ_[p] (PadicAlgCl p))
    exact Variety.IsAbsIntegrallyClosed.mem_range_of_isIntegralElem h_alg.isIntegral
  let e : PadicAlgCl p ≃ₐ[ℤ_[p]] incl.range := AlgEquiv.ofInjectiveField incl
  exact ⟨e.symm.toAlgHom.comp (γ.codRestrict _ h_range),
    fun r ↦ (congrArg Subtype.val (e.apply_symm_apply ⟨γ r, h_range r⟩)).symm⟩

end New.Period
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.KummerChartExistence
attribute [-instance] _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.OFlat end GRHReadable.New.Period.OFlat
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Witt coefficients, the Frobenius group action and existence of Kummer charts

Let Λ = `New.Lift.WittFq f` be the ring of Witt vectors of the field with p^f elements inside O^♭,
with p implicit, and let θ be Fontaine's map from A_inf to O_C. The group ℤ × Γ acts on O^♭, A_inf
and W(C^♭), where (n, g) acts as φ^n j(g) and φ is the bijective Frobenius. A local field is given
by `Γ : GroupOverGp p`, a group with a homomorphism j = `toGp` to `Gp p` of open image; the field is
the subfield of ℚ̄_p fixed by the image. Every such field has a Kummer chart: a chart
S = Λ⟦z⟧ ⊂ A_inf with a subgroup Γ' of Γ of index prime to p, such that j(Γ') fixes Λ and θ(z) and
moves z to every [ε]^l z.

## Main definitions and results

* `New.Lift.wittToQpBar`: the restriction of θ to Λ, with values in the algebraic closure of
  `ℚ_[p]`; it is injective (`New.Lift.wittToQpBar_injective`).
* `New.Lift.FrobGroup`: the group ℤ × Γ, with Frobenius `New.Lift.FrobGroup.φ`.
* `New.Lift.KummerChart`: a Kummer chart; `New.Lift.KummerChart.IsUnramified`: it is unramified.
* `New.Lift.exists_kummerChart`: every such field has a Kummer chart, with ef the degree of the
  field.

Notions from other files:
* `New.Period.OFlat`: The ring O^♭, the inverse limit of O_C/p along x ↦ x^p, where O_C is the ring
  of integers of C_p.
* `New.Lift.Chart`: A Λ-algebra map Λ[[X]] → A_inf with image S, sending X to a non-unit Teichmüller
  lift z and a series X^e A + p, A a unit, to an element E that generates ker θ.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` and `Lib.PadicHodge.PeriodRings.DeRhamPeriods`
for sources.
-/

noncomputable section

namespace New.Lift

/-! ## Embedding the Witt coefficients in ℚ̄_p by θ -/

section WittEmbedding

open _root_.GRHReadable.New.Period _root_.WittVector

variable {p : ℕ} [ThePrime p] {𝔣 : ℕ+} {g : Gp p} {c : WittFq 𝔣}

/-- The Z_p-algebra homomorphism from Λ = W(F_{p^f}) to Q̄_p that becomes the restriction of θ
after the inclusion of Q̄_p in C_p. -/
noncomputable def wittToQpBar : WittFq 𝔣 →ₐ[ℤ_[p]] PadicAlgCl p :=
  (exists_algHom_lift (OC.toPadicIntAlgHom (theta.comp (algebraMap (WittFq 𝔣) Ainf)))).choose

lemma coe_wittToQpBar : wittToQpBar c = (theta (algebraMap (WittFq 𝔣) Ainf c)).val :=
  ((exists_algHom_lift _).choose_spec c).symm

/-- The map from Λ = W(F_{p^f}) to Q̄_p given by θ is injective. -/
lemma wittToQpBar_injective : Function.Injective (wittToQpBar (p := p) (𝔣 := 𝔣)) :=
  -- `WittFq 𝔣` is integral over `ℤ_[p]`, and the kernel lies over `⊥`, so it is `⊥`
  (injective_iff_map_eq_zero _).mpr (Ideal.eq_bot_of_liesOver_bot ℤ_[p]
    ((⊥ : Ideal _).comap (wittToQpBar (p := p) (𝔣 := 𝔣)))).le

/-- An element g of G_p fixes the image in A_inf of c ∈ Λ if and only if g fixes the image of c
in Q̄_p under `New.Lift.wittToQpBar`. -/
lemma smul_algebraMap_wittFq_eq_iff :
    g • algebraMap (WittFq 𝔣) Ainf c = algebraMap (WittFq 𝔣) Ainf c ↔
      g (wittToQpBar c) = wittToQpBar c := by
  -- `g` moves the coefficient `c` to a coefficient `b`, and `θ` is equivariant (`theta_smul`), so
  -- `wittToQpBar b = g (wittToQpBar c)`. By injectivity both sides then say `b = c`.
  obtain ⟨b, hb⟩ :
      ∃ b : WittFq 𝔣, g • algebraMap (WittFq 𝔣) Ainf c = algebraMap (WittFq 𝔣) Ainf b :=
    c.exists_smul_algebraMap_eq _
  have h_toΩ : wittToQpBar b = g (wittToQpBar c) := by
    rw [← UniformSpace.Completion.coe_inj, coe_wittToQpBar, ← hb, theta_smul]
    simp [← coe_wittToQpBar]
  have h_alg_inj : Function.Injective (algebraMap (WittFq 𝔣) Ainf) :=
    map_injective _ Subtype.val_injective
  rw [hb, ← h_toΩ, wittToQpBar_injective.eq_iff, h_alg_inj.eq_iff]

end WittEmbedding

/-! ## Frobenius and Galois actions, and Teichmüller roots of unity -/

section FrobeniusGroup

open _root_.GRHReadable.New.Period _root_.WittVector _root_.MulSemiringAction _root_.HasEnoughRootsOfUnity _root_.GRHReadable.New.Period.OFlat

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {f : ℕ+}

/-! ### The action of ℤ × Γ -/

omit Γ

/-! ### Teichmüller roots of unity -/

/-- For distinct elements a ≠ b of the field with p^f elements in O^♭, the difference [a] − [b]
of their Teichmüller lifts is a unit of W(F_{p^f}). -/
lemma isUnit_teichmuller_sub {a b : flatFq f} (h_ne : a ≠ b) :
    IsUnit (teichmuller p a - teichmuller p b) := by
  simpa [Ainf.isUnit_iff_isUnit_constantCoeff, map_sub, sub_eq_zero]

instance instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat : HasEnoughRootsOfUnity (flatFq f) (p ^ f.val - 1) :=
  of_card_le (by simp [← card_flatFq, ← Nat.card_units])

/-- Let k be the field of p^f elements in O^♭ and s: W(k) → K a ring homomorphism to a field.
Every x in K with x^{p^f} = x is s([a]) for the Teichmüller lift [a] of some a in k. -/
lemma exists_flatFq_teichmuller_eq {K : Type*} [Field K] (s : WittFq f →+* K) (x : K)
    (hx : x ≠ 0 → x ^ (p ^ f.val - 1) = 1) :
    ∃ a : flatFq f, s (teichmuller p a) = x := by
  -- `a ↦ s [a]` is injective and multiplicative, so it carries a primitive `(p ^ f - 1)`-th root
  -- of unity `g` to one in `K`, whose powers are all the nonzero solutions `x`.
  obtain ⟨g, hg⟩ : ∃ g : flatFq f, IsPrimitiveRoot g (p ^ f.val - 1) := prim
  have h_inj : Function.Injective ((s : WittFq f →* K).comp (teichmuller p)) := by
    intro a b h_eq
    by_contra h_ne
    exact ((isUnit_teichmuller_sub h_ne).map s).ne_zero (by simpa [sub_eq_zero] using h_eq)
  obtain rfl | hx₀ := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  · obtain ⟨i, -, hi⟩ := (hg.map_of_injective h_inj).eq_pow_of_pow_eq_one (hx hx₀)
    exact ⟨g ^ i, by simpa using hi⟩

/-- An element of G_p fixes all (p^f - 1)-th roots of unity in Q̄_p if and only if it fixes the
image of W(F_{p^f}) in A_inf pointwise. -/
lemma fixes_roots_iff_fixesLambda (g : Gp p) :
    (∀ ζ : PadicAlgCl p, ζ ^ (p ^ f.val - 1) = 1 → g ζ = ζ) ↔ FixesLambda f g := by
  constructor
  · intro h_roots c
    -- `g` acts coefficientwise, and fixes each coefficient because it fixes its Teichmüller lift
    have h_teich (a : flatFq f) :
        g • algebraMap (WittFq f) Ainf (teichmuller p a) =
          algebraMap (WittFq f) Ainf (teichmuller p a) := by
      have h_pow : a ^ p ^ f.val = a := Subtype.ext a.prop
      -- `smul_algebraMap_wittFq_eq_iff` moves the question to the image of `[a]` under
      -- `wittToQpBar`, which is `0` or a `(p ^ f - 1)`-th root of unity
      apply smul_algebraMap_wittFq_eq_iff.mpr
      grind [NeZero.one_le, pow_sub₀]
    -- the `n`-th coefficient of `c` in `A_inf` is the `0`-th one of its Teichmüller lift
    ext n
    exact congrArg (fun w : Ainf ↦ w.coeff 0) (h_teich (c.coeff n))
  · intro h_fixes ζ hζ
    -- each such root of unity is the image of a Teichmüller lift
    obtain ⟨a, rfl⟩ := exists_flatFq_teichmuller_eq wittToQpBar.toRingHom ζ fun _ ↦ hζ
    exact smul_algebraMap_wittFq_eq_iff.mp (h_fixes (teichmuller p a))

end FrobeniusGroup

/-!
## Existence of Kummer charts

Here z = [u] is the Teichmüller lift of some u in O^♭, and `epsTilt` is ε = (1, ζ_p, ζ_{p²}, …).

* `New.Lift.exists_smul_teichmuller_eq`: the compactness step from roots of π to compatible towers
  of roots.
-/

section KummerChartExists

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.OFlat _root_.GRHReadable.New.Variety _root_.PadicComplex _root_.NeZero _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.GRHReadable.Ideal _root_.Ideal _root_.WittVector _root_.GRHReadable.New.Selmer _root_.IsLocalRing _root_.PreTilt

attribute [local instance low] Fintype.ofFinite

variable {p : outParam ℕ} [ThePrime p] (Γ : outParam (GroupOverGp p))

/-- Let C be a closed subgroup of G_p that is transitive on the n-th roots of π ∈ Q̄_p for every
n > 0 (`h_transitive`). Let u, v ∈ O^♭ and e > 0 be such that the untilt u^♯ of u satisfies
(u^♯)^e = π and the untilt of v has the same e-th power. Then some g in C sends the Teichmüller
lift [u] to [v]. -/
lemma exists_smul_teichmuller_eq (C : Subgroup (Gp p)) [hC : IsClosed (C : Set (Gp p))]
    {π : PadicAlgCl p}
    (h_transitive :
      ∀ {x y : PadicAlgCl p} {n : ℕ}, 0 < n → x ^ n = π → y ^ n = x ^ n → ∃ g ∈ C, g • x = y)
    (u v : OFlat) (e : ℕ) [NeZero e] (hu : (u.untilt ^ e).val = π)
    (hv : v.untilt ^ e = u.untilt ^ e) :
    ∃ g ∈ C, g • teichmuller p u = teichmuller p v := by
  -- Compactness: the sets `X n` of `g ∈ C` that send the `n`-th component of `u` to that of `v` are
  -- closed, decreasing and nonempty; an element of their intersection sends `u` to `v`.
  -- The components are roots of `X ^ (p ^ n * e) - π`, so they are algebraic.
  have h_alg (y : OFlat) (hy : y.untilt ^ e = u.untilt ^ e) (n : ℕ) :
      ∃ x : PadicAlgCl p, x ^ (p ^ n * e) = π ∧ (x : ℂ_[p]) = (untiltRoot n y).val := by
    have h_root_eval : (Polynomial.X ^ (p ^ n * e) - Polynomial.C π).eval₂
        (algebraMap (PadicAlgCl p) ℂ_[p]) (untiltRoot n y).val = 0 := by
      simp [pow_mul, ← SubmonoidClass.coe_pow, untiltRoot, coe_eq, hy, hu]
    simpa [← coe_eq, sub_eq_zero] using IsAbsIntegrallyClosed.exists_root_map_eq
      (f := algebraMap ..)
      (Polynomial.monic_X_pow_sub_C π (ne (p ^ n * e))) h_root_eval
  -- `b y n` is the `n`-th component of `y`, as an element of `ℚ̄_p`.
  choose! b hb_pow hb using h_alg
  let X (n : ℕ) : Set (Gp p) := C.carrier ∩ {g | ↑(g • b u n) = (v.untiltRoot n).val}
  have hX_closed (n : ℕ) : IsClosed (X n) :=
    hC.inter (isClosed_setOf_smul (b u n) fun x ↦ ↑x = (v.untiltRoot n).val)
  -- the `n`-th component is the `p`-th power of the next one
  have hX_anti (n : ℕ) : X (n + 1) ⊆ X n := by
    refine Set.inter_subset_inter_right _ fun g h_next ↦ ?_
    have h_eq : ((g • b u (n + 1) : PadicAlgCl p) : ℂ_[p]) = (v.untiltRoot (n + 1)).val := h_next
    -- `↓`: with the plain lemma simp unfolds one Frobenius too many on each side
    simpa [← smul_coe_Cp, hb, untiltRoot, ↓Function.iterate_succ',
      ← untilt_iterate_frobeniusEquiv_symm_pow (_^[n] _) 1] using congrArg (· ^ p) h_eq
  have hX_ne (n : ℕ) : (X n).Nonempty := by
    have h_pow_eq : b v n ^ (p ^ n * e) = b u n ^ (p ^ n * e) := by simp [hb_pow, hv]
    obtain ⟨g, hg_C, hg_smul⟩ : ∃ g ∈ C, g • b u n = b v n :=
      h_transitive (pos _) (hb_pow u rfl n) h_pow_eq
    have hg_root : ((g • b u n : PadicAlgCl p) : ℂ_[p]) = (v.untiltRoot n).val := by
      rw [hg_smul, hb v hv n]
    exact ⟨g, hg_C, hg_root⟩
  have h_inter : (⋂ n, X n).Nonempty :=
    (hX_closed 0).isCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed X hX_anti hX_ne
      hX_closed
  obtain ⟨g, hg⟩ : ∃ g : Gp p, ∀ n : ℕ, g ∈ X n := Set.nonempty_iInter.mp h_inter
  have hg_C : g ∈ C := (hg 0).left
  refine ⟨g, hg_C, (map_teichmuller ..).trans (congrArg _ (Perfection.ext fun n ↦ ?_))⟩
  -- the `n`-th coefficient is the class of the `n`-th component modulo `p`
  -- `erw`: `OFlat` is the perfection of `O_C / p` only up to unfolding
  erw [map_pow, pow_one, ← coeff_tiltMap _ (mk_untiltRoot ..), ← mk_untiltRoot]
  have hg_n : ((g • b u n : PadicAlgCl p) : ℂ_[p]) = (v.untiltRoot n).val := (hg n).right
  have h_root_eq : g • untiltRoot n u = untiltRoot n v :=
    Subtype.ext (by simpa [← hb, smul_coe_Cp] using hg_n)
  exact congrArg _ h_root_eq

/-- A Kummer chart for j : Γ → G_p with open image: a chart S = Λ⟦z⟧ ⊂ A_inf, Λ = W(𝔽_{p^f}), and a
subgroup Γ' (the field `subgroup`) of Γ of index prime to p, with four properties. The image j(Γ')
fixes Λ and θ(z), and it contains every element of G_p that fixes Λ and θ(z). Γ' contains all g with
j(g) close enough to 1, that is, ∀ᶠ g in `New.Period.nearOne` Γ, g ∈ Γ'. For each l ≥ 0 some g in Γ'
has g z = [ε]^l z. -/
class KummerChart extends chart : Chart where
  /-- The subgroup `Γ'` of `Γ` whose fixed field the chart belongs to. -/
  subgroup : Subgroup Γ
  /-- The index of `Γ'` in `Γ` is prime to `p`. -/
  index_coprime : subgroup.index.Coprime p
  /-- Every element of `Γ'` fixes the constants `Λ` and `θ(z)`. -/
  fixes (g : subgroup) : chart.FixesThetaZ (toGp (g : Γ))
  /-- Every element of `G_p` that fixes `Λ` pointwise and fixes `θ(z)` lies in `j Γ'`. -/
  isChartOf : chart.IsChartOf (toGp.comp subgroup.subtype)
  /-- The elements of `Γ` whose image under `j` is close enough to `1` lie in `Γ'`. -/
  nearOne_le : nearOne Γ ≤ Filter.map subgroup.subtype ⊤
  /-- For every natural number `l`, some `g` in `Γ'` has `g z = [ε] ^ l z`. -/
  exists_smul_z (l : ℕ) :
    ∃ g : subgroup, toGp (g : Γ) • (chart.z : Ainf) = teichmuller p epsTilt ^ l * chart.z

variable {Γ} [k : KummerChart Γ]

/-- The number d = 0 if the ramification index e of the chart is 1, and d = v_p(e) + 1 otherwise. -/
def KummerChart.differentBound : ℕ := if k.e = 1 then 0 else padicValNat p k.e + 1

/-- The Kummer chart is unramified: E = z + p and the ramification index e is 1. The third
condition d = 0 follows from e = 1 by the definition of `New.Lift.KummerChart.differentBound`; it is
recorded for convenience. -/
def KummerChart.IsUnramified : Prop := k.E = k.z + p ∧ k.e = 1 ∧ k.differentBound = 0

/-- The chart of a Kummer chart belongs to the field fixed by j(Γ): every element of G_p that fixes
Λ pointwise and fixes θ(z) lies in j(Γ). -/
lemma KummerChart.chart_isChartOf : k.chart.IsChartOf Γ.overGp.toGp := by
  intro σ hσ
  obtain ⟨g, hg⟩ := k.isChartOf σ hσ
  exact ⟨g, hg⟩

/-- Let Γ act on Q̄_p through j : Γ → G_p, and let c be a chart whose element ϖ^♭ of O^♭ has untilt
π₀ ∈ Q̄_p. If j(Γ) is transitive on the n-th roots of π₀ for every n > 0, then for every l some
g ∈ Γ moves z = [ϖ^♭] to [ε]^l z. -/
lemma Chart.exists_smul_z_eq_of_transitive (c : Chart) (Γ : Type) [Group Γ] [𝒥 : OverGp Γ p]
    {π₀ : PadicAlgCl p}
    (h_transitive : ∀ {x y : PadicAlgCl p} {n : ℕ}, 0 < n → x ^ n = π₀ → y ^ n = x ^ n →
      ∃ g ∈ 𝒥.toGp.range, g • x = y)
    (h_untilt : (c.varpiFlat.untilt : ℂ_[p]) = π₀) (l : ℕ) :
    ∃ g : Γ, 𝒥.toGp g • (c.z : Ainf) = teichmuller p epsTilt ^ l * c.z := by
  -- `ε` has untilt `1`, so `ε ^ l ϖ^♭` and `ϖ^♭` have the same untilt
  have h_eps_untilt : (epsTilt ^ l * c.varpiFlat).untilt ^ 1 = c.varpiFlat.untilt ^ 1 := by simp
  simpa [c.z_eq_teichmuller] using exists_smul_teichmuller_eq 𝒥.toGp.range h_transitive c.varpiFlat
    (epsTilt ^ l * c.varpiFlat) 1 (by simpa using h_untilt) h_eps_untilt

/-- Let K be the subfield of Q̄_p fixed by an open subgroup V of G_p, local with group V (`L`),
whose normalised order is e times that of ℚ_p (`h_ord`). Then for an irreducible element π of the
integers of K, π^e is −p times a unit. -/
lemma associated_pow_neg_of_irreducible (V : OpenSubgroup (Gp p)) {e : ℕ}
    (L : IsLocalGalois (V : Subgroup (Gp p)) (fixedFieldOf (V : Subgroup (Gp p))) (intQpBar p))
    (h_ord : ordRat (fixedFieldOf (V : Subgroup (Gp p))) (intQpBar p) =
      e • ordRat ℚ_[p] (intQpBar p))
    {π : valRingBelow (fixedFieldOf (V : Subgroup (Gp p))) (intQpBar p)} (hπ : Irreducible π) :
    Associated (π ^ e) (-p) := by
  have h_dvr := L.isDiscreteValuationRing
  -- `π` has order `1` over `K`, so `1 / e` over `ℚ_[p]`: `π ^ e` and `p` have the same valuation
  have h_one :=
    (isUniformiser_iff_irreducible.mpr ⟨_, hπ⟩).ordRat_eq_one L (π := .mk0 π (mod_cast hπ.ne_zero))
  -- `using!`: `h_one` is about `DiscreteUnits.ofBase` of `π`, equal to `π` only up to unfolding
  simpa [← dvd_dvd_iff_associated, ← ge_antisymm_iff, dvd_iff_valuationVia_le,
    valuationVia] using!
    (isUniformiser_ell.valuation_pow_eq_zpow_iff_mul_ordRat_eq isLocalGalois_padic _ 1).mpr
      (by simpa [h_ord] using h_one)

/-- A Kummer chart `k` for `Γ`, seen in `G_p` through `j = 𝒥.toGp`, fits the field fixed by
`j(Γ)`: the four properties that `exists_kummerChart` provides. -/
structure KummerChart.IsChartFor (Γ : Type) [Group Γ] [𝒥 : OverGp Γ p] (k : KummerChart ⟨Γ⟩) :
    Prop where
  /-- All of `j(Γ)` fixes `Λ` pointwise and `θ(z)`. -/
  fixes_thetaZ : ∀ g : Γ, k.FixesThetaZ (𝒥.toGp g)
  /-- The ramification index times the residue degree is the index `[G_p : j(Γ)]`. -/
  e_mul_f_eq_index : k.e * k.f = 𝒥.toGp.range.index
  /-- If `j(Γ)` contains the inertia group of `G_p`, the chart is unramified. -/
  isUnramified_of_inertia_le : inertiaGroup (Gp p) (intQpBar p) ≤ 𝒥.toGp.range → k.IsUnramified
  /-- `j(Γ)` contains an element `φ` with `φ x ≡ x ^ (p ^ f)` on the integers of `ℚ̄_p`, modulo
  their maximal ideal. -/
  exists_isFrob : ∃ φ ∈ 𝒥.toGp.range, IsFrob (intQpBar p) (p ^ k.f.val) φ

/-- The Kummer chart of the field fixed by j(Γ), where `Γ` carries a homomorphism j to G_p with open
image. There is a Kummer chart for Γ over Λ = W(F_{p^f}), with coordinate z (a Teichmüller lift in
A_inf) and E = z^e A + p with A a unit, that fits that field (`KummerChart.IsChartFor`): j(Γ) fixes
Λ and θ(z), ef = [G_p : j(Γ)], the chart is unramified if j(Γ) contains inertia, and j(Γ) contains a
Frobenius. -/
lemma exists_kummerChart (Γ : Type) [Group Γ] [𝒥 : OverGp Γ p] :
    ∃ k : KummerChart ⟨Γ⟩, KummerChart.IsChartFor Γ k := by
  -- Let `K` be the fixed field, with ramification index `e`, residue degree `f` and a uniformiser
  -- `π`, so `π ^ e * v = -p`. Take the chart with `θ z = π`. As `θ` maps the power series onto the
  -- integers of `K`, the unit `v` lifts to a unit `A` and the fixer of the chart lies in
  -- `toGp.range`. `K` is local (`L`), with `e * f` the index, residue field of order `p ^ f`, order
  -- function `e` times that of `ℚ_[p]`, and `e = 1` if `toGp.range` contains inertia.
  -- These facts come from the fields of `IsLocalExtension`.
  obtain ⟨L, ⟨e, f, ⟨h_index, h_card, h_ord⟩, h_unram⟩, -⟩ :=
    IsLocalGalois.of_finite (k := ℚ_[p]) (A := intQpBar p) ⟨𝒥.toGp.range, 𝒥.isOpen_range.out⟩
  rw [residueCard_padic] at h_card
  -- a finite field has more than `p ^ 0 = 1` element
  have h_f_ne : f ≠ 0 := fun hf ↦ by simpa [hf, h_card] using L.finite_residue.one_lt_card
  lift f to ℕ+ using Nat.pos_of_ne_zero h_f_ne
  -- a Frobenius `φ` of `K`; the products of its powers with inertia are dense in `toGp.range`
  obtain ⟨⟨φ, hφ⟩, h_dense, -⟩ := L.frobenius_spec
  rw [h_card] at hφ h_dense
  have h_dvr := L.isDiscreteValuationRing
  obtain ⟨π, hπ⟩ : ∃ π : valRingBelow (localFieldOf Γ) (intQpBar p), Irreducible π :=
    h_dvr.exists_irreducible
  obtain ⟨v, hv⟩ : Associated (π ^ e) (-p) := associated_pow_neg_of_irreducible _ L h_ord hπ
  -- if `e = 1`, take `π = -p`
  wlog hv_one : e = 1 → v = 1 generalizing π v
  · have he : e = 1 := of_not_imp hv_one
    exact this _ ((irreducible_mul_units v).mpr hπ) 1 (by simp [he, ← hv]) fun _ ↦ rfl
  -- inertia and `φ` fix every `ζ` with `ζ ^ (p ^ f - 1) = 1`, hence so does all of `toGp.range`
  have h_fix (g : 𝒥.toGp.range) : FixesLambda f (g : Gp p) := by
    refine (fixes_roots_iff_fixesLambda _).mp fun ζ hζ ↦
      (h_dense hφ).induction_on g (isClosed_setOf_smul ζ fun x ↦ x = ζ) fun n ↦ ?_
    refine (apply_eq_pow_of_isFrob ((hφ.pow n.fst).mul_iff.mpr n.snd.prop)
      not_dvd_pow_sub_one hζ).trans ?_
    simp [pow_eq_pow_of_modEq ((Nat.modEq_sub one_le).pow _) hζ]
  -- `κ` is the inclusion of the integers of `K` in those of `ℂ_[p]`
  let κ : valRingBelow (localFieldOf Γ) (intQpBar p) →+* valRingCp p :=
    ((algebraMap ..).comp (localFieldOf Γ).val.toRingHom).restrict _ _ (by simp [← coe_nnnorm])
  -- `ev : Λ⟦X⟧ → A_inf` has `θ (ev X) = π`; each unit series `A` with `θ (ev A) = v` gives a chart
  obtain ⟨ev, h_evX, h_chart⟩ :=
    exists_chart_of_pow_mul_eq_neg f (v.map κ) (by simpa using congrArg κ hv)
  -- `O_C` is `π`-adically separated, since `p ∣ π ^ e`
  have h_sep : IsHausdorff (span {κ π}) OC := by
    refine ⟨fun x h ↦ eq_of_forall_pow_dvd_sub ↑p fun n ↦ ?_⟩
    grw [← map_natCast κ, neg_dvd.mp (Associated.dvd' ⟨v, hv⟩), map_pow, ← pow_mul,
      smodEq_span_pow_iff_dvd.mp (h _)]
  -- `θ` maps `Λ` into the integers of `K` (by `τ`), and every integer of `K` is a Teichmüller
  -- constant modulo `π` (`using!` below: the fact bounds `‖·‖`, the goal `‖·‖₊`)
  let τ : WittFq f →+* valRingBelow (localFieldOf Γ) (intQpBar p) :=
    (wittToQpBar.toRingHom.codRestrict (localFieldOf Γ) fun _ _ ↦
      smul_algebraMap_wittFq_eq_iff.mp (h_fix ..))
      |>.codRestrict _ fun a ↦ by simpa [← coe_wittToQpBar] using! (theta (algebraMap _ _ a)).prop
  have h_approx (x : valRingBelow (localFieldOf Γ) (intQpBar p)) :
      ∃ (n : (WittFq f)⟦X⟧) (y : valRingBelow (localFieldOf Γ) (intQpBar p)),
        κ x = theta (ev n) + κ π • κ y := by
    have h_fin := L.finite_residue
    have h_root : residue _ x ≠ 0 → residue _ x ^ (p ^ f.val - 1) = 1 := fun hx ↦ by
      simp [hx, ← h_card, FiniteField.pow_card_sub_one_eq_one]
    obtain ⟨a, ha⟩ := exists_flatFq_teichmuller_eq ((residue _).comp τ) (residue _ x) h_root
    obtain ⟨y, hy⟩ : π ∣ x - τ (teichmuller p a) := by
      rw [← mem_span_singleton, ← hπ.maximalIdeal_eq]
      exact Ideal.Quotient.eq.mp ha.symm
    use C (teichmuller p a), y
    simpa [eq_add_of_sub_eq' hy, C_eq_algebraMap] using Subtype.ext coe_wittToQpBar
  -- so all of them are values of `θ ∘ ev`, by successive approximation
  have h_lift (x : valRingBelow (localFieldOf Γ) (intQpBar p)) :
      ∃ n : (WittFq f)⟦X⟧, theta (ev n) = κ x :=
    mem_range_of_approx (π := (X : (WittFq f)⟦X⟧)) (π' := κ π)
      (theta.comp ev.toRingHom).toAddMonoidHom (by simp [h_evX]) κ h_approx x
  choose V hV using h_lift
  -- the lift `V v - V 1 + 1` of `v` is a unit, and it is `1` if `v = 1`
  have hA : IsUnit (V v - V 1 + 1) := by
    refine (IsUnit.mul_iff.mp (isUnit_of_mem_nonunits_one_sub_self (_ * V ↑v⁻¹) fun h ↦ ?_)).left
    simpa [hV, ← map_mul κ] using (h.map ev).map theta
  obtain ⟨c, rfl, rfl, hu, rfl, hc⟩ := h_chart hA.unit (by simp [hV])
  -- `toGp.range` fixes the constants, and it fixes `θ z = π`, which lies in `K`
  have h_chart_fix (g : Γ) : c.FixesThetaZ (𝒥.toGp g) := by
    refine ⟨h_fix ⟨𝒥.toGp g, g, rfl⟩, ?_⟩
    simp [hu, c.z_eq_teichmuller, κ, ← coe_eq, mem_localFieldOf.mp, Subtype.ext_iff]
  -- what fixes the chart fixes each `x` in `K`, as `x` or its inverse is an integer
  have h_sees (σ : Gp p) (hσ : c.FixesThetaZ σ) : σ ∈ 𝒥.toGp.range := by
    refine (fixingSubgroup_fixedFieldOf 𝒥.toGp.range).le fun x ↦ ?_
    -- the two cases are alike: `x` or `x⁻¹` is `θ` of an element of the chart ring
    obtain h | h := (valRingBelow (localFieldOf Γ) (intQpBar p)).mem_or_inv_mem x <;>
      simpa [hV, κ, ← coe_eq, Subtype.ext_iff] using
        c.smul_theta_of_fixesThetaZ hσ ⟨_, V ⟨_, h⟩, rfl⟩
  -- the inertia group of `K`, inside `toGp.range`, is transitive on the roots of `π`
  have h_roots {x y : PadicAlgCl p} {n : ℕ} (hn : 0 < n)
      (hx : x ^ n = ((π : localFieldOf Γ) : PadicAlgCl p)) (hy : y ^ n = x ^ n) :
      ∃ g ∈ 𝒥.toGp.range, g • x = y := by
    obtain ⟨g, -, hg_smul⟩ := L.exists_inertia_smul_eq_of_pow_eq
      (π := .mk0 π.val (mod_cast hπ.ne_zero)) (isUniformiser_iff_irreducible.mpr ⟨_, hπ⟩) hn hx hy
    exact ⟨g, g.prop, hg_smul⟩
  have h_kummer (l : ℕ) : ∃ g : Γ, 𝒥.toGp g • (c.z : Ainf) = teichmuller p epsTilt ^ l * c.z :=
    c.exists_smul_z_eq_of_transitive Γ h_roots (by simp [hu, κ, coe_eq]) l
  refine ⟨{ chart := c, subgroup := ⊤, index_coprime := by simp, fixes := fun g ↦ h_chart_fix g,
            isChartOf := by simpa [Chart.IsChartOf] using h_sees, nearOne_le := by simp,
            exists_smul_z := by simpa using h_kummer },
    h_chart_fix, h_index, fun h ↦ ?_, φ, φ.prop, hφ⟩
  -- if `toGp.range` contains inertia, then `e = 1`, so `v = 1` and its lift is `1`
  simp [KummerChart.IsUnramified, KummerChart.differentBound, Chart.E, hc.eq, h_unram h, hv_one]

end KummerChartExists

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.FixedRatios
attribute [-instance] _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bounded poles, φ-fixed elements of B_max, and ratios of periods fixed near 1

The period ring `B = B⁺[1/μ]` (`New.Period.Bmax`, `New.Period.BPlus`) lies inside `B_dR`, and `φ`
denotes its Frobenius. This file shows that bounded poles of the `φ^n y` control the denominators
of `y` in `μ`, and that a `φ`-fixed element of `B` lying in `B_dR⁺` is in `ℚ_[p]`. Using charts
(`New.Lift.Chart`), it shows that a ratio of two periods that is fixed by an open subgroup of `G_p`
lies in `W(𝔽_q)[1/p]` for some `q`.

## Main definitions and results

* `New.Period.pow_smul_mem_range_BPlus`: if the image of `φ^n(y)` in `B_dR` lies in
  `t^(−a)B_dR⁺` for every `n ≥ 0`, then `ν^a y` lies in the image of `B⁺` for every `ν` in `A_inf`
  divisible by `μ`.
* `New.Period.Bmax.exists_padic_eq_of_frobEnd_fixed`: kernel in the fundamental exact sequence: an
  element `y` of `B` with `φ(y) = y` whose image in `B_dR` lies in `B_dR⁺` belongs to `ℚ_[p]`.
* `New.Period.exists_pow_mul_eq_wittFq_mul_of_isChartOf`, `New.Period.Bmax.exists_witt_ratio`: a
  ratio of two periods that is fixed by an open subgroup of `G_p` lies in `W(𝔽_q)[1/p]` for some
  `q`, for a given chart and in general.

Notions from other files:
* `New.Period.BdRPlus`: the ξ-adic completion of B⁺, with fraction field `New.Period.BdR`.
* `New.Period.BPlus`, `New.Period.Bmax`: B⁺ = A_max[1/p] and B = B⁺[1/μ], μ = [ε] − 1.
* `New.Lift.Chart.bicommutant`: the S-algebra S_B of the y in B⁺ whose multiplication commutes with
  every S-linear endomorphism of B⁺ that keeps the image of A_max.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity` for sources.
-/

/-! ## Bounded poles and φ-fixed elements of B in B_dR⁺ -/

/-!
## Regularity of the period ring B

A chart (`New.Lift.Chart`) is a map `W(𝔽_q)⟦X⟧ → A_inf` with image `S = c.S`, sending `X` to
`z = c.z`. For `j : Γ → G_p`, `c.IsChartOf j` says that every `g` in `G_p` that fixes `θ(S)`
pointwise lies in `j Γ`. `c.extendToBPlus f` extends an `S`-linear map `f` of `A_inf` to `B⁺`,
linearly over `c.bicommutant`. `New.Period.localFieldOf Γ` is the subfield of `Q̄_p` fixed by `j Γ`,
and `New.Lift.WittFq f` is `W(𝔽_{p^f})`.
-/

namespace New

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.BPlus _root_.GRHReadable.New.Period.BdRPlus _root_.GRHReadable.New.Lift _root_.Polynomial _root_.IsLocalization _root_.IsScalarTower _root_.Algebra _root_.IsScalarTower.Algebra _root_.IsSeparable _root_.Algebra.IsSeparable _root_.algebraMap

variable {p : ℕ} [ThePrime p] {Γ : Type} [Group Γ] [𝒥 : OverGp Γ p] {c : Chart}

/-- Newton's iteration: if `x` is a root of a separable polynomial over `K` and lies in the image
of `T` modulo `π`, then it lies in the image of `T` modulo every power of `π`. -/
lemma exists_pow_dvd_sub_of_separable {K T R : Type*} [Field K] [CommRing T] [CommRing R]
    [Algebra K T] [Algebra K R] [Algebra T R] [IsScalarTower K T R] {P : K[X]} (hP : P.Separable)
    {x π : R} (hx : aeval x P = 0) {t : T} (ht : π ∣ algebraMap T R t - x) (m : ℕ) :
    ∃ s : T, π ^ m ∣ algebraMap T R s - x := by
  -- with `g P' ≡ 1` modulo `P`, the polynomial `F = X - g P` has `F x = x` and `F' x = 0`
  obtain ⟨f₀, g, h_bezout⟩ : ∃ f₀ g : K[X], f₀ * P + g * derivative P = 1 := hP
  let F : K[X] := X - g * P
  have h_gP' : aeval x g * aeval x (derivative P) = 1 := by
    simpa [hx] using congrArg (aeval x) h_bezout
  -- each step squares the modulus, so prove the claim for `π ^ 2 ^ n`
  suffices h_two_pow : ∀ n : ℕ, ∃ s : T, π ^ 2 ^ n ∣ algebraMap T R s - x from
    (h_two_pow m).imp fun s ↦ (pow_dvd_pow π m.lt_two_pow_self.le).trans
  intro n
  induction n with
  | zero => exact ⟨t, by simpa using ht⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    -- by Taylor's formula `F s - x` is a multiple of `(s - x) ^ 2`
    obtain ⟨r, hr⟩ := (F.map (algebraMap K R)).binomExpansion x (algebraMap T R s - x)
    have h_taylor : algebraMap T R (aeval s F) - x = r * (algebraMap T R s - x) ^ 2 := by
      simp_all [aeval_algebraMap_apply, F]
    refine ⟨aeval s F, ?_⟩
    rw [h_taylor, pow_succ, pow_mul]
    exact (pow_dvd_pow_of_dvd hs 2).mul_left r

/-- Let `c` be a chart for `toGp` (`hc`): `c` is a Λ-algebra map Λ[[X]] → A_inf sending X to a
Teichmüller lift z, and every g in G_p fixing Λ pointwise and fixing θ(z) lies in the image of
`toGp`. Let `a l` be finitely many elements of the field fixed by `toGp Γ`, `y l ∈ B⁺`, and `f` a
`c.S`-linear endomorphism of `A_inf`, with chosen `c.S`-linear extension `c.extendToBPlus f` to
`B⁺`. Then `∑ l, a l * y l` divides `∑ l, a l * c.extendToBPlus f (y l)` in `B_dR⁺`. In particular
the second sum vanishes if the first does. -/
lemma Lift.Chart.IsChartOf.dvd_extendToBPlus (hc : c.IsChartOf 𝒥.toGp) {ι : Type*} [Fintype ι]
    (a : ι → PadicAlgCl p) (ha : ∀ l : ι, a l ∈ localFieldOf Γ) (f : Ainf →ₗ[c.S] Ainf)
    (y : ι → BPlus) :
    ∑ l : ι, a l * algebraMap BPlus BdRPlus (y l) ∣
      ∑ l : ι, (a l : BdRPlus) * c.extendToBPlus f (y l) := by
  -- Approximate each `a l` modulo `ξ ^ m` by an element of `c.bicommutant`, over which
  -- `c.extendToBPlus f` is linear: every `ξ ^ m` that divides the first sum then divides the
  -- second, and `BdRPlus` is a DVR with uniformiser `ξ`.
  -- `T` is `c.bicommutant` as a `ℚ_[p]`-subalgebra (`ℤ_[p]`-linear maps on `BPlus` are
  -- `ℚ_[p]`-linear).
  have h_scalar (r : ℚ_[p]) : algebraMap ℚ_[p] BPlus r ∈ c.bicommutant := fun G _ ↦
    LinearMap.ext
      ((linearMap_compatibleSMul (nonZeroDivisors ℤ_[p]) ..).map_smul (G.restrictScalars ℤ_[p]) r)
  let T : Subalgebra ℚ_[p] BPlus := ⟨c.bicommutant.toSubsemiring, h_scalar⟩
  have h_approx (m : ℕ) (l : ι) : ∃ t : T, (xi : BdRPlus) ^ m ∣ t - a l := by
    -- by Galois theory `a l = θ t` with `t` in `T`: what fixes `θ` of `c.S` lies in `toGp Γ`
    have ha_fixed (g : Gp p)
        (hg : ∀ n : ℕ, ∀ x ∈ (c.thetaPhiInvS n).range, x ∈ T.map thetaBPlus → g • x = x) :
        g (a l) = a l := by
      have h_fix (s : c.S) : g • c.thetaPhiInvS 0 s = c.thetaPhiInvS 0 s :=
        hg 0 _ ⟨s, rfl⟩ ⟨_, Chart.ainfToBPlus_mem_bicommutant _, thetaBPlus_ainf _⟩
      have h_const : FixesLambda c.f g := fun b ↦ by
        simpa [smul_algebraMap_wittFq_eq_iff, thetaPhiInv, ← coe_wittToQpBar] using
          h_fix ⟨_, c.S.algebraMap_mem b⟩
      have h_range : g ∈ 𝒥.toGp.range := hc g ⟨h_const, Subtype.ext (h_fix c.z)⟩
      exact ha l ⟨g, h_range⟩
    obtain ⟨t, ht, h_theta⟩ : (a l : ℂ_[p]) ∈ T.map thetaBPlus :=
      c.mem_of_fixed_thetaPhiInvS ha_fixed
    -- so `ξ ∣ t - a l`, which Newton's iteration improves to `ξ ^ m`
    have h_xi_dvd : (xi : BdRPlus) ∣ algebraMap T BdRPlus ⟨t, ht⟩ - a l := by
      simpa [← thetaBdR_eq_zero_iff, sub_eq_zero]
    exact exists_pow_dvd_sub_of_separable (isSeparable ℚ_[p] (a l))
      (by simp [aeval_algebraMap_apply]) h_xi_dvd m
  choose t ht using h_approx
  -- divisibility of `∑ a l * y l` by `ξ ^ m` can be read off in `BPlus`, with `t m l` for `a l`
  -- and `c.E`, an associate of `ξ` that lies in `c.S`, for `ξ`
  have h_iff (m : ℕ) (y : ι → BPlus) :
      algebraMap Ainf BPlus c.E ^ m ∣ ∑ l, (t m l : BPlus) * y l ↔
        (xi : BdRPlus) ^ m ∣ ∑ l, (a l : BdRPlus) * algebraMap BPlus BdRPlus (y l) := by
    have h_sum : (xi : BdRPlus) ^ m ∣
        ∑ l, (((t m l : BPlus) : BdRPlus) - a l) * algebraMap BPlus BdRPlus (y l) :=
      Finset.dvd_sum fun l _ ↦ (ht m l).mul_right _
    calc _ ↔ algebraMap Ainf BPlus xi ^ m ∣ ∑ l, (t m l : BPlus) * y l :=
          (c.associated_E_xi.map _).pow_pow.dvd_iff_dvd_left
      _ ↔ (xi : BdRPlus) ^ m ∣ algebraMap BPlus BdRPlus (∑ l, (t m l : BPlus) * y l) :=
          xi_pow_dvd_iff.symm
      _ ↔ _ := dvd_iff_dvd_of_dvd_sub (by simpa [sub_mul, Finset.sum_sub_distrib] using h_sum)
  -- `c.extendToBPlus f` is linear over `c.bicommutant`, which contains `c.E` and the `t m l`
  have h_pow (m : ℕ) :
      (xi : BdRPlus) ^ m ∣ ∑ l, (a l : BdRPlus) * algebraMap BPlus BdRPlus (y l) →
        (xi : BdRPlus) ^ m ∣
          ∑ l, (a l : BdRPlus) * algebraMap BPlus BdRPlus (c.extendToBPlus f (y l)) := by
    rw [← h_iff m y, ← h_iff m fun l ↦ c.extendToBPlus f (y l)]
    rintro ⟨u, hu⟩
    refine ⟨c.extendToBPlus f u, ?_⟩
    simpa [c.extendToBPlus_mul, pow_mem] using congrArg (c.extendToBPlus f) hu
  -- in a DVR, divisibility is a comparison of valuations, tested on the powers of `ξ`
  simpa [← IsDiscreteValuationRing.addVal_le_iff_dvd, prime_xi.irreducible,
    ENat.forall_natCast_le_iff_le] using h_pow

/-- If a nonzero `x` algebraic over the field `K ⊆ R` equals `z * v` with `z` in `R` and `v`
integral over `R`, then `z` is a unit of `R`. -/
lemma isUnit_of_isIntegral_eq_mul {K R L : Type*} [Field K] [CommRing R] [Field L] [Algebra K R]
    [Algebra R L] [Algebra K L] [IsScalarTower K R L] [FaithfulSMul R L] {x v : L} {z : R}
    (hx : IsIntegral K x) (hx₀ : x ≠ 0) (hv : IsIntegral R v) (hx_eq : x = algebraMap R L z * v) :
    IsUnit z := by
  -- `z` has the inverse `x⁻¹ * v` in the integral closure, and integral extensions reflect units
  have h_faithful : FaithfulSMul R (integralClosure R L) := .tower_bot R _ L
  refine .of_map (algebraMap R (integralClosure R L)) z
    (.of_mul_eq_one ⟨x⁻¹ * v, hx.inv.tower_top.mul hv⟩ (Subtype.ext ?_))
  simpa [mul_left_comm, inv_mul_eq_one₀ hx₀] using hx_eq

/-- Let `c` be a chart for `j = 𝒥.toGp`, let `a` lie in the field fixed by `j Γ`, and let
`B, C ∈ B⁺` satisfy `B = a C` in `B_dR`. Then the `i`-th extended coordinates of the chart satisfy
the same relation: `extendedCoord i B = a * extendedCoord i C` in `B_dR`. -/
lemma Lift.Chart.IsChartOf.extendedCoord_eq_mul_of_eq_mul (hc : c.IsChartOf 𝒥.toGp)
    {a : PadicAlgCl p} (ha : a ∈ localFieldOf Γ) {B C : BPlus}
    (hBC : algebraMap BPlus BdR B = algebraMap (PadicAlgCl p) BdR a * algebraMap BPlus BdR C)
    (i : c.adicBasis.Index) :
    algebraMap BPlus BdR (c.extendedCoord i B) =
      algebraMap (PadicAlgCl p) BdR a * algebraMap BPlus BdR (c.extendedCoord i C) := by
  -- `B - a C` divides `extendedCoord i B - a extendedCoord i C` in `B_dR⁺`, and it is zero
  obtain ⟨q, h_coord⟩ := hc.dvd_extendToBPlus ![1, -a] (by simpa using ha)
    (Algebra.linearMap c.S Ainf ∘ₗ c.adicBasis.coord i) ![B, C]
  have h_coord_BdR : algebraMap BPlus BdR (c.extendedCoord i B) -
        algebraMap (PadicAlgCl p) BdR a * algebraMap BPlus BdR (c.extendedCoord i C) =
      (algebraMap BPlus BdR B - algebraMap (PadicAlgCl p) BdR a * algebraMap BPlus BdR C) * q := by
    simpa [← coe_inj _ BdR, ← IsScalarTower.algebraMap_apply, sub_eq_add_neg] using h_coord
  rwa [hBC, sub_self, zero_mul, sub_eq_zero] at h_coord_BdR

/-- Let `b, b' ∈ B` and `α ∈ B_dR` with `b = α b'` in `B_dR`, and let `w₀, w₁ ∈ W(𝔽_{p^f})` with
`w₁ ≠ 0` and `α w₁ = w₀`. Then `p ^ r b = w b'` for some `r` and some `w ∈ W(𝔽_{p^f})`. -/
lemma Period.exists_pow_mul_eq_wittFq_mul_of_mul_eq {f : ℕ+} {b b' : Bmax} {α : BdR}
    (hab : algebraMap Bmax BdR b = α * algebraMap Bmax BdR b') {w₀ w₁ : WittFq f} (hw₁ : w₁ ≠ 0)
    (h_mul : α * algebraMap Ainf BdR (algebraMap (WittFq f) Ainf w₁) =
      algebraMap Ainf BdR (algebraMap (WittFq f) Ainf w₀)) :
    ∃ r : ℕ, ∃ w : WittFq f, p ^ r * b = (w : Ainf) * b' := by
  -- with `w₁ = p ^ r * u` for a unit `u`, `h_mul` gives `p ^ r * α = u⁻¹ * w₀`
  obtain ⟨r, u, rfl⟩ : ∃ (r : ℕ) (u : (WittFq f)ˣ), w₁ = p ^ r * u :=
    w₁.exists_eq_pow_p_mul' hw₁
  have hα : (p : BdR) ^ r * α =
      algebraMap Ainf BdR (algebraMap (WittFq f) Ainf (↑u⁻¹ * w₀)) := by
    rw [map_mul, map_mul, ← h_mul, mul_left_comm, ← map_mul, ← map_mul,
      mul_left_comm (↑u⁻¹ : WittFq f), u.inv_mul]
    simp [mul_comm]
  refine ⟨r, ↑u⁻¹ * w₀, (coe_inj _ BdR).mp ?_⟩
  simpa [← IsScalarTower.algebraMap_apply, hab, ← mul_assoc] using
    congrArg (fun x : BdR ↦ x * algebraMap Bmax BdR b') hα

/-- Let `γ 0, γ 1` lie in `c.bicommutant`, not both divisible by `z = c.z`, with `γ 0 = a γ 1` in
`B_dR` for some `a ∈ Q̄_p`. Here `c.bicommutant` is the ring S_B of elements of `B⁺` commuting with
every `c.S`-linear map of `B⁺` that keeps the image of A_max, and `z` is the image of `X` under the
chart. Then `a w₁ = w₀` in `B_dR` for some `w₀, w₁ ∈ W(𝔽_{p^f})`, `f = c.f`, with `w₁ ≠ 0`. -/
lemma Lift.Chart.exists_wittFq_mul_eq_of_eq_mul {a : PadicAlgCl p} {γ : Fin 2 → BPlus}
    (hγ_mem : ∀ l : Fin 2, γ l ∈ c.bicommutant)
    (h_not_dvd : ¬(fun _ : Fin 2 ↦ Chart.ainfToBPlus c.z : Fin 2 → BPlus) ∣ γ)
    (hγa : algebraMap BPlus BdR (γ 0) =
      algebraMap (PadicAlgCl p) BdR a * algebraMap BPlus BdR (γ 1)) :
    ∃ w₀ w₁ : WittFq c.f, w₁ ≠ 0 ∧
      (a : BdR) * algebraMap Ainf BdR (algebraMap (WittFq c.f) Ainf w₁) =
        algebraMap Ainf BdR (algebraMap (WittFq c.f) Ainf w₀) := by
  -- reduce modulo `z`: `p ^ m * γ l = w l + z * u l` with `w l` in `WittFq c.f`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ l : Fin 2, ∃ w : WittFq c.f, ∃ u ∈ c.bicommutant,
      p ^ m * γ l =
        Chart.ainfToBPlus (algebraMap (WittFq c.f) Ainf w) + Chart.ainfToBPlus c.z * u :=
    (Filter.eventually_all.mpr fun l ↦ c.eventually_exists_pow_mul_eq_add_z_mul (hγ_mem l)).exists
  choose w u hu_mem h_dec using hm
  have hw_int (v : WittFq c.f) : IsIntegral ℚ_[p] ((v : Ainf) : BdR) :=
    (IsIntegral.of_finite ℤ_[p] _).algebraMap.algebraMap.tower_top
  have ha_int : IsIntegral ℚ_[p] (a : BdR) := (isIntegral ℚ_[p] a).algebraMap
  -- `a w 1 - w 0` is algebraic over `ℚ_[p]` and, by `hγa` and `h_dec`, a multiple of `z`;
  -- if it were not zero, `z` would be a unit of `BPlus` and would divide `γ`
  have h_aw : (a : BdR) * (w 1 : Ainf) = (w 0 : Ainf) := by
    by_contra h_ne
    -- `w 0 + z u 0 = p ^ m γ 0 = a p ^ m γ 1 = a (w 1 + z u 1)`
    have h_dec_BdR (l : Fin 2) : (p : BdR) ^ m * (γ l : BdR) =
        ((w l : Ainf) : BdR) + ((c.z : Ainf) : BdR) * (u l : BdR) := by
      simpa [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap BPlus BdR) (h_dec l)
    have h_eq : (a : BdR) * ((w 1 : Ainf) : BdR) - ((w 0 : Ainf) : BdR) =
        ((c.z : Ainf) : BdR) * ((u 0 : BdR) - (u 1 : BdR) * (a : BdR)) := by
      linear_combination h_dec_BdR 0 - (a : BdR) * h_dec_BdR 1 - (p : BdR) ^ m * hγa
    have h_alg : IsIntegral ℚ_[p] ((a : BdR) * (w 1 : Ainf) - (w 0 : Ainf)) :=
      (ha_int.mul (hw_int _)).sub (hw_int _)
    have h_int : IsIntegral BPlus ((u 0 : BdR) - u 1 • (a : BdR)) :=
      isIntegral_algebraMap.sub (ha_int.tower_top.smul (u 1))
    have hz_unit : IsUnit (Chart.ainfToBPlus c.z : BPlus) :=
      isUnit_of_isIntegral_eq_mul h_alg (sub_ne_zero.mpr h_ne) h_int
        (by simpa [smul_def, ← IsScalarTower.algebraMap_apply] using h_eq)
    exact h_not_dvd (Pi.isUnit_iff.mpr fun _ ↦ hz_unit).dvd
  -- `w 1 ≠ 0`: otherwise `w 0 = 0` too, and `z` would divide `p ^ m * γ l`, hence `γ`
  refine ⟨w 0, w 1, fun hw₁_zero ↦ h_not_dvd ?_, h_aw⟩
  have hw₀_zero : algebraMap (WittFq c.f) Ainf (w 0) = 0 := by simpa [hw₁_zero] using h_aw.symm
  have h_pγ : (fun _ : Fin 2 ↦ (p : BPlus) ^ m) * γ = (fun _ ↦ Chart.ainfToBPlus c.z) * u := by
    simp [funext_iff, h_dec, hw₀_zero, hw₁_zero]
  have h_unit : IsUnit fun _ : Fin 2 ↦ (p : BPlus) ^ m := Pi.isUnit_iff.mpr fun _ ↦ isUnit_p.pow m
  exact h_unit.dvd_mul_left.mp ⟨u, h_pγ⟩

/-- Let `j = 𝒥.toGp : Γ → G_p` have open image, and let `c` be a chart for j (`c.IsChartOf`: every g
that fixes θ(S) pointwise lies in j Γ), S the ring of the chart over W(F_{p^f}), f = `c.f`. If b,
b' ∈ B, b' ≠ 0 and g(b)b' = b·g(b') for all g in Γ, then p^m b = wb' for some m and some
w ∈ W(F_{p^f}).

Part of Fontaine's theorem on Galois invariants of the fraction field of the crystalline period
ring: only the nontrivial inclusion, with denominators cleared. -/
lemma Period.exists_pow_mul_eq_wittFq_mul_of_isChartOf (hc : c.IsChartOf 𝒥.toGp) {b b' : Bmax}
    (hb' : b' ≠ 0) (h_ratio : ∀ g : Γ, b' * 𝒥.toGp g • b = toGp g • b' * b) :
    ∃ m : ℕ, ∃ w : WittFq c.f, p ^ m * b = (w : Ainf) * b' := by
  -- The quotient `b / b'` in `BdR` is fixed by `toGp Γ`, so it is some `a` in `localFieldOf Γ`
  -- (the invariants of `BdR` under an open subgroup). A coordinate of the chart turns
  -- `b = a b'` into a relation in `c.bicommutant`, which is then reduced modulo `z = c.z`.
  obtain ⟨a, ha, hab⟩ : ∃ a ∈ localFieldOf Γ,
      algebraMap Bmax BdR b = algebraMap (PadicAlgCl p) BdR a * algebraMap Bmax BdR b' := by
    have h_fixed (g : Γ) :
        𝒥.toGp g • ((b : BdR) / b') - (b : BdR) / b' ∈ (⊥ : Submodule BdRPlus BdR) := by
      have h_ne : toGp g • b' ≠ 0 := by simpa [smul_eq_zero_iff_eq] using hb'
      simp_all [smul_div₀', ← map_mul, field, mul_comm]
    obtain ⟨⟨a, ha⟩, h_eq⟩ := BdR.exists_sub_mem_of_smul_sub_mem Γ ⊥ h_fixed
    exact ⟨a, ha, by simpa [sub_eq_zero, div_eq_iff, hb'] using h_eq⟩
  -- clear denominators: `B = b d` and `C = b' d` lie in `BPlus` for a power `d` of `μ`
  obtain ⟨B, C, d, hB, hC⟩ : ∃ B C : BPlus, ∃ d : Submonoid.powers (mu : BPlus),
      b * algebraMap BPlus Bmax d = algebraMap BPlus Bmax B ∧
        b' * algebraMap BPlus Bmax d = algebraMap BPlus Bmax C :=
    surj₂ (.powers (mu : BPlus)) _ b b'
  have hBC : algebraMap BPlus BdR B =
      algebraMap (PadicAlgCl p) BdR a * algebraMap BPlus BdR C := by
    rw [IsScalarTower.algebraMap_apply BPlus Bmax BdR B,
      IsScalarTower.algebraMap_apply BPlus Bmax BdR C, ← hB, ← hC, map_mul, map_mul, hab, mul_assoc]
  -- some coordinate of `C` is not zero, as `C` is the `p`-adic limit of its coordinate expansions
  obtain ⟨i, hi⟩ : ∃ i : c.adicBasis.Index, c.extendedCoord i C ≠ 0 := by
    by_contra! h_zero
    have hC_zero : C = 0 := eq_zero_of_p_pow_amaxImage fun m ↦ by
      simpa [h_zero] using (c.eventually_approx_sum_extendedCoord C m).exists
    -- then `b' d = 0` with `d` a unit, so `b' = 0`
    rw [hC_zero, map_zero, (IsLocalization.map_units Bmax d).mul_left_eq_zero] at hC
    exact hb' hC
  -- the `i`-th coordinates of `B`, `C` are `z ^ n * γ`, with `γ 0`, `γ 1` not both divisible by `z`
  obtain ⟨n, γ, hγ, h_not_dvd⟩ := exists_eq_pow_mul_of_not_forall_dvd
    (fun _ ↦ Chart.ainfToBPlus c.z) (c.extendedCoord i ∘ ![B, C])
    fun h_dvd ↦ hi (c.eq_zero_of_z_pow_dvd fun n ↦ pi_dvd_iff.mp (h_dvd n) 1)
  replace hγ (l : Fin 2) : c.extendedCoord i (![B, C] l) = Chart.ainfToBPlus c.z ^ n * γ l :=
    congrFun hγ l
  have hzn : (Chart.ainfToBPlus c.z : BPlus) ^ n ≠ 0 :=
    left_ne_zero_of_mul ((hγ 1).symm.trans_ne hi)
  have hγ_mem (l : Fin 2) : γ l ∈ c.bicommutant := by
    refine c.mem_bicommutant_of_mul (by bound) hzn ?_
    simpa only [← hγ l] using c.extendedCoord_mem_bicommutant i (![B, C] l)
  -- as `B = a C`, the `i`-th coordinates satisfy `z ^ n γ 0 = a z ^ n γ 1`; cancel `z ^ n`
  have h_coord : algebraMap BPlus BdR (Chart.ainfToBPlus c.z ^ n * γ 0) =
      algebraMap (PadicAlgCl p) BdR a *
        algebraMap BPlus BdR (Chart.ainfToBPlus c.z ^ n * γ 1) := by
    rw [← hγ, ← hγ]
    exact hc.extendedCoord_eq_mul_of_eq_mul ha hBC i
  rw [map_mul, map_mul, mul_left_comm, mul_right_inj' (by simpa using hzn)] at h_coord
  -- reduce `p ^ m γ l` modulo `z`: `a w₁ = w₀` with `w₀, w₁` in `WittFq c.f`, `w₁ ≠ 0`
  obtain ⟨w₀, w₁, hw₁, h_mul⟩ := Chart.exists_wittFq_mul_eq_of_eq_mul hγ_mem h_not_dvd h_coord
  exact exists_pow_mul_eq_wittFq_mul_of_mul_eq hab hw₁ h_mul

/-- If a, b ∈ B, b ≠ 0 and g(a)b = a·g(b) for all g near 1 in G_p, then p^n a = wb for some n, some
f and some w ∈ W(F_{p^f}).

A form of Fontaine's computation of the Galois invariants of the fraction field of the crystalline
period ring: a quotient a/b fixed by all g near 1 lies in W(F_{p^f})[1/p] for some unspecified
degree f. -/
lemma Period.Bmax.exists_witt_ratio {a b : Bmax} (hb : b ≠ 0)
    (h_ratio : ∀ᶠ g : Gp p in nhds 1, b * g • a = g • b * a) :
    ∃ (f : ℕ+) (n : ℕ), ∃ w : WittFq f, p ^ n * a = (w : Ainf) * b := by
  -- The relation holds on an open subgroup `U`; apply `exists_pow_mul_eq_wittFq_mul_of_isChartOf`
  -- to a chart for `U`.
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup (Gp p), (U : Set (Gp p)) ⊆ {g | b * g • a = g • b * a} :=
    NonarchimedeanGroup.is_nonarchimedean _ h_ratio
  let instU : OverGp U.toSubgroup p := ⟨U.toSubgroup.subtype, ⟨by simpa using U.isOpen⟩⟩
  obtain ⟨k, -⟩ := exists_kummerChart U.toSubgroup
  exact ⟨_, exists_pow_mul_eq_wittFq_mul_of_isChartOf k.chart_isChartOf hb fun g ↦ hU g.property⟩

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.HodgeTateJumps
attribute [-instance] _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hodge frames and Hodge–Tate jumps under operations on representations

This file works with the period ring B_dR⁺, its uniformiser `t` and its residue map θ to ℂ_p. An
invertible matrix `U` of de Rham periods with `N g · g U = U` for `g` near 1 is brought into the
form `New.Period.hodgeMatrix W k` by an algebraic change of basis, and the columns of θ(W) are then
Hodge–Tate vectors. From this the file builds Hodge–Tate frames of potentially crystalline
representations, counts their jumps, and computes the jumps under base change, restriction of
scalars, twists, duals and submodules of products.

## Main definitions and results

* `New.Period.exists_isHodgeFrame`: an invertible `U` over B_dR with `N g · g U = U` becomes
  `hodgeMatrix W k`, with `W` invertible over B_dR⁺, after an algebraic change of basis of
  determinant 1.
* `New.Period.IsPotentiallyCrystalline.exists_isHodgeTateFrame`: there is an invertible `P` over
  `ℂ_[p]` whose columns are Hodge–Tate vectors of weights `k` (`New.Period.IsHodgeTateFrame`); the
  `k i` are the jumps, and the rows of `P⁻¹` form a basis of Hodge–Tate maps
  (`New.Period.hodgeTateMaps`).
* `New.Period.IsPotentiallyCrystalline.exists_hasJumps`: the number of jumps is the rank.
* `New.Period.jump_baseChange`, `New.Period.IsPotentiallyCrystalline.sum_jump_eq_jump_overZp`:
  extension, restriction of scalars.
* `New.Period.jump_twist_of_period`, `New.Period.jump_twist_cyclotomicGp`,
  `New.Period.hasJumps_of_cyclotomicGp_zpow`: twists shift jumps.
* `New.Period.exists_jump_of_jointly_injective`: a jump of a submodule of ∏ S_i is a jump of some
  S_i.

Notions from other files:
* `New.Period.BdRPlus`, `New.Period.BdR` (built for the prime p fixed by the instance `ThePrime p`,
  hence written without `p`): the discrete valuation ring B_dR⁺, with uniformiser `t`
  (`New.Period.tPeriod`) and residue map θ to ℂ_p (`New.Period.thetaBdR`), and its fraction field
  B_dR.
* `New.cyclotomicGp`: The p-adic cyclotomic character χ of G_p = Gal(Q̄_p over Q_p) (`New.Gp`);
  `New.Period.χ` is its composite with `toGp : Γ → G_p`, the map supplied by the class `OverGp Γ p`;
  the "open image" of `toGp` assumed in the lemmas comes with this class.
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along `toGp` of the filter of
  neighbourhoods of the identity.
* `New.Period.IsPotentiallyCrystalline`: ρ is potentially crystalline: the vectors of Bmax ⊗ T (Bmax
  the crystalline period ring B_max, a ℤ_p-algebra on which G_p acts) fixed by `toGp g ⊗ ρ g` for
  `g` near 1 span Bmax ⊗ T.
* `New.Period.hodgeTateMaps`, `New.Period.jump`: the space of γ-semilinear forms f on T with f(g
  x) = χ(g)^(−u) · g f(x) for g near 1, and its dimension, the multiplicity of the jump u.
* `New.Period.overZp`: A representation of Γ on a module T over a Z_p-algebra R, regarded as a
  Z_p-linear representation.
* `New.Period.HasJumps`: The property of a multiset J of integers that for every integer u the
  multiplicity of the jump u of T at γ equals its count in J.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity` for sources.
-/

noncomputable section

namespace New.Period

/-!
## The Hodge frame of a Galois-invariant matrix of de Rham periods

`New.Period.BdRPlus` is the discrete valuation ring B_dR⁺ with uniformiser `t`
(`New.Period.tPeriod`; `New.Period.tUnit` as a unit of the field B_dR) and residue map
`New.Period.thetaBdR` to ℂ_p. Galois acts on `t` by the cyclotomic character.

* `New.Period.hodgeMatrix W k`: the matrix `W · diag (t ^ k i)`.

Group elements are `toGp g` with `g` along a filter `F` coarser than `New.Period.nearOne Γ`.
-/

/-!
## Hodge–Tate frames and jumps of potentially crystalline modules

For `ρ` potentially crystalline (`New.Period.IsPotentiallyCrystalline`) on a free `R`-module with
basis `e`, with `R` algebraic over `ℤ_[p]` and `toGp` of open image, the Hodge–Tate decomposition is
written in matrices.

The frame is the image under θ (`New.Period.thetaBdR`) of a basis adapted to the Hodge filtration
(`New.Period.exists_isHodgeFrame`).
-/

/-!
## Hodge–Tate jumps under operations on representations

Here Γ maps to G_p by `toGp`, with open image, and acts on an R-module T; γ : R → ℂ_p is a
ℤ_p-algebra map. `New.Period.hodgeTateMaps ρ γ u` is the Q̄_p-space of γ-semilinear forms f on T
with f(g x) = χ(g)^(−u) · g f(x) for g near 1 (`New.Period.nearOne`), and `New.Period.jump ρ γ u`,
its dimension, is the multiplicity of the jump u; so χ^c has the jump −c.

* `New.Period.jump_baseChange`, `New.Period.jump_twist_of_period`: extension of scalars, twists.
* `New.Period.exists_jump_bound`: the jumps at γ are bounded.
* `New.Period.jump_eq_of_pairing`: duals.
-/

section Jumps

open _root_.LinearEquiv _root_.Filter _root_.Module _root_.Submodule _root_.LinearMap _root_.GRHReadable.Finset _root_.Finset _root_.Algebra _root_.RingHomClass _root_.Fintype _root_.GRHReadable.Finite _root_.Finite _root_.Module.Finite _root_.IsAlgebraic _root_.Algebra.IsAlgebraic _root_.GRHReadable.Matrix _root_.Matrix

section

variable {p : ℕ} [ThePrime p]
  {Γ R T T' R' ι κ : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [AddCommGroup T'] [OverGp Γ p]
  {ρ ρ' : Representation R Γ T} [CommRing R'] [Module R' T'] [Algebra ℤ_[p] R']
  {σ : Representation R' Γ T'} {γ' : R' →ₐ[ℤ_[p]] ℂ_[p]} {φ : R' →+* R} {u : ℤ}
  {γ : R →ₐ[ℤ_[p]] ℂ_[p]} [Module.Finite R T]
  [Algebra.IsAlgebraic ℤ_[p] R] [Free R T] [IsDomain R] [Fintype κ]
  {S : ι → Type _} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module ℤ_[p] (S i)]
  [∀ i, IsScalarTower ℤ_[p] R (S i)] [∀ i, Free R (S i)] [∀ i, Module.Finite R (S i)]
  {τ : ∀ i : ι, Representation R Γ (S i)} (h_potCrys : ∀ i : ι, IsPotentiallyCrystalline (τ i))
  (e : Basis κ R' T') {δ : ι → R →ₐ[ℤ_[p]] ℂ_[p]} [∀ i, RingHomCompTriple φ (toRingHom (δ i)) γ']
  (f : ∀ i : ι, T' →ₛₗ[φ] S i)
  (h_equiv : ∀ i : ι, ∀ᶠ g : Γ in nearOne Γ, ∀ x : T', f i (σ g x) = τ i g (f i x))
  (h_indep :
    LinearIndependent ℂ_[p] fun (a : κ) (l : Σ i : ι, Fin (finrank R (S i))) ↦
      δ l.fst ((finBasis R (S l.fst)).coord l.snd (f l.fst (e a))))

/-! ### Modules that map to a family S_i -/

variable [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [Module ℤ_[p] T'] [FaithfulSMul ℤ_[p] R]
  (f : ∀ i : ι, T' →ₗ[ℤ_[p]] S i) (e : Basis κ ℤ_[p] T')

/-! ### Restriction of scalars from R to ℤ_p -/

/-- Let R ⊃ Z_p be an algebraic domain and each S_i finite free over R. Let the f_i: T' → S_i be
Z_p-linear and jointly injective, and let (e_a) be a finite Z_p-basis of T'. Then the vectors
v_a = (γ(l-th coordinate of f_i e_a))_{i,γ,l} are C_p-linearly independent, where γ runs over the
Z_p-algebra maps R → C_p. -/
lemma linearIndependent_algHom_coord (h_inj : ∀ x : T', (∀ i : ι, f i x = 0) → x = 0) :
    LinearIndependent ℂ_[p]
      fun (a : κ) (l : Σ i : ι × (R →ₐ[ℤ_[p]] ℂ_[p]), Fin (finrank R (S i.fst))) ↦
        l.fst.snd ((finBasis R (S l.fst.fst)).coord l.snd (f l.fst.fst (e a))) := by
  classical
  -- The claim: the space of linear relations `a : κ → ℂ_[p]` among the vectors is zero. It is
  -- stable under the Galois group, so by `le_of_hodgeTate_stable` it suffices to kill the fixed
  -- algebraic relations of norm at most one. These have coefficients in `ℤ_[p]`.
  rw [Fintype.linearIndependent_iff', ← le_bot_iff]
  refine le_of_hodgeTate_stable le_top 0 _ ⊥ (fun a ha g ↦ ?_) ?_
  · -- Apply `g` to the relation at the embedding `g⁻¹ ∘ γ`.
    ext ⟨⟨i, γ⟩, l⟩
    simpa [smul_sum] using congrArg (fun y : ℂ_[p] ↦ g • y)
      (congrFun ha ⟨(i, (MulSemiringAction.toAlgHom _ _ g⁻¹).comp γ), l⟩)
  intro a _ h_rel h_norm _ _ h_fix
  obtain ⟨b, rfl⟩ : ∃ b : κ → ℚ_[p], (fun k ↦ algebraMap ℚ_[p] (PadicAlgCl p) (b k)) = a := by
    choose b hb using fun k ↦ (InfiniteGalois.mem_bot_iff_fixed (a k)).2 (h_fix k)
    exact ⟨b, funext hb⟩
  let c (k : κ) : ℤ_[p] := ⟨b k, by simpa using h_norm k⟩
  -- One embedding `γ` is enough: it is injective, as `R` is an algebraic domain.
  have γ : R →ₐ[ℤ_[p]] ℂ_[p] := IsAlgClosed.lift
  algebraize [γ.toRingHom]
  have hγ : Function.Injective γ := (faithfulSMul_tower_top ℤ_[p] R _).algebraMap_injective
  have h_coord (i : ι) (l : Fin (finrank R (S i))) :
      (finBasis R (S i)).coord l (f i (∑ k, c k • e k)) = 0 :=
    -- the relation `h_rel` at the embedding `γ`
    (map_eq_zero_iff γ hγ).1 (by simpa [smul_def'] using! congrFun h_rel ⟨(i, γ), l⟩)
  have h_sum : ∑ k, c k • e k = 0 :=
    h_inj _ fun i ↦ (finBasis R (S i)).forall_coord_eq_zero_iff.1 (h_coord i)
  have hc (k : κ) : c k = 0 := linearIndependent_iff.1 e.linearIndependent c h_sum k
  simpa [c, funext_iff] using fun k ↦ congrArg Subtype.val (hc k)

variable [Module.Finite ℤ_[p] R]

/-- The ℤ_p-algebra maps R → ℂ_p, finitely many as R is finite over ℤ_p, form a `Fintype`. -/
instance instFintypeAlgHomPadicIntPadicComplex_solutions : Fintype (R →ₐ[ℤ_[p]] ℂ_[p]) := ofFinite _

/-- A domain R that is finite free over ℤ_p has rank_{ℤ_p} R embeddings into ℂ_p over ℤ_p. -/
@[simp]
lemma card_algHom_eq_finrank : Fintype.card (R →ₐ[ℤ_[p]] ℂ_[p]) = finrank ℤ_[p] R := by
  refine le_antisymm (card_eq_nat_card.trans_le (card_algHom_le_finrank ℤ_[p] R ℂ_[p])) ?_
  -- The values of the embeddings on a basis of `R` give `finrank ℤ_[p] R` independent vectors
  -- with one coordinate for each embedding.
  simpa using (linearIndependent_algHom_coord (R := R) (![.id] : Fin 1 → R →ₗ[ℤ_[p]] R)
    (finBasis ℤ_[p] R) (by simp)).fintype_card_le_finrank

end

end Jumps

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.Regularity
attribute [-instance] _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period.Bmax end GRHReadable.New.Period.Bmax
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Regularity of B_max, closure of admissibility, and crystalline descent from inertia

This file proves the regularity of the period ring `B = New.Period.Bmax` and shows that
representations admissible along a filter have bases of fixed elements. It proves closure
properties of crystalline and potentially crystalline representations under subobjects, quotients
of tensor products and twisted duals. It also shows that a potentially crystalline representation
is crystalline when the linear Frobenius operators are trivial on inertia.

## Main definitions and results

* `New.Period.fontaine_regularity`, `New.Period.IsAdmissible.exists_basis`: regularity of `B`; bases
  of fixed elements.
* `New.Period.IsAdmissible.of_jointly_injective`, `New.Period.IsKilledBy.of_jointly_injective`:
  subobjects of finite sums.
* `New.Period.linearFrob_apply`, `New.Period.linearFrob_mul`,
  `New.Period.linearFrob_twist_cyclotomicGp`,
  `New.Period.IsPotentiallyCrystalline.eventually_linearFrob_eq_one`: the operators are
  multiplicative and change by a power of `p` under Tate twists. They are trivial on inertia near
  `1` if `T` is finite free.
* `New.Period.IsAdmissible.of_bilinear`, `New.Period.linearFrob_baseChangePairing`: quotients of
  tensor products.
* `New.Period.IsAdmissible.of_pairing`: twisted duals.
* `New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`: descent from inertia.

Notions from other files:
* `New.Period.BPlus`, `New.Period.Bmax`: B⁺ = A_max[1/p] and B = B⁺[1/μ], μ = [ε] − 1.
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along j: Γ → G_p of the filter of
  neighbourhoods of the identity.
* `New.Period.IsWeilPair`: (s, m) is a Weil pair if s acts on the residue field of the integers of
  Q̄_p as x ↦ x^(1/p^m); m = 0 means that s is in inertia.

## Relation to the literature

Known result: Potentially crystalline representations, Hodge–Tate weights and Weil–Deligne
Frobenius. Here the representations are abstract modules over any p-adic coefficient ring, with
Colmez's B_max as period ring and "crystalline" defined by the invariants spanning. Polynomials
killing one linear Frobenius replace the Weil–Deligne representation. Source: J.-M. Fontaine,
Représentations p-adiques semi-stables (Exp. III §1, §5) and Représentations l-adiques
potentiellement semi-stables (Exp. VIII 2.3), Astérisque 223 (1994); O. Brinon, B. Conrad, CMI
Summer School notes on p-adic Hodge theory (2009), 2.3.1, 5.2.1, 6.3, 9.1–9.3.

See also `Lib.PadicHodge.PeriodRings.DeRhamPeriods` and `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

/-!
## Closure properties of admissible representations

Closure properties of admissible representations for the period ring `B = New.Period.Bmax`. The
group `Γ` comes with a map `toGp` to `G_p` with open image (`New.Period.OverGp`).
`New.Period.fixedPeriods ρ B F` is the set of elements of `B ⊗ T` fixed by `g` along the filter `F`.
`New.Period.IsAdmissible` says that these elements span: this is crystalline for `F = ⊤` and
potentially crystalline (`New.Period.IsPotentiallyCrystalline`) for `F = nearOne Γ`. For a Weil pair
`(s, m)` (`New.Period.IsWeilPair`), `New.Period.linearFrob` is the operator `β` that extends
`φ ^ m s` linearly. `New.Period.IsKilledBy` says that `T` is potentially crystalline and `P(β) = 0`.
-/

namespace New.Period

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Filter _root_.Submodule _root_.Finsupp _root_.Module _root_.LinearMap _root_.GRHReadable.Function _root_.Function _root_.Polynomial _root_.GRHReadable.New.Lift _root_.Module.Free _root_.GRHReadable.New.Period.Bmax _root_.Multiplicative _root_.Submodule.IsPrincipal _root_.Module.IsPrincipal _root_.Multiset

attribute [local instance low] Fintype.ofFinite

variable {p : ℕ} [ThePrime p]
  {Γ R' : Type*} [Group Γ] [CommRing R'] [Algebra ℤ_[p] R'] [𝒥 : OverGp Γ p]
  {F : Filter Γ} (hF : nearOne Γ ≤ F) {s t : Γ} {m k : ℕ} {R T T' : Type _}
  {T'' : Type} [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R] [Module ℤ_[p] T]
  [IsScalarTower ℤ_[p] R T] [AddCommGroup T'] [Module R' T'] [Module ℤ_[p] T']
  [IsScalarTower ℤ_[p] R' T']
  {ρ σ : Representation R Γ T} {ρ' : Representation R' Γ T'} {ι κ : Type*}
  (h : IsPotentiallyCrystalline ρ) (hs : IsWeilPair (𝒥.toGp s) m) [Finite κ]
  {S : κ → Type _} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module ℤ_[p] (S i)]
  [∀ i, IsScalarTower ℤ_[p] R (S i)]
  {τ : ∀ i : κ, Representation R Γ (S i)} {P : R[X]} (hA : ∀ i : κ, IsAdmissible (τ i) F)
  (f : ∀ i : κ, T' →ₗ[ℤ_[p]] S i)
  (hf : ∀ i : κ, ∀ᶠ g : Γ in F, ∀ x : T', f i (ρ' g x) = τ i g (f i x))
  (hi : ∀ x : T', (∀ i : κ, f i x = 0) → x = 0)

/-- Let `x i` (`i : ι`) be elements of `Bmax ⊗ T` fixed along the filter `F` for the representation
`ρ` of `Γ` on `T`, and let `a : ι →₀ Bmax`. Then along `F` the group acts on `∑ a i • x i` through
the coefficients: `g` sends it to `∑ (toGp g • a i) • x i`. -/
lemma eventually_tensorAction_eq {x : ι → Bmax ⊗[ℤ_[p]] T}
    (hx : ∀ i : ι, x i ∈ fixedPeriods ρ Bmax F) (a : ι →₀ Bmax) :
    ∀ᶠ g : Γ in F,
      tensorAction Bmax (toGp g) (ρ g) (linearCombination Bmax x a) =
        linearCombination Bmax x (toGp g • a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => filter_upwards [ha, ha'] with g hg hg' using by simp_all
  | single i b => filter_upwards [hx i] with g hg using by simp_all [tensorAction_smul]

@[simp]
lemma coeffEnd_tmul (a : R) (b : Bmax) (x : T) : coeffEnd R T a (b ⊗ₜ x) = b ⊗ₜ (a • x) := rfl

section

/-! ### Regularity, bases of fixed elements, subobjects

In this section `hF : nearOne Γ ≤ F`: every property that holds along `F` holds for all `g` with
`toGp g` near `1`. -/

/-- Part of Fontaine's regularity of `B = Bmax` (fixed fractions lie in `B`). Let
`nearOne Γ ≤ F`, let `w : ι →₀ Bmax` and `b ≠ 0` in `Bmax`. If the fraction `w / b` is fixed
along `F`, in the sense that `b • g w = (g b) • w` for `F`-almost all `g` (acting through
`toGp`), then `w = b • a` for some `a` fixed by `F`-almost all `g`. -/
lemma fontaine_regularity (hF : nearOne Γ ≤ F) {b : Bmax} (w : ι →₀ Bmax) (hb : b ≠ 0)
    (h_ratio : ∀ᶠ g : Γ in F, b • toGp g • w = (toGp g • b) • w) :
    ∃ a : ι →₀ Bmax, w = b • a ∧ ∀ᶠ g : Γ in F, toGp g • a = a := by
  -- Each coordinate `w i` is divisible by `b`: by `exists_witt_ratio`, `p ^ n * w i` is `b` times
  -- a Witt vector over a finite field, and `p` is a unit of `Bmax`.
  have h_dvd (i : ι) : w i ∈ Set.range fun x : Bmax ↦ b * x := by
    have h_coord : ∀ᶠ g : Γ in F, b * toGp g • w i = toGp g • b * w i :=
      h_ratio.mono fun g hg ↦ DFunLike.congr_fun hg i
    obtain ⟨f, n, c, hc⟩ := exists_witt_ratio hb (nhds_one_le_map_nearOne Γ (hF h_coord))
    have h_dvd_mul : b ∣ algebraMap BPlus Bmax ((p : BPlus) ^ n) * w i := by simp [hc]
    obtain ⟨q, hq⟩ : b ∣ w i := ((BPlus.isUnit_p.pow n).map _).dvd_mul_left.mp h_dvd_mul
    exact ⟨q, hq.symm⟩
  obtain ⟨a, rfl⟩ : w ∈ Set.range (mapRange (fun x : Bmax ↦ b * x) (mul_zero b)) :=
    (range_mapRange _ (mul_zero b)).ge h_dvd
  refine ⟨a, Finsupp.ext fun i ↦ by simp, h_ratio.mono fun g hg ↦ Finsupp.ext fun i ↦ ?_⟩
  -- Cancel `b` and `toGp g • b` in `hg`, coordinate by coordinate.
  have hgb : toGp g • b ≠ 0 := (smul_ne_zero_iff_ne _).mpr hb
  have hg_i : b * (toGp g • b * toGp g • a i) = b * (toGp g • b * a i) := by
    simpa [mul_left_comm b] using DFunLike.congr_fun hg i
  simpa [hb, hgb] using hg_i

/-- Let `nearOne Γ ≤ F` (`nearOne Γ`: the filter of `g` with `toGp g` near `1`). If `ρ` is
admissible along `F`, that is, the elements of `Bmax ⊗ T` fixed by `F`-almost all `g` span it over
`Bmax`, then `Bmax ⊗ T` has a `Bmax`-basis of such fixed elements.

A form, over `Bmax` and for invariants along `F`, of the statement in Fontaine's admissibility
formalism that the period module of an admissible representation has a basis of invariant
elements. -/
lemma IsAdmissible.exists_basis (hF : nearOne Γ ≤ F) (h : IsAdmissible ρ F) :
    ∃ s : Set (fixedPeriods ρ Bmax F), ∃ v : Basis s Bmax (Bmax ⊗[ℤ_[p]] T), ∀ i : s,
      v i ∈ fixedPeriods ρ Bmax F := by
  -- Take a maximal linearly independent family `s` of fixed elements. A fixed `y` outside `s` has
  -- `b • y = ∑ w i • i` with `b ≠ 0`; applying `g` shows that `w / b` is fixed, and regularity
  -- gives `w = b • a`, so `y = ∑ a i • i`.
  obtain ⟨s, hs, h_max⟩ :=
    exists_maximal_linearIndepOn Bmax fun y : fixedPeriods ρ Bmax F ↦ (y : Bmax ⊗[ℤ_[p]] T)
  let x : s → Bmax ⊗[ℤ_[p]] T := fun i ↦ (i : fixedPeriods ρ Bmax F)
  have hx (i : s) : x i ∈ fixedPeriods ρ Bmax F := (i : fixedPeriods ρ Bmax F).prop
  have hx_indep : LinearIndependent Bmax x := hs
  have h_span : ⊤ ≤ span Bmax (Set.range x) := by
    rw [← h, span_le]
    intro y hy
    by_cases y_mem : ⟨y, hy⟩ ∈ s
    · exact subset_span ⟨⟨⟨y, hy⟩, y_mem⟩, rfl⟩
    obtain ⟨b, hb, hby_mem⟩ := h_max ⟨y, hy⟩ y_mem
    obtain ⟨w, hw⟩ : ∃ w : s →₀ Bmax, linearCombination Bmax x w = b • y := by
      rwa [Set.image_eq_range, ← range_linearCombination] at hby_mem
    -- Apply `g` to `b • y = ∑ w i • i` and compare coefficients.
    have h_coef : ∀ᶠ g : Γ in F, b • toGp g • w = (toGp g • b) • w := by
      filter_upwards [hy, eventually_tensorAction_eq hx w] with g y_fix hg
      -- Both sides have the same image under the injective map `linearCombination Bmax x`.
      apply hx_indep
      simp [hw, y_fix, smul_comm b, ← hg, tensorAction_smul]
    obtain ⟨a, rfl, -⟩ := fontaine_regularity hF w hb h_coef
    have h_comb : linearCombination Bmax x a = y := by simpa [hb] using hw
    rw [SetLike.mem_coe, ← range_linearCombination]
    exact ⟨a, h_comb⟩
  exact ⟨s, Basis.mk hx_indep h_span, by simpa using hx⟩

end

section

/-! ### The operators attached to Weil pairs

Here `hs : IsWeilPair (toGp s) m` says that `(toGp s, m)` is a Weil pair: `toGp s` acts on the
residue field of the integers of `Q̄_p` as `x ↦ x ^ (1 / p ^ m)`. -/

/-- Let `(toGp s, m)` be a Weil pair. If `b` in `Bmax` is fixed by `toGp g` for all `g` near `1`,
then `φ ^ m` composed with `toGp s`, the action of the pair `(ofAdd m, toGp s)` of `FrobGal`,
fixes `b`. -/
lemma IsWeilPair.smul_eq_of_fixed_nearOne (hs : IsWeilPair (toGp s) m) {b : Bmax}
    (h_fixed : ∀ᶠ g : Γ in nearOne Γ, toGp g • b = b) :
    (ofAdd m, toGp s) • b = b := by
  -- By `exists_witt_ratio` with denominator `1`, `p ^ n * b` is a Witt vector `w` over a finite
  -- field.
  have h_near : ∀ᶠ g : Gp p in map toGp (nearOne Γ), (1 : Bmax) * g • b = g • (1 : Bmax) * b := by
    simpa using h_fixed
  obtain ⟨f, n, w, hw⟩ := exists_witt_ratio one_ne_zero (nhds_one_le_map_nearOne Γ h_near)
  -- `(ofAdd m, toGp s)` maps `w` to such a vector `w'` with the same reduction (for a Weil pair,
  -- `φ ^ m ∘ toGp s` acts trivially on reductions), and these vectors are determined by their
  -- reductions.
  obtain ⟨w', hw'⟩ := w.exists_smul_algebraMap_eq (ofAdd m, toGp s)
  have h_red : toWittResidue (algebraMap _ _ w') = toWittResidue (algebraMap _ _ w) := by
    rw [← hw', toWittResidue_smul_of_isFrob hs]
  obtain rfl : w' = w := wittFq_map_residue_injective h_red
  have h_fix : (ofAdd m, toGp s) • (p ^ n * b) = p ^ n * b := by
    rw [hw, mul_one, smul_algebraMap_eq_algebraMap_smul, hw']
  -- Cancel `p ^ n`, which is fixed and not zero.
  simpa [(NeZero.of_faithfulSMul ℚ_[p] Bmax p).out] using h_fix

include h hs in
/-- Let `ρ` be potentially crystalline (`h`) and let `(toGp s, m)` be a Weil pair (`hs`), meaning
`toGp s` acts on the residue field of the valuation ring of Q̄_p as `x ↦ x ^ (1 / p ^ m)`. On
`Dpcris ρ`, the set of elements of `Bmax ⊗ T` fixed by `toGp g ⊗ ρ g` for all `g` near `1`, the map
`linearFrob ρ s m` acts as `φ ^ m s ⊗ ρ s`. Here the pair `(ofAdd m, toGp s)` of `FrobGal` acts on
`Bmax` as `φ ^ m ∘ toGp s`, `φ` being Frobenius, and `ρ s` acts on `T`. -/
@[local simp] lemma linearFrob_apply {d : Bmax ⊗[ℤ_[p]] T} (hd : d ∈ Dpcris ρ) :
    linearFrob ρ s m d = tensorAction Bmax ((ofAdd m, toGp s) : FrobGal) (ρ s) d := by
  -- It suffices to find one linear map with the property that defines `linearFrob`: prescribe it on
  -- a basis `v` of fixed elements.
  obtain ⟨I, v, hv⟩ := h.exists_basis le_rfl
  let β : End Bmax (Bmax ⊗[ℤ_[p]] T) :=
    v.constr ℕ fun i ↦ tensorAction Bmax (ofAdd m, toGp s) (ρ s) (v i)
  refine linearFrob_eq_tensorAction_of_exists ρ s m ⟨β, fun y hy ↦ ?_⟩ d hd
  -- The coordinates of `y` are fixed near `1`, so they are fixed by `(ofAdd m, toGp s)`.
  have h_coef (i : I) : (ofAdd m, toGp s) • v.repr y i = v.repr y i := by
    refine hs.smul_eq_of_fixed_nearOne ?_
    filter_upwards [hy, eventually_tensorAction_eq hv (v.repr y)] with g y_fix hg
    have h_repr :
        v.repr (tensorAction Bmax (toGp g) (ρ g) (linearCombination Bmax v (v.repr y))) i =
          v.repr (linearCombination Bmax v (toGp g • v.repr y)) i :=
      DFunLike.congr_fun (congrArg v.repr hg) i
    simpa [y_fix] using h_repr.symm
  calc β y = tensorAction Bmax (ofAdd m, toGp s) (ρ s) (linearCombination Bmax v (v.repr y)) := by
        simp [β, linearCombination, Finsupp.sum, h_coef, v.constr_apply, tensorAction_smul]
    _ = tensorAction Bmax (ofAdd m, toGp s) (ρ s) y := by rw [v.linearCombination_repr]

end

end New.Period

/-!
## Crystalline descent from inertia

`New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`: if `ρ` is potentially
crystalline (`New.Period.IsPotentiallyCrystalline`) and `New.Period.linearFrob ρ s 0 = 1` for every
`s` with `toGp s` in inertia, then `ρ` is crystalline (`New.Period.IsCrystalline`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.AdelicRepresentation
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceQuotientAddSubgroupToAddSubgroupInt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The adelic Weil representation on 𝒮(V) and its theta functional

The adelic Heisenberg datum β = `New.adelicHeisenberg E s` on `𝔸 ^ n`, with vacuum function e =
`New.vacuumFn`, splits into a real and a finite part. The data of the adelic Weil representation
(measure, multiplier Δ and action of the adelic unitary group `New.G E s`) are built as products of
the real and the finite data. For a hermitian space with a point `V` (`New.Space`), the space
`New.𝒮 V`, whose vectors are also called data, is the model `Model (adelicHeisenberg E s)`. It
carries the Heisenberg operators `New.Space.ϱ` (`ρ x` or `heisenbergOp x` on the model), the Weil
representation `New.Space.ω`, the inner product `New.Space.dataInner` (`⟨·, ·⟩`, conjugate linear on
the left) and the vacuum `New.Space.vacElem`. A theta functional is a bounded functional on the
model that is invariant under the rational vectors `New.Space.ratVectors` and normalised;
`New.Space.θ` is a definite choice of one. A vector `f : 𝒮 V` applied to `x` is its theta function
θ(ϱ(x) f), not the integrable function `f.1 x = ⟨ϱ(x) vac, f⟩`.

## Main definitions and results

* `New.adelicSum`: multiplication by the idele `New.WeilData.scaleIdele` identifies complex
  coordinates, indexed by pairs (infinite place, index), times finite adelic vectors with `𝔸 ^ n`.
  The bicharacter and `New.vacuumFn` become products of those of `New.Fock.realHeisenberg` and
  `New.stdLattice.finHeisenberg` (`New.Heisenberg.OrthogonalSum`). This scaling turns the adelic
  Gaussian into the standard one (`New.WeilData.conj_scaleIdele_mul`).
* `New.adelicAction`: the adelic unitary group `New.G` acts on `𝔸 ^ n` by matrices, keeping the
  bicharacter and the measure, and `Δ` satisfies the identity of `New.Heisenberg.MultiplierAction`
  with trivial cocycle.
* `New.Space.omega_rho`, `New.Space.dataInner_omega`, `New.Space.dataInner_vacElem_omega_vacElem`:
  `ω g` takes `ϱ x` to `ϱ (g x)`, keeps the inner product, and has overlap `(conj (Δ g))⁻¹` with the
  vacuum.
* `New.Space.exists_isThetaFunctional`, `New.Space.IsThetaFunctional.eq_smul`: a theta functional
  exists, and every invariant functional is a multiple of it.
* `New.Space.dataInner_eq_quotMean`, `New.Space.hasSum_dataInner`: the inner product as a mean of
  theta functions, and the product of two theta values as a sum of inner products.

Notions from other files:
* `New.adelicHeisenberg`: the Heisenberg datum on adelic n-space with bicharacter β(x,y)=ψ(½ȷ
  h(y,x)), h being the standard hermitian form of signs s and ȷ = −ȷ̄ the element `j` of the Weil
  data.
* `New.Heisenberg.OrthogonalSum`: an isomorphism W₁ × W₂ ≃ W along which the bicharacter and the
  vacuum function of W are the products of those of W₁ and W₂.
* `New.Heisenberg.MultiplierAction`: an action of a group on W that keeps β and the measure, with a
  multiplier Δ that satisfies the cocycle identity of the Weil representation.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places; `New.Space.vecAtPoint` sends
  y in E^n to the adelic vector x⁻¹y.
* `New.Heisenberg.IsVacuum.Model`: the space of integrable v with v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y),
  as a type.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

namespace New

/-! ## The adelic Heisenberg datum as sum of its real and finite parts -/

/-!
## Multiplier, vacuum measure and action of the adelic unitary group

* `New.weilMultiplier`: the multiplier `Δ`, the product of the real ones `New.Fock.realMultiplier`
  and the finite one `New.finMultiplier`.
* `New.vacuumMeasure`, `New.isVacuum_vacuumFn`: a Haar measure on `𝔸 ^ n` for which
  `New.vacuumFn` is a vacuum.
* `New.adelicAction`: the action of `New.G E s` by matrices, with multiplier `Δ`.
-/

section AdelicAction

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.U _root_.NumberField _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.G

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (g : G E s)

set_option synthInstance.maxSize 999

/-- The multiplier `weilMultiplier g` = Δ_f(g_f) ∏_w conj(det d_w) of `g` in the adelic unitary
group `G E s` does not vanish. Here w runs over the infinite places, d_w is the block of g_w on the
coordinates of sign −1, and Δ_f = `finMultiplier`. It is a factor of the left side of the cocycle
identity. -/
lemma weilMultiplier_ne_zero : weilMultiplier g ≠ 0 := by
  intro h_zero
  simpa [adelicAction_Δ, h_zero] using (adelicAction (s := s)).cocycle g g

end AdelicAction

end New

/-! ## The space 𝒮(V) and its operators -/

/-! ## Laws of the Weil representation -/

namespace New.Space

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E : Type _} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) (g : G E s) (x y : n → 𝔸 E) (f f' : 𝒮 V)

/-- The inner product of the vacuum moved by `h` with its image under `ω g` is the inverse of the
conjugate of the multiplier of `h⁻¹ g h`. -/
lemma dataInner_omega_vacElem_omega (h : G E s) :
    V.dataInner (V.ω h V.vacElem) (V.ω g (V.ω h V.vacElem)) =
      (conj (weilMultiplier (h⁻¹ * g * h)))⁻¹ := by
  have h_move : V.ω g (V.ω h V.vacElem) = V.ω h (V.ω (h⁻¹ * g * h) V.vacElem) := by
    simp [← mul_apply_eq_comp, ← map_mul, mul_assoc]
  rw [h_move, dataInner_omega, dataInner_vacElem_omega_vacElem]

end New.Space

/-!
## Existence and uniqueness of theta functionals

The tool is Fourier analysis on the compact quotient of `𝔸^n` by `Λ = V.ratVectors`, whose
characters are `x ↦ β x (V.vecAtPoint γ) ^ 2`, `γ ∈ E^n` (`New.Space.isDualFamily_beta_sq`).
-/

namespace New.Space

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.ComplexOrder _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) (ℓ ℓ' θ : Model (adelicHeisenberg E s) →L[ℂ] ℂ)

/-! ### Invariant functionals and the summation formula -/

variable {V ℓ ℓ' θ}

namespace IsThetaFunctional

/-! ### Uniqueness of the theta functional -/

/-- Let θ be a theta functional of V: a bounded functional on the Heisenberg model
`Model (adelicHeisenberg E s)`, invariant under the Heisenberg operators ρ(γ) for γ in
`V.ratVectors`, and normalised so that the mean of |θ(ρ(x)vac)|² over 𝔸^n modulo `V.ratVectors`
is 1. Then there is a vector u in the model such that every bounded functional ℓ invariant under the
same operators equals ℓ(u) • θ. -/
lemma exists_eq_apply_smul (hθ : V.IsThetaFunctional θ) :
    ∃ u : Model (adelicHeisenberg E s), ∀ ℓ : Model (adelicHeisenberg E s) →L[ℂ] ℂ,
      V.IsRatInvariant ℓ →
      ℓ = ℓ u • θ := by
  -- `θ` is not zero, since `|θ (heisenbergOp x vacElem)|²` has mean `1`; take `u` with `θ u = 1`.
  have h_ne : θ.toLinearMap ≠ 0 := fun h_zero ↦ by
    have h_θ_zero : ∀ v : Model (adelicHeisenberg E s), θ v = 0 := LinearMap.congr_fun h_zero
    simpa [h_θ_zero] using hθ.quotMean_eq_one
  obtain ⟨u, hu : θ u = 1⟩ := θ.toLinearMap.surjective_of_ne_zero h_ne 1
  refine ⟨u, fun ℓ hℓ ↦ ContinuousLinearMap.ext fun f ↦ ?_⟩
  -- The summation formula for the pairs `ℓ, θ` and `θ, θ` gives the same series up to the mean
  -- `c` of `ℓ (ρ x vacElem) * conj (θ (ρ x vacElem))`.
  generalize hc : quotMean V.ratVectors (fun x : n → 𝔸 E ↦
    ℓ (heisenbergOp x IsVacuum.vacElem) * conj (θ (heisenbergOp x IsVacuum.vacElem))) = c
  have h_apply_mul (g : Model (adelicHeisenberg E s)) :
      ℓ g * conj (θ u) = c * (θ g * conj (θ u)) := by
    have h_sum_θ : HasSum (fun γ : n → E ↦ c * modelInner u (heisenbergOp (V.vecAtPoint γ) g))
        (c * (θ g * conj (θ u))) := by
      simpa only [one_mul] using
        (hθ.isRatInvariant.hasSum_modelInner hθ.isRatInvariant hθ.quotMean_eq_one u g).mul_left c
    exact (hθ.isRatInvariant.hasSum_modelInner hℓ hc u g).unique h_sum_θ
  have h_c_eq : ℓ u = c := by simpa [hu] using h_apply_mul u
  calc ℓ f = c * θ f := by simpa [hu] using h_apply_mul f
    _ = (ℓ u • θ) f := by simp [h_c_eq]

/-- If θ is a theta functional of V, every bounded functional ℓ on `Model (adelicHeisenberg E s)`
invariant under the Heisenberg operators ρ(γ), γ a rational point of V, is a complex multiple of
θ. -/
lemma eq_smul (hθ : V.IsThetaFunctional θ) (hℓ : V.IsRatInvariant ℓ) : ∃ c : ℂ, ℓ = c • θ := by
  obtain ⟨u, hu⟩ := hθ.exists_eq_apply_smul
  exact ⟨ℓ u, hu ℓ hℓ⟩

end IsThetaFunctional

end New.Space

/-!
## The theta functional of a space

* `New.lineTheta`, `New.exists_isThetaFunctional_signedSpace`: a theta functional of the standard
  space whose values on translates of the vacuum are products of rank one values; this fixes its
  phase.
-/

/-!
## Laws of theta functions

Convention: applying `f : 𝒮 V` to an adelic vector gives the theta function `f x = θ (ϱ x f)`, while
`f.1 x` is the value of the underlying integrable function.
-/

namespace New.Space

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.New.Heisenberg.IsVacuum

end New.Space

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.OscillatorPair
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Harmonic matrix coefficients of the Weil representation and oscillator pairs on matrices

Let ω₀ = `New.Fock.realWeil` be the Weil representation of U(ε) on the Fock space. Let u be block
diagonal with respect to labels d, and let P, Q be harmonic: ∂_i∂_j kills them whenever d_i = d_j
and ε_i ≠ ε_j. Then the coefficient ⟨v_Q, ω₀(u) v_P⟩ is an inner product after a linear
substitution, divided by the determinant of the negative block of u. The dual pair U(ε) × U(ε′) acts
on the Fock space of R × C matrices, and the pulled-back, det-twisted Weil representations of the
two factors form an oscillator pair.

## Main definitions and results

* `New.Fock.complexLinearPart`: the matrix formed from the positive block of u and the conjugate of
  its negative block; it is invertible.
* `New.Fock.fockMatrixCoeff_eq_fockInner`: the coefficient is an inner product after a linear
  substitution (`New.linSubst`), divided by the determinant of the negative block of u.
* `New.Fock.detTwist`: the Weil representation `New.Fock.realWeil` pulled back along a homomorphism
  f and twisted by det^γ; `New.Fock.isUnitaryRep_detTwist`, `New.Fock.isDerivedAction_detTwist`,
  `New.Fock.fockInner_detTwist_pos` give unitarity with polynomial growth of the operator norm
  (`New.IsUnitaryRep`), the derivative (`New.IsDerivedAction`) and positivity at positive definite
  elements.
* `New.OscillatorRep`, `New.OscillatorPair`: these three properties as a structure, for U(ε) acting
  on the Fock space of an arbitrary dual-pair datum `T : New.FockDualPair ε ε' ι`, and for commuting
  actions of U(ε) and of U(ε′) (the latter via `T.swap`).
* `New.Fock.oscillatorPair_detTwist`: the twisted left and right actions on matrices form such a
  pair.

Notions from other files:
* `New.USign`: for a vector of signs ε, the unitary group U(ε) of the diagonal matrix diag(ε).
* `New.Fock.fockInner`: the bounded sesquilinear form (c, c′) ↦ ∫ c̄ c′ on the Fock space,
  conjugate-linear in the first variable.
* `New.Fock.polyVector`: the linear map P ↦ v_P from complex polynomials to the Fock space,
  v_P(x) = P(ζ(x))exp(−|x|²/2), where ζ(x)_i is x̄_i at positive and x_i at negative coordinates.
* `New.Fock.fockMatrixCoeff`: the coefficient ⟨v_Q, ω₀(u) v_P⟩, written `fockMatrixCoeff u Q P`.
* `New.Fock.weilDeriv`: the derivative of `New.Fock.realWeil` on polynomials, the linear map u ↦ Σ
  u_ab A_a B_b, where (A_a, B_a) is (X_a, ∂_a) if ε_a = 1 and (−∂_a, X_a) otherwise; A_a is
  `raiseOp ε a` and B_a is `lowerOp ε a`.

## Relation to the literature

Known result: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q). Here the
space is the L¹ (Feichtinger) space of vacuum coefficients rather than the Hilbert Fock space, and
weighted moments replace Schwartz seminorms. This file treats unitarity, growth, the derivative and
the coefficients between harmonic polynomials. Source: M. G. Davidson, The harmonic representation
of U(p,q) and its connection with the generalized unit disk, Pacific J. Math. 129 (1987), §1 and
Prop. 2.2; G. B. Folland, Harmonic Analysis in Phase Space (1989), ch. 1, 4; H. Reiter, Metaplectic
Groups and Segal Algebras, LNM 1382 (1989).
-/

/-!
## Matrix coefficients between harmonic polynomial vectors

The identities `New.Fock.fockMatrixCoeff_raiseOp` and `New.Fock.fockMatrixCoeff_lowerOp`, which
move `raiseOp` and `lowerOp` from one polynomial of a coefficient to the other, are solved for a
factor X_j on the left (`New.Fock.fockMatrixCoeff_X_mul`). Induction by Euler's identity
(`New.Fock.harmonic_induction`) then reduces `New.Fock.fockMatrixCoeff_eq_fockInner` to the overlap
of the vacuum with its image.
-/

/-!
## Oscillator pairs on the Fock space of matrices

The dual pair U(ε) × U(ε′) acts on the Fock space `New.Fock.fockSpace` of R × C matrices, with sign
ε_r ε′_c at the entry (r, c).
-/

namespace New.Fock

open _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexOrder _root_.Kronecker _root_.MatrixOrder _root_.Fintype _root_.Matrix.Norms.L2Operator _root_.Algebra.TensorProduct _root_.NonUnitalStarAlgHom _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] (ε : R → ℤˣ)
  (ε' : C → ℤˣ)

/-! ### The twisted Weil representation -/

/-- The Kronecker homomorphism (not injective) from the dual pair U(ε′) × U(ε) to the unitary group
for the signs ε_r ε′_c on `R × C`: the pair `(g, h)` goes to `h ⊗ₖ g⁻¹ᵀ`, which is the action x ↦ h
x g⁻¹ on `R × C` matrices. -/
noncomputable def pairHom : USign ε' × USign ε →* USign (pairSign 1 ε ε') :=
  U.kroneckerHom IsHermitianInvolution.mul_self
    (by simp [signMatrix, pairSign, diagonal_kronecker_diagonal])

/-! ### Oscillator pairs -/

/-! ### The left and right actions on matrices -/

end New.Fock
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.SchwartzBruhat
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Schwartz–Bruhat functions on a set of places and the Schrödinger model there

Functions on finite adelic vectors that only see the components at a set `S` of finite places, and
the action of the Heisenberg group on them when `S` is disjoint from its conjugate.

* `New.IsSchwartzBruhat S Ψ`: `Ψ` is Schwartz–Bruhat above `S`. Examples are the indicator
  `New.boxIndicator` of the vectors integral on `S` and the coset functions `New.cosetIndicator`.
* `New.IsSchwartzBruhat.eq_sum_cosetIndicator`, `New.IsSchwartzBruhat.mem_of_cosets`: such a
  function is a finite linear combination of coset functions.
* `New.schrodingerAct`: the Schrödinger model, with the Heisenberg law
  `New.schrodingerAct_schrodingerAct`. `New.semichar_smul_schrodingerAct` gives its form in the
  normalisation that represents the lattice, and its vacuum is the box function
  (`New.schrodingerAct_boxIndicator`).
* `New.Space.mem_range_schrodingerCombination`: every Schwartz–Bruhat function above `S` is a finite
  combination of Heisenberg translates of the box function.

Notions from other files:
* `New.idem S`: the finite adele with component 1 at the places of `S` and 0 elsewhere, so that
  `idem S • x` is the part of `x` at `S`.
* `New.stdLattice.selfDualAddChar`: a character of the finite adeles for which `Ô^n` is its own dual
  under the pairing `selfDualAddChar E (y* x)`.
* `Set.conjClosure`: the set `S ∪ S̄` of the places in `S` and their complex conjugates;
  `Set.IsConjDisjoint S` says that `S` and `S̄` are disjoint.
* `New.stdLattice.half` is `1 / 2`, `New.stdLattice.traceOneAdele` an integer `c₀` with
  `c₀ + c̄₀ = 1`, and `New.stdLattice.semichar x` is `selfDualAddChar E (c₀ / 2 * x* x)`.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.Filter _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.MeasureTheory.AddSubgroup _root_.QuotientAddGroup _root_.OpenAddSubgroup _root_.Quotient _root_.QuotientAddGroup.Quotient _root_.GRHReadable.New.stdLattice _root_.Submodule _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Prod

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  (n : Type*) [Fintype n] [DecidableEq n] (S : Set (FinPlace E))

/-! ### The box, coset functions and the partial determinant -/

variable {n}

variable {S} (g : Gf E n) (hS : S.IsConjDisjoint) {Φ Ψ : (n → 𝔸f E) → ℂ} [hΨ : IsSchwartzBruhat S Ψ]

/-- For a finite adelic unitary point g (`g : Gf E n`) and a finite set T of finite places, the
idele det g_T is the product over w ∈ T of the ideles with component det g_w at w and 1
elsewhere. -/
lemma detOn_eq_prod (T : Finset (FinPlace E)) :
    detOn T g.val = ∏ w ∈ T, locFullIdele w (g.atPlace w).det := by
  classical
  ext v
  · -- At infinity both sides are `1`.
    simp [locFullIdele, fst_prod]
  · -- At the finite place `v` only the factor `w = v` differs from `1`.
    -- The first call evaluates both sides at `v`; the second evaluates the product over `T`.
    simp [locFullIdele, snd_prod, ← evalAt_apply]
    simp_all [T.prod_eq_ite v, eq_comm]

end

attribute [local grind] IsSchwartzBruhat

/-! ### The Schrödinger model -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Setup
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The data, standing hypotheses and amplitudes of the filling theorem

The data and the vocabulary of the filling theorem. The space is `V` = (`ϱ` hyperbolic
planes) ⊕ `X₀ ⊕ E z`, with `X₀` definite of rank `k = |κ|` and `h(z, z) = -N`. Its Gram matrix is
`New.Shape.Form.splitGram`, its indices are `New.Shape.BesselIndex`, and the frame
`New.Shape.besselFrame` is `(e₁, …, e_ϱ, z)`.

* `New.Filling`, `New.Filling.IsAdmissible`: the data with its size hypotheses, and the standing
  hypotheses.
* `New.Filling.G`, `New.Filling.GFin`, `New.Filling.ResidueGL`: `U(V)` over a ring, over the finite
  adeles in the lattice basis, and the product of `GL` over the residue fields of the chosen places.
* `New.Filling.ratToInf`, `New.Filling.ratToFin`, `New.Filling.reduction`: the maps to the infinite
  places (rescaled to `New.Shape.G₁`), to the finite adeles, and reduction.
* `New.Filling.termsOver`, `New.Filling.amplitude`, `New.Filling.amplitudeSum`: the rational terms
  over a block `(c, s, c')`, made of two classes and an element of `ResidueGL`; the amplitude of a
  term; and the sum of the amplitudes over a set `T` of terms. Divided by `unipotentCovolume`, this
  sum is the contribution of `T` to the block. Integrals over the quotients of G_∞ by the groups
  `classUnipotent c` are written with the cutoffs `classCutoff c`.
* `New.Filling.Agrees`, `New.Filling.IsStable`, `New.Filling.termsOfLink`: the elements of
  `ResidueGL` that respect the unipotent character, the stable sets of terms, and the terms of
  nonzero discriminant with a given link.

Letters in the docstrings: 𝖴 = `New.Shape.Form.besselU` is the unipotent group,
𝖴⁰ = `New.Shape.Form.besselU0` is its subgroup fixing the frame, and H is `U(X₀)`. The group
`New.Shape.Form.besselS` is generated by 𝖴 and H. G_∞ is the product of copies of `New.Shape.G₁`
over the infinite places. K = `latticeStabilizer`, K(M) = `principalLevel`, h_c = `classRep c`,
Λ = `frameScaleProd`, and f_0, …, f_ϱ is the frame.

Notions from other files:
* `New.Shape`: the number ϱ, the index set κ of X₀ and one index k₀ in κ; k = |κ| and n = ϱ + 1.
* `New.BesselSystem`: for the real number b, two continuous functions W (`FullOrCut.full`) and W♭
  (`FullOrCut.cut`) from G₁ to ℂ^I, I a finite index set, that satisfy bounds in b and in a positive
  constant `deg`; they are Bessel functions of an irreducible representation of U(k) on ℂ^I.
* `New.frameDisc`: for Z of size ϱ+1 with leading minors D_l, the quantity |D_{ϱ+1}|² − N²|D_ϱ|²,
  where |x|² means x x̄.
-/

noncomputable section

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Set _root_.Set _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Real _root_.Fintype _root_.Fin _root_.Matrix.Fin _root_.Complex _root_.Valued

namespace New

/-- The data of the filling theorem over the CM field `E`, for `ϱ` hyperbolic planes and a definite
space `X₀` with basis `κ`: a prime `N = π π̄`, given by the finite idele `piN = π`; two primes p₀,
p₁ (`levelPrime`) different from `N`, with finite sets `chosenPlaces i` of places of norm p_i; a
purely imaginary generator ϖ = `deltaE` of the different; a free level `sourceLevel` in `U(X₀)`; and
a Bessel system at each infinite place. The two sets of chosen places are disjoint and contain no
conjugate of a chosen place; M = p₀ p₁ is the product of the chosen places and their conjugates in
the sense of `M_dvd_iff`.

The remaining fields are size conditions on ϱ, k = |κ|, the degree, the root discriminant and the
primes, many of them in terms of the real parameter `b`. They also require 5 ≤ N. -/
structure Filling (E : Type) [Field E] [CMType E] (𝔰 : Shape) where
  /-- The rational prime N = π π̄. -/
  N : ℕ
  /-- The two primes p₀, p₁ whose product is the level M. -/
  levelPrime : Fin 2 → ℕ
  /-- The finite idele π, with π π̄ = N. -/
  piN : (𝔸f E)ˣ
  /-- A generator ϖ of the different of E. -/
  deltaE : 𝓞 E
  /-- The real parameter b in whose powers all sizes are measured. -/
  b : ℝ
  /-- The chosen set of finite places for each of p₀, p₁. -/
  chosenPlaces : Fin 2 → Set (FinPlace E)
  /-- Each set of chosen places is finite. -/
  [fintypeChosen (i : Fin 2) : Fintype (chosenPlaces i)]
  /-- The level: a subgroup of the finite adelic points of the definite unitary group U(X₀). -/
  sourceLevel : Subgroup (Gf E 𝔰.κ)
  /-- The level is free: the rational points meet each of its conjugates trivially. -/
  classAut_eq_bot (g : Gf E 𝔰.κ) : classAut (stdSpace E 𝔰.κ).Γf sourceLevel g = ⊥
  /-- The level satisfies the conditions `IsLevel`. -/
  [isLevel_sourceLevel : IsLevel sourceLevel]
  /-- A Bessel system at each infinite place, for the parameter b. -/
  besselSystem : InfinitePlace E → BesselSystem 𝔰 b (Core.numInfPlaces E)
  /-- The product of π with its conjugate is N. -/
  piN_mul_star : piN * star piN.1 = N
  /-- N is prime. -/
  N_prime : N.Prime
  /-- At each finite place w, either π is a unit, or w has norm N and π is a unit at w̄. -/
  N_split (w : FinPlace E) : v (piN.1 w) = 1 ∨ w.q = N ∧ v (piN.1 (star w)) = 1
  /-- π is integral at every finite place. -/
  piN_mem : ↑piN ∈ Ô E
  /-- p₀ and p₁ are primes different from N. -/
  levelPrime_prime_and_ne (i : Fin 2) : (levelPrime i).Prime ∧ levelPrime i ≠ N
  /-- b¹⁰ ≤ p_i. -/
  le_levelPrime (i : Fin 2) : b ^ 10 ≤ levelPrime i
  /-- p_i ≤ b¹¹. -/
  levelPrime_le (i : Fin 2) : levelPrime i ≤ b ^ 11
  /-- The places chosen for p_i have norm p_i. -/
  chosenPlaces_q (i : Fin 2) : ∀ w ∈ chosenPlaces i, w.q = levelPrime i
  /-- No place is chosen for both indices. -/
  chosenPlaces_injective : (·.2.1 : (Σ i : Fin 2, chosenPlaces i) → FinPlace E).Injective
  /-- The conjugate of a chosen place is not chosen. -/
  star_notMem_chosenPlaces {i j : Fin 2} {w : FinPlace E} :
      w ∈ chosenPlaces i → star w ∉ chosenPlaces j
  /-- An integral finite adele r is divisible by M = p₀ p₁ if and only if r and r̄ vanish modulo
  every chosen place. -/
  M_dvd_iff (r : Ô E) : ↑(levelPrime 0 * levelPrime 1) ∣ r ↔
      ∀ p : Σ i : Fin 2, chosenPlaces i, reduceAt p.2 r = 0 ∧ reduceAt p.2.1 (star r) = 0
  /-- For each p_i there are as many chosen places as E has infinite places. -/
  card_chosenPlaces (i : Fin 2) : Fintype.card (chosenPlaces i) = Core.numInfPlaces E
  /-- ϖ is purely imaginary. -/
  star_deltaE : star deltaE = -deltaE
  /-- ϖ generates the different of E over ℚ. -/
  span_deltaE : differentIdeal ℤ (𝓞 E) = Ideal.span {deltaE}
  /-- 10⁵ ≤ ϱ. -/
  ten_pow_five_le_varrho : 10 ^ 5 ≤ 𝔰.ϱ
  /-- 2^(−ϱ) ≤ b^(−6). -/
  half_pow_le_inv_pow_six : 2⁻¹ ^ 𝔰.ϱ ≤ b⁻¹ ^ 6
  /-- (ϱ + 1) [E : ℚ] ≤ 2^(2ϱ). -/
  mul_finrank_le_pow : (𝔰.ϱ + 1) * Module.finrank ℚ E ≤ 2 ^ (2 * 𝔰.ϱ)
  /-- 1000 (2ϱ + 2)⁹ ≤ k. -/
  pow_le_k : 1000 * (2 * 𝔰.ϱ + 2) ^ 9 ≤ 𝔰.k
  /-- 1000 (2ϱ + 2) ≤ k. -/
  thousand_mul_le_k : 1000 * (2 * 𝔰.ϱ + 2) ≤ 𝔰.k
  /-- k is at most the number f of infinite places of E. -/
  k_le_f : 𝔰.k ≤ Core.numInfPlaces E
  /-- (200 f k rd)¹⁰⁰⁰ ≤ b, with f the number of infinite places and rd the root discriminant of
  E. -/
  mul_rootDiscr_pow_le : (200 * (Core.numInfPlaces E * 𝔰.k) * rootDiscr E) ^ 1000 ≤ b
  /-- f ≤ b / 1000, with f the number of infinite places of E. -/
  numInfPlaces_le_div : Core.numInfPlaces E ≤ b / 1000
  /-- k ≤ b. -/
  k_le_b : 𝔰.k ≤ b
  /-- The root discriminant of E is at most b. -/
  rootDiscr_le_b : rootDiscr E ≤ b
  /-- ϱ + 1 ≤ b. -/
  succ_le_b : ↑(𝔰.ϱ + 1) ≤ b
  /-- 1000 ≤ b. -/
  thousand_le_b : 1000 ≤ b
  /-- 1 ≤ b. -/
  one_le_b : 1 ≤ b
  /-- M = p₀ p₁ is at most b²³. -/
  M_le_b_pow : ↑(levelPrime 0 * levelPrime 1) ≤ b ^ 23
  /-- M = p₀ p₁ is at least b¹⁹. -/
  le_M : b ^ 19 ≤ ↑(levelPrime 0 * levelPrime 1)
  /-- 5 ≤ N. -/
  five_le_N : (5 : ℝ) ≤ N
  /-- With n = ϱ + 1: 10¹⁰ n⁴ ≤ n⁶, 3 n⁶ + 12 ≤ n⁷ and n⁷ ≤ k. -/
  pow_chain : 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.n ^ 6 ∧ 3 * 𝔰.n ^ 6 + 12 ≤ 𝔰.n ^ 7 ∧ 𝔰.n ^ 7 ≤ 𝔰.k

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

namespace Filling

export Core (numInfPlaces)

attribute [instance] fintypeChosen isLevel_sourceLevel

attribute [scoped simp] N_prime levelPrime_prime_and_ne

/-! ### Groups, classes and reduction -/

/-- The natural number M = p₀p₁, the product of the two primes of the data. -/
abbrev M : ℕ := S.levelPrime 0 * S.levelPrime 1

/-- For a commutative ring R, the diagonal Gram matrix over R of X₀ ⊕ Ez in the standard basis:
1 on κ and −N at z. -/
abbrev ratMiddle (R : Type) [CommRing R] : 𝔰.Form R := 𝔰.middleGram (S.N : R)

/-- For a commutative ring R, the Gram matrix over R of X₀ ⊕ Ez in the lattice basis, where
e_{k₀} is replaced by e_{k₀}/π̄ + z/N, with π = `piN`. -/
abbrev latticeMiddle (R : Type) [CommRing R] : 𝔰.Form R := latticeMiddleGram 𝔰 (S.N : R)

/-- For a commutative ring R with involution, the unitary group over R of the form made of ϱ
hyperbolic pairs and the middle Gram matrix `New.Filling.ratMiddle` (standard basis). -/
abbrev G (R : Type) [CommRing R] [StarRing R] : Subgroup (GL 𝔰.BesselIndex R) := (S.ratMiddle R).G

/-- The unitary group over the finite adeles of E of the form made of ϱ hyperbolic pairs and the
middle Gram matrix `New.Filling.latticeMiddle` (lattice basis). -/
abbrev GFin : Subgroup (GL 𝔰.BesselIndex (𝔸f E)) := (S.latticeMiddle (𝔸f E)).G

/-- The product, over i = 0, 1 and the chosen places w above p_i, of the groups of invertible
matrices of size dim V over the residue fields at w. -/
abbrev ResidueGL : Type := ∀ (i : Fin 2) (w : S.chosenPlaces i), GL 𝔰.BesselIndex (ResField w.val)

/-- The set of double cosets U(X₀)(E⁺) \ U(X₀)(𝔸_f) / `sourceLevel`, for the unitary group of the
standard form on κ. -/
def Classes : Type := DoubleCosets (stdSpace E 𝔰.κ).Γf S.sourceLevel
  deriving Nonempty

variable (side : FullOrCut)

/-- For a rational element γ of the unitary group, the matrix Z(γ) = (h(f_j, γf_l)) of products
between the frame and its image under γ. -/
abbrev frameProducts (γ : S.G E) : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E :=
  (S.ratMiddle E).frameGram γ

/-- The subgroup K of the finite adelic unitary group (lattice basis) of elements that are
invertible matrices over the integral finite adeles `Ô E`. -/
def latticeStabilizer : Subgroup S.GFin := (intGL 𝔰.BesselIndex (Ô E)).subgroupOf S.GFin

/-- The homomorphism from the integral subgroup K to the finite group `ResidueGL` reducing matrix
entries modulo each chosen place above p₀ and p₁. -/
protected def reduction : S.latticeStabilizer →* S.ResidueGL :=
  MonoidHom.pi fun _ ↦ MonoidHom.pi
    (reduceAt · |> intGL.map |>.comp (S.GFin.subtype.subgroupComap (intGL 𝔰.BesselIndex (Ô E))))

/-- The principal congruence subgroup K(M): the kernel of the reduction from K to `ResidueGL`, as a
subgroup of the finite adelic unitary group. -/
def principalLevel : Subgroup S.GFin := S.reduction.ker.map S.latticeStabilizer.subtype

/-! ### Scales at the infinite places, and constants -/

/-- The real number κ_v (no relation to the index set κ), the real part of M·v(ϖ)/(2πi), where
v(ϖ) is the image of ϖ = `deltaE` under the chosen embedding `Φ v`. By `coe_realM` the quotient is
real. -/
def realM (v : InfinitePlace E) : ℝ := (S.M * Φ v S.deltaE.val / (2 * π * Complex.I)).re

/-- The scales of the normalised basis at v: κ_v^(ϱ−a+1)/√N on e_a (a = 1, …, ϱ), 1 on κ, 1/√N on z,
and the inverse of the scale of e_a on e*_a. -/
def basisScale (v : InfinitePlace E) : 𝔰.BesselIndex → ℂ :=
  let s (a : ℕ) : ℝ := S.realM v ^ (𝔰.ϱ - a) / √S.N
  (fun a : Fin 𝔰.ϱ ↦ (s a : ℂ)) ⊕ᵥ
    ((1 ⊕ᵥ fun _ : Unit ↦ (s 𝔰.ϱ : ℂ)) ⊕ᵥ (fun a : Fin 𝔰.ϱ ↦ (s a : ℂ))⁻¹)

/-- A ring homomorphism R → R' maps the Gram matrix of V over R in the standard basis, with middle
block `ratMiddle`, to the same matrix over R'. -/
lemma map_splitGram_ratMiddle (R : Type) [CommRing R] {R' : Type} [CommRing R'] (f : R →+* R') :
    (S.ratMiddle R).splitGram.map f = (S.ratMiddle R').splitGram := by
  -- The map is entrywise: it fixes the entries 0 and 1 and sends -N in R to -N in R'.
  simp [splitGram, Floors.hyperbolicGram, middleGram, fromBlocks_map, fromCols_map, fromRows_map,
    ← Matrix.ext_iff]

/-- The additive character x ↦ ψ_f(−x/ϖ) of the finite adeles of E, with values in ℂ. As ϖ
generates the different of E, the ring Ô is its own dual for this character. -/
def selfDualChar : AddChar (𝔸f E) ℂ := (Circle.coeHom.compAddChar (ψf E)).mulShift
  ↑(-S.deltaE.val⁻¹)

/-- The generator ϖ = `S.deltaE` of the different of `E` is nonzero. -/
@[simp high]
lemma deltaE_ne_zero : S.deltaE.val ≠ 0 := mod_cast ne_zero_of_differentIdeal_eq_span S.span_deltaE

/-- The number κ_v^(2(ϱ−a))/N, the square of the scale of the frame vector of index a at v. -/
def frameScaleSq (v : InfinitePlace E) (a : ℕ) : ℝ := S.realM v ^ (2 * (𝔰.ϱ - a)) / S.N

/-- The real number κ_v = `realM v`, viewed in ℂ, equals M·v(ϖ)/(2πi). -/
lemma coe_realM (v : InfinitePlace E) : S.realM v = S.M * Φ v S.deltaE / (2 * π * Complex.I) := by
  -- The right side is real: `Φ v ϖ` is purely imaginary by `star_deltaE`.
  have h_star : (starRingEnd ℂ) (Φ v S.deltaE.val) = -Φ v S.deltaE.val := by
    simpa using congrArg (fun x : 𝓞 E ↦ Φ v x.val) S.star_deltaE
  rw [realM, ← conj_eq_iff_re]
  simp [h_star, map_ofNat]

/-- The number κ_v is nonzero. -/
@[simp]
lemma realM_ne_zero (v : InfinitePlace E) : S.realM v ≠ 0 := by
  simp [← ofReal_ne_zero, coe_realM, Nat.Prime.ne_zero]

/-- The square of the scale of a frame vector, `frameScaleSq`, is positive. -/
@[simp]
lemma frameScaleSq_pos (v : InfinitePlace E) (a : ℕ) : 0 < S.frameScaleSq v a :=
  div_pos ((even_two_mul _).pow_pos (S.realM_ne_zero v)) (mod_cast S.N_prime.pos)

/-- All the scales of the normalised basis at v are nonzero. -/
@[simp]
lemma basisScale_ne_zero (v : InfinitePlace E) : ∀ i : 𝔰.BesselIndex, S.basisScale v i ≠ 0 := by
  simp [basisScale, Nat.Prime.ne_zero]

/-- The invertible diagonal complex matrix whose entries are the scales `New.Filling.basisScale` of
the normalised basis at v. -/
def basisScaleGL (v : InfinitePlace E) : GL 𝔰.BesselIndex ℂ :=
  diagGL fun i : 𝔰.BesselIndex ↦ Units.mk0 (S.basisScale v i) (S.basisScale_ne_zero v i)

/-- Let V = (ϱ hyperbolic planes) ⊕ X₀ ⊕ Ez. Rescaling the basis by the diagonal matrix
`basisScaleGL v` carries the Gram matrix of V over ℂ whose block on X₀ ⊕ Ez is diag(1, …, 1, −N)
(`ratMiddle ℂ`) to the one whose block is diag(1, …, 1, −1) (`middleGram 1`). -/
lemma conjTranspose_basisScaleGL_mul_splitGram_mul (v : InfinitePlace E) :
    (S.basisScaleGL v).valᴴ * (S.ratMiddle ℂ).splitGram * (S.basisScaleGL v).val =
      (𝔰.middleGram 1).splitGram := by
  -- Entrywise: all scales are real, those of e_a and e*_a are inverse, and 1/√N squares to 1/N.
  simp +contextual [basisScaleGL, basisScale, ← ext_iff, ← ofReal_pow, splitGram, middleGram,
    Nat.Prime.ne_zero, Matrix.one_apply, fieldEq]

/-! ### The maps between the groups, and terms -/

/-- The invertible matrix over the finite adeles whose columns are the lattice basis of V
(e_{k₀} replaced by e_{k₀}/π̄ + z/(π π̄), with π = `piN`) in the standard basis. -/
abbrev latticeBasis : GL 𝔰.BesselIndex (𝔸f E) := besselLatticeBasis 𝔰 S.piN

/-- The isomorphism from the finite adelic unitary group in the standard basis to that in the
lattice basis, given by conjugation with the change of basis matrix. -/
def toLatticeBasis : S.G (𝔸f E) ≃* S.GFin :=
  (U.conj (besselLatticeBasis 𝔰 S.piN) (gram_besselLatticeBasis S.piN S.N S.piN_mul_star)).symm

/-- The homomorphism from the rational unitary group to the adelic unitary group induced
entrywise by the diagonal map from E to its adeles. -/
def ratToAdelic : S.G E →* S.G (𝔸 E) := U.map toAdele (h := map_splitGram_ratMiddle S E toAdele)

/-- The homomorphism from the adelic unitary group to the product of copies of G₁, taking each
infinite component and conjugating by the diagonal rescaling matrix there. -/
def adelicToInf : S.G (𝔸 E) →* (InfinitePlace E → 𝔰.G₁) :=
  MonoidHom.pi fun v ↦ MonoidHom.comp (U.conj (S.basisScaleGL v)
    (S.conjTranspose_basisScaleGL_mul_splitGram_mul v)).symm
    (U.map (evalInf v) (h := map_splitGram_ratMiddle S (𝔸 E) (evalInf v)))

/-- The homomorphism from the adelic unitary group to the finite adelic unitary group in the
lattice basis: take the finite part, then change basis. -/
def adelicToFin : S.G (𝔸 E) →* S.GFin :=
  MonoidHom.comp S.toLatticeBasis (U.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E))
    (h := map_splitGram_ratMiddle S (𝔸 E) (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E))))

/-- The homomorphism sending a rational element of the unitary group to its tuple of rescaled
images in G₁ at all infinite places. -/
def ratToInf : S.G E →* InfinitePlace E → 𝔰.G₁ := S.adelicToInf.comp S.ratToAdelic

/-- The homomorphism sending a rational element of the unitary group to its image in the finite
adelic unitary group, written in the lattice basis. -/
def ratToFin : S.G E →* S.GFin := S.adelicToFin.comp S.ratToAdelic

/-- The homomorphism including the finite adelic points of U(X₀) in the finite adelic unitary
group of V, written in the lattice basis. -/
def inclHFin : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E)) →* S.GFin :=
  S.toLatticeBasis.toMonoidHom.comp (toBesselH 𝔰 (S.N : 𝔸f E))

/-- For a double coset class c, the image h_c in the finite adelic unitary group of V of a
chosen representative of c. -/
abbrev classRep (c : S.Classes) : S.GFin := S.inclHFin c.out

/-- The element h_c⁻¹ γ h_c' of the finite adelic unitary group, for classes c, c' and a
rational element γ. -/
def translateByClassReps (c c' : S.Classes) (γ : S.G E) : S.GFin :=
  (S.classRep c)⁻¹ * S.ratToFin γ * S.classRep c'

/-- The group 𝖴_c(M) of rational points u of the unipotent group 𝖴 with h_c⁻¹ u h_c ∈ K(M). -/
def classUnipotent (c : S.Classes) : Subgroup (S.G E) :=
  besselU ⊓ (S.principalLevel.comap ↑(MulAut.conj (S.classRep c)⁻¹)).comap S.ratToFin

/-- The subgroup 𝖴⁰_c(M) of the elements of 𝖴_c(M) that fix every frame vector. -/
def classUnipotent₀ (c : S.Classes) : Subgroup (S.G E) := S.classUnipotent c ⊓ besselU0

/-! ### Boxes, Bessel kernels, dimensions and second moments -/

/-- The multiples `M x` of the level, for integers `x` of `E`, as tuples over the infinite
places. -/
def levelMultiples : AddSubgroup (InfinitePlace E → ℂ) :=
  (AddMonoidHom.mk' (fun (x : 𝓞 E) (v : InfinitePlace E) ↦ Φ v (S.M * (x : E)))
    fun x y ↦ by simp [funext_iff, mul_add]).range

/-- The set `D` is a measurable set of representatives for the tuples of complex numbers, one for
each infinite place, modulo `M 𝓞_E`, and its points have modulus at most `b ^ 26` at all places. -/
structure IsResidueDomain (D : Set (InfinitePlace E → ℂ)) : Prop where
  /-- `D` is measurable. -/
  measurableSet : MeasurableSet D
  /-- The points of `D` have modulus at most `b ^ 26` at every place. -/
  norm_le (w : InfinitePlace E → ℂ) (v : InfinitePlace E) : w ∈ D → ‖w v‖ ≤ S.b ^ 26
  /-- Every tuple has exactly one translate by `M 𝓞_E` in `D`. -/
  existsUnique_add_mem (w : InfinitePlace E → ℂ) : ∃! l : S.levelMultiples, l.val + w ∈ D

/-- The entry `(a, b)` of the triangular matrices `New.gramSchmidtMatrix (y v)`, read in the
rational frame in place of the normalised one, as a tuple over the infinite places. -/
def ratTriangle (y : InfinitePlace E → 𝔰.G₁) (a b : Fin (𝔰.ϱ + 1)) (v : InfinitePlace E) : ℂ :=
  gramSchmidtMatrix (y v) a b * (S.basisScale v (𝔰.besselFrame a) / S.basisScale v
    (𝔰.besselFrame b))

/-- The points `y` for which all entries of `New.Filling.ratTriangle y` above the diagonal lie in
`D`. -/
def reducedPoints (D : Set (InfinitePlace E → ℂ)) : Set (InfinitePlace E → 𝔰.G₁) :=
  {y : InfinitePlace E → 𝔰.G₁ | ∀ a b : Fin (𝔰.ϱ + 1), a < b → S.ratTriangle y a b ∈ D}

/-- The indicator of the reduced points for a chosen set of representatives satisfying
`New.Filling.IsResidueDomain` (arbitrary if there is none). -/
def reducedIndicator : (InfinitePlace E → 𝔰.G₁) → ENNReal :=
  (S.reducedPoints (Classical.epsilon S.IsResidueDomain)).indicator 1

/-! ### The standing hypotheses -/

/-! ### Discreteness, cutoffs and amplitudes -/

/-- The entry (i, j) of the component at v of `adelicToInf γ`, for an adelic γ, is the v-component
of the entry (i, j) of γ times the quotient `basisScale v j / basisScale v i` of the scales. -/
lemma adelicToInf_apply (γ : S.G (𝔸 E)) (v : InfinitePlace E) (i j : 𝔰.BesselIndex) :
    (S.adelicToInf γ v).val i j = (γ.val i j).1 v * (S.basisScale v j / S.basisScale v i) := by
  simp! [adelicToInf, basisScaleGL, U.map, diagGL, fieldEq]

/-- For a rational γ, an infinite place v and indices i, j, the (i, j) entry of `ratToInf γ v` is
`Φ v` of the (i, j) entry of γ times `basisScale v j / basisScale v i`. Here `ratToInf γ v` is the
rescaled image of γ in G₁ at v. -/
@[simp]
lemma ratToInf_apply (γ : S.G E) (v : InfinitePlace E) (i j : 𝔰.BesselIndex) :
    (S.ratToInf γ v).val i j = Φ v (γ.val i j) * (S.basisScale v j / S.basisScale v i) :=
  -- The adelic image of γ has the components `Φ v γ` at infinity, by definition.
  S.adelicToInf_apply (S.ratToAdelic γ) v i j

/-- The finite adelic image of a rational γ is its matrix conjugated by `latticeBasis` into the
lattice basis. -/
lemma coe_ratToFin (γ : S.G E) :
    (S.ratToFin γ : GL 𝔰.BesselIndex (𝔸f E)) =
      S.latticeBasis⁻¹ * GeneralLinearGroup.map (algebraMap E (𝔸f E)) γ * S.latticeBasis :=
  rfl

/-- Take a class `c` in `S.Classes`, a map `f` from a finite type `m` to the basis index
`𝔰.BesselIndex`, and a compact set `C` of families of complex `m × m` matrices indexed by the
infinite places of `E`. Then only finitely many points of `C` have the form v ↦ the submatrix on
rows and columns `f` of `S.ratToInf u v`, the rescaled image of u at v. Here u runs over
𝖴_c(M) = `S.classUnipotent c`: the rational unipotent u with h_c⁻¹ u h_c in the principal level
K(M). -/
lemma finite_classUnipotent_inter_compact (c : S.Classes) {m : Type*} [Finite m]
    (f : m → 𝔰.BesselIndex) {C : Set (InfinitePlace E → Matrix m m ℂ)} (hC : IsCompact C) :
    (C ∩ Set.range fun (u : S.classUnipotent c) (v : InfinitePlace E) ↦
      (S.ratToInf u v).val.val.submatrix f f).Finite := by
  -- The `(f i, f j)` entry of `u` is a rational point of a compact set of adeles, so there are
  -- finitely many values (`finite_setOf_toAdele_mem`): at infinity it is bounded by `C`,
  -- and at the finite places `(S.latticeBasis * S.classRep c)⁻¹ u (S.latticeBasis * S.classRep c)`
  -- is integral.
  let entry (i j : m) (z : (InfinitePlace E → Matrix m m ℂ) × GL 𝔰.BesselIndex (𝔸f E)) : 𝔸 E :=
    (fun v ↦ z.1 v i j * S.basisScale v (f i) / S.basisScale v (f j),
      MulAut.conj (S.latticeBasis * S.classRep c) z.2 (f i) (f j))
  have h_fin (i j : m) :
      {x : E | toAdele x ∈ entry i j '' C ×ˢ intGL 𝔰.BesselIndex (Ô E)}.Finite := by
    refine finite_setOf_toAdele_mem ((hC.prod (isCompact_intGL isCompact_Ô)).image ?_)
    dsimp [entry]
    fun_prop
  -- Hence every entry of a point of the intersection takes one of finitely many values.
  refine (Finite.pi' fun v ↦ Finite.pi' fun i ↦ Finite.pi' fun j ↦
    (h_fin i j).image fun x : E ↦ Φ v x * (S.basisScale v (f j) / S.basisScale v (f i))).subset ?_
  rintro _ ⟨hu, ⟨u, hu_unip, k, hk_ker, hk⟩, rfl⟩ v i j
  let z : InfinitePlace E → Matrix m m ℂ := fun w ↦ (S.ratToInf u w).val.val.submatrix f f
  -- The element `k` of K(M) is `h_c⁻¹ u h_c`, so `(z, k)` gives the adele of the entry.
  have hk_eq : k.val = (S.classRep c)⁻¹ * S.ratToFin u * S.classRep c := by simpa using hk
  have h_entry : entry i j (z, k.val.val) = toAdele (u.val (f i) (f j)) := by
    simp [entry, z, hk_eq, coe_ratToFin, mul_assoc, Prod.ext_iff, funext_iff]
  exact ⟨u.val (f i) (f j), ⟨(z, k.val.val), ⟨hu, k.2⟩, h_entry⟩, by simp⟩

/-- Let 𝖴_c(M) = `classUnipotent c` be the group of rational unipotent elements of level M at the
class c. The image of any subgroup `K` of 𝖴_c(M) at the infinite places (`ratToInf`) is discrete. -/
lemma discreteTopology_map_ratToInf {c : S.Classes} (K : Subgroup (S.classUnipotent c)) :
    DiscreteTopology (Subgroup.map (S.ratToInf.domRestrict (S.classUnipotent c)) K) := by
  -- A compact set of matrices meets the image in a finite set.
  let Γ : Subgroup (InfinitePlace E → 𝔰.G₁) :=
    Subgroup.map (S.ratToInf.domRestrict (S.classUnipotent c)) K
  let toMatrices (γ : Γ) (v : InfinitePlace E) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ :=
    (γ.val v).val.val
  have h_inj : Function.Injective toMatrices := fun γ γ' h ↦
    Subtype.ext (funext fun v ↦ Subtype.ext (Units.ext (congrFun h v)))
  have h_cont : Continuous toMatrices := continuous_pi fun v ↦ Units.continuous_val.comp
    (continuous_subtype_val.comp ((continuous_apply v).comp continuous_subtype_val))
  refine h_cont.discrete_of_tendsto_cofinite_cocompact
    (tendsto_cofinite_cocompact_iff.2 fun C hC ↦ ?_)
  -- The matrices of `Γ` are among those of 𝖴_c(M), of which only finitely many lie in `C`.
  refine (S.finite_classUnipotent_inter_compact c id hC).of_injOn (f := toMatrices) ?_ h_inj.injOn
  rintro ⟨_, u, hu, rfl⟩ hγ
  exact ⟨hγ, u, rfl⟩

/-- Take a class `c` in `S.Classes` and a subgroup `K` of 𝖴_c(M) = `S.classUnipotent c`: the
rational unipotent u with h_c⁻¹ u h_c in the principal level K(M). Let Γ be the image of `K` under
`S.ratToInf`, the rescaled images at the infinite places of `E`. Then Γ lies in the product of the
unitary groups `𝔰.G₁` and is discrete. There is a measurable β with values in [0, ∞] such that
∑_{u∈K} β(`S.ratToInf u` · y) = 1 for all y. Also β is a cutoff (`New.IsCutoff`) for Γ with counting
measure: its sum over Γ-translates is 1. -/
lemma exists_cutoff_classUnipotent {c : S.Classes} (K : Subgroup (S.classUnipotent c)) :
    let Γ := Subgroup.map (S.ratToInf.domRestrict (S.classUnipotent c)) K
    ∃ β : (InfinitePlace E → 𝔰.G₁) → ENNReal,
      Measurable β ∧
      (∀ y : InfinitePlace E → 𝔰.G₁, ∑' u : K, β (S.ratToInf u * y) = 1) ∧
      DiscreteTopology Γ ∧
      IsCutoff (H := Γ) Measure.count β := by
  intro Γ
  have h_disc : DiscreteTopology Γ := S.discreteTopology_map_ratToInf K
  -- An entry of `u` is determined by its image under an embedding, so `K` maps injectively.
  have h_inj : Function.Injective (S.ratToInf.domRestrict (S.classUnipotent c)) := fun u ↦ by
    simp [funext_iff, ← SetLike.coe_eq_coe, GeneralLinearGroup.ext_iff,
      (RingHom.injective _).eq_iff]
  -- Take a cutoff `β` of `Γ` for the counting measure; `K` maps bijectively onto `Γ`.
  obtain ⟨β, hβ_meas, hβ_int⟩ := (hasCutoff_count (Γ := Γ)).1
  refine ⟨β, hβ_meas, fun y ↦ ?_, h_disc, hβ_meas, hβ_int⟩
  calc
    ∑' u : K, β (S.ratToInf u * y) = ∑' γ : Γ, β (γ • y) :=
      (K.equivMapOfInjective _ h_inj).tsum_eq fun γ ↦ β (γ • y)
    _ = ∫⁻ γ : Γ, β (γ • y) ∂Measure.count := (lintegral_count _).symm
    _ = 1 := hβ_int y

/-- The function β_c at the infinite places: a chosen cutoff for 𝖴⁰_c(M) times the indicator
`New.Filling.reducedIndicator` of the reduced points. The properties of the first factor are
stated in `exists_classCutoff_eq_mul`. -/
@[irreducible]
def classCutoff (c : S.Classes) : (InfinitePlace E → 𝔰.G₁) → ENNReal :=
  (S.exists_cutoff_classUnipotent ((S.classUnipotent₀ c).subgroupOf (S.classUnipotent c))).choose *
    S.reducedIndicator

/-! ### Scales, Gram matrices and the covolume -/

/-- Let γ be rational, v an infinite place and a, b frame indices in 0, …, ϱ. The (a, b) frame
product of the rescaled image `ratToInf γ v` of γ in G₁ is the image under the embedding `Φ v` of
the (a, b) entry of Z(γ) = `frameProducts γ`, times κ_v^(ϱ-a) κ_v^(ϱ-b) / N. -/
@[simp]
lemma realFrameGram_ratToInf (γ : S.G E) (v : InfinitePlace E) :
    ∀ a b : Fin (𝔰.ϱ + 1),
      realFrameGram (S.ratToInf γ v) a b =
        ↑(S.realM v ^ (𝔰.ϱ - a) * S.realM v ^ (𝔰.ϱ - b) / S.N) * Φ v (S.frameProducts γ a b) := by
  simp [frameGram, mul_apply, basisScale, ← ofReal_pow, splitGram, middleGram, Nat.Prime.ne_zero,
    forall_fin_succ', Matrix.one_apply, fieldEq]

/-! ### The level as a unit, and conditions on reductions and on sets of terms -/

/-- The level M = p₀p₁ as a unit of the finite adeles of E. -/
def ideleM : (𝔸f E)ˣ :=
  Units.map (algebraMap E (𝔸f E)).1 (Units.mk0 S.M (by simp [Nat.Prime.ne_zero]))

end Filling

end New

end
end GRHReadable
end


