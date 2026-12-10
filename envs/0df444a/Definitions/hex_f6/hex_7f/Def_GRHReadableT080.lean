-- Prove2me | Definitions.hex_f6.hex_7f.Def_GRHReadableT080
-- name    : GRHReadableT080
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:26:06.864289+00:00
-- url     : https://prove2.me/theorems/f67f164d-a29d-50d4-98c3-cec8e9525e43
-- title:
--   Definitions bundle GRHReadableT080 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 111 declarations of that development: 37 definitions, 1 inductive type or structure, 4 instances and 69 theorems. The definitions and types are `GRHReadable.New.Filling.IsAdmissible`, `GRHReadable.New.Filling.identitySecondMoment`, `GRHReadable.New.Filling.mainSecondMoment`, `GRHReadable.New.Filling.scaledSiegelConst`, `GRHReadable.New.Filling.siegelConst`, `GRHReadable.New.Filling.sourceDim`, `GRHReadable.New.Filling.unipotentCovolume`, `GRHReadable.New.Filling.unipotentOrder`, `GRHReadable.New.Floors.RealPlaceSizes.complexData`, `GRHReadable.New.GL.branchKernel`, `GRHReadable.New.GL.branchRows`, `GRHReadable.New.GL.branchVector`, `GRHReadable.New.GL.detPowToPoly`, `GRHReadable.New.GL.extendedTensor`, `GRHReadable.New.GL.extremalFilling`, `GRHReadable.New.GL.extremalRows`, `GRHReadable.New.GL.frontPermutation`, `GRHReadable.New.GL.frontRenaming`, `GRHReadable.New.GL.leadingMinorAlong`, `GRHReadable.New.GL.newRowOrder`, `GRHReadable.New.IsAuxiliary`, `GRHReadable.New.Selmer.pointChar`, `GRHReadable.New.Selmer.unionWithConj`, `GRHReadable.New.SpansBranchingMaps`, `GRHReadable.New.blockArray`, `GRHReadable.New.flatColumns`, `GRHReadable.New.heckePolyOp`, `GRHReadable.New.iwahoriDegree`, `GRHReadable.New.leadingFactor`, `GRHReadable.New.leadingWedge`, `GRHReadable.New.leadingWedgeMatrix`, `GRHReadable.New.locConst`, `GRHReadable.New.offPlace`, `GRHReadable.New.partialCosets`, `GRHReadable.New.partialHecke`, `GRHReadable.New.positionEntry`, `GRHReadable.New.schurComplementArray`, `GRHReadable.New.topBlock`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.SemilocalProducts`, `Lib.Adelic.Reduction.DefiniteClassSums`, `Lib.Adelic.TraceFormula.OffPlace`, `Lib.DiscreteSeries.Bruhat.ComplexPlace`, `Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability`, `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension`, `Lib.GLn.Branching.IntegralMap`, `Lib.GLn.Branching.NormBound`, `Lib.GLn.SchurModule.GramMatrix`, `Lib.GLn.SchurModule.LeadingRows`, `Lib.GLn.SchurModule.WeylKernel`, `Lib.GaloisRep.Main.SelmerModules`, `Lib.LocalGL.Iwahori.HeckeDegrees`, `Lib.Weil.Unramified.SplitHecke`, `New.Congruences.Selmer.AuxiliaryPrimes`, `New.Spanning.Frames.RealPlaceGauge`, `New.Spanning.RemainingTerms.Box`, `New.Spanning.Unfolding.BesselLevelStructure`, `New.Spanning.Unfolding.Setup`.
--
--   **Imports.** It imports the bundles `GRHReadableT060`, `GRHReadableT061`, `GRHReadableT063`, `GRHReadableT064`, `GRHReadableT065` and `GRHReadableT066` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT094`, `GRHReadableT095`, `GRHReadableT096`, `GRHReadableT097`, `GRHReadableT104`, `GRHReadableT105` and `GRHReadableT106`; the statements `GRHReadable.New.Filling.hasSum_amplitudeSum_of_cutoff` and `GRHReadable.New.Filling.integral_classCutoff_eq_unipotentCovolume`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_e6.hex_da.Def_GRHReadableT060
import Definitions.hex_b1.hex_73.Def_GRHReadableT061
import Definitions.hex_21.hex_fe.Def_GRHReadableT063
import Definitions.hex_a3.hex_b9.Def_GRHReadableT064
import Definitions.hex_36.hex_f4.Def_GRHReadableT065
import Definitions.hex_70.hex_95.Def_GRHReadableT066

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.DefiniteClassSums
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.HasFiniteType end GRHReadable.New.HasFiniteType
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Mahler's criterion for hermitian spaces and class sums for definite spaces

For a hermitian space `V : New.Space E n s`, the rational unitary group embeds in the adelic unitary
group `New.G E s` with image `V.Γ`, and in its finite part with image `V.Γf`. Mahler's criterion
follows from short bases, whose Gram matrices take finitely many values. It gives compactness modulo
the rational points when all signs agree. For the signs `1`, it also gives finiteness of classes.
For such a space, the integral over `Γ \ G` of a suitable invariant function is then a class
sum. Here `K₀` is `New.stdLevel`, and `New.classSum` sums over the double cosets `Γf \ G_f / K` with
weights `1 / #(Γf ∩ g K g⁻¹)`.

## Main definitions and results

* `New.Space.mahler_criterion`: Mahler's criterion; the `g` of bounded height lie in `V.Γ * C` for
  one compact set `C`.
* `New.Space.isCocompact_of_definite`: if all signs agree, the adelic group is compact modulo
  `V.Γ`. `New.Space.isCocompact_Gamma` is the case of the signs `1`.
* `New.Space.isCocompact_finitePart`: for the signs `1`, the finite part of the group is
  compact modulo `V.Γf`.
* `New.Space.hasFiniteType_of_isLevel`: for the signs `1`, finitely many classes with finite
  stabilisers.
* `New.Space.integral_quotMeasure_eq_classSum`: take a space with signs `1` and a continuous, left
  `Γ`-invariant function on `G`. Suppose that its average over the infinite places is fixed under
  right translation by an open `K ≤ K₀`. Then its integral over `Γ \ G` is `[K₀ : K]⁻¹` times the
  class sum of this average. `New.Space.classIntegral_eq_integral` is the case of functions of the
  finite part.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s), with s the signs, at the infinite places and 1 at the finite places.
* `New.Space.move`: the space `V.move g` is the space with the same J and the point x g; its lattice
  `baseLattice` is the lattice at `g`, and the norm of `archCoords u` is the length of u at `g`.
* `New.Space.height`: the height ht(g) = 1/λ, with λ the first minimum cut off at 1
  (`New.Space.firstMinimum`) of the moved space `V.move g`.
* `New.IsLevel`: an open subgroup of `K₀`, with index `New.stdLevelIndex` in `K₀`.

## Relation to the literature

Known; see `Lib.Adelic.Reduction.FiniteVolume` and `Lib.Adelic.QuotientMeasure.Basic` for sources.
-/

/-!
## Mahler compactness, and finiteness of classes in the definite case

`V` is a matrix `J` over `E` with an adelic point `x`. `New.G E s` is the unitary group of the
standard form. `V.ratEmbed γ = x⁻¹ γ x` embeds `U(J)(E)` in it with image `V.Γ` (finite parts:
`V.Γf`), and `V.toRatCoords g = x g x⁻¹`.
-/

/-!
## Unimodularity and the integral over [G] as a class sum

The Haar measures of `New.Gf` (finite points) and `New.G` (all adelic points) are right invariant.
-/

namespace New

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Set _root_.Set _root_.DoubleCoset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.GRHReadable.New.HasFiniteType

section FinitePart

variable {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- `Gf E n` is unimodular: the rational points of the standard space are a lattice in it. -/
instance instIsMulRightInvariantGfVolume : (volume : Measure (Gf E n)).IsMulRightInvariant :=
  isMulRightInvariant_of_finite_covolume
    (isFiniteMeasure_quotMeasure_of_cocompact _ (stdSpace E n).isCocompact_finitePart)

end FinitePart

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {W : Type*} [RCLike W]

/-- `G` is unimodular, as a product of unimodular groups. -/
instance instIsMulRightInvariantGVolume : (volume : Measure (G E s)).IsMulRightInvariant := by
  apply_rules [prod.instIsMulRightInvariant, pi.isMulRightInvariant]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.SemilocalProducts
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.New.Space end GRHReadable.New.Space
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

section RationalNear

open _root_.NumberField _root_.GRHReadable.New.Space

/-- Let `d ≠ 0` lie in the different of the CM field `E`, and let `f = Core.numInfPlaces E` be the
number of infinite places. For every adele `(z, y)` there is `a` in `E` such that `y - a` lies
in the ring `Ô E` of integral finite adeles and `‖z w - Φ w a‖ ≤ (2 * f) ^ 2 * ‖Φ w d‖` at all
infinite places `w`, where `Φ w` is the chosen complex embedding at `w`. -/
lemma New.exists_principal_near_of_mem_differentIdeal {E : Type} [Field E] [CMType E] {d : 𝓞 E}
    (hd : d ≠ 0) (hd_diff : d ∈ differentIdeal ℤ (𝓞 E)) (z : InfinitePlace E → ℂ) (y : 𝔸f E) :
    ∃ a : E,
      y - algebraMap E (𝔸f E) a ∈ Ô E ∧
      ∀ w : InfinitePlace E, ‖z w - Φ w a‖ ≤ (2 * Core.numInfPlaces E) ^ 2 * ‖Φ w d‖ := by
  obtain ⟨r, hr⟩ : ∃ r : E, y - algebraMap E (𝔸f E) r ∈ Ô E := exists_sub_mem_Ô y
  -- Approximate `u = (z - r) / d` by `2 a / d` with `a` in the lattice of `stdSpace E Unit`, that
  -- is, an integer of `E`; then `r + 2 a` is close to `z`.
  let u : EuclideanSpace ℂ (InfinitePlace E × Unit) := .toLp 2 fun (w, _) ↦ (z w - Φ w r) / Φ w d
  obtain ⟨a, ha, h_near⟩ : ∃ a ∈ (stdSpace E Unit).baseLattice,
      ‖u - (stdSpace E Unit).archCoords ((2 / d : E) • a)‖ ≤
        (2 * (Core.numInfPlaces E * Fintype.card Unit)) ^ 2 / (stdSpace E Unit).firstMinimum :=
    (stdSpace E Unit).exists_norm_sub_archCoords_le hd hd_diff u
  refine ⟨r + 2 * a (), ?_, fun w ↦ ?_⟩
  · rw [map_add, ← sub_sub]
    exact sub_mem hr (by simpa [vecAtPoint] using nsmul_mem ha 2 ())
  · -- This lattice has minimum at least `1`; read the bound at `w` and multiply by `‖Φ w d‖`.
    have h_min : 1 ≤ (stdSpace E Unit).firstMinimum := one_le_firstMinimum fun _ _ ↦ rfl
    grw [← h_min, ← PiLp.norm_apply_le _ (w, ())] at h_near
    have h_w : ‖(z w - Φ w r) / Φ w d - Φ w (2 / d * a ())‖ ≤ (2 * Core.numInfPlaces E) ^ 2 := by
      simpa [u, archCoords, vecAtPoint] using h_near
    simpa [div_mul_eq_mul_div, ← sub_div, hd, div_le_iff₀, sub_sub] using h_w

end RationalNear

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.SplitHecke
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke operators and Hecke polynomials at split places; spherical eigenvectors

Let `w` be a split finite place (`star w ≠ w`) with residue field of order `q`. Through
`New.ofSplitPlace`, the spherical Hecke operators of `GL_n(E_w)` act on representations of the
finite adelic unitary group `New.Gf`. A vector is spherical at `w` when it lies in
`New.sphericalAt`, that is, when it is fixed by the integral elements `New.maxCompactAt` supported
at `w` and `w̄`.

## Main definitions and results

* `New.heckeSplit`: the operator `T_{w,j}` of the double coset `New.basicDoubleCoset` of
  `diag (ϖ 1_j, 1)`.
* `New.heckeSplit_star`: on vectors spherical at `w`, `T_{w̄,j}` is the action at `w` of the inverse
  double coset. Hence `New.heckeSplit_dual` (`ϖ T_{w̄,i} = T_{w,n-i}` on such vectors) and
  `New.heckeSplit_adjoint` (`T_{w̄,j}` is adjoint to `T_{w,j}` on spherical vectors, for a
  `G_f`-invariant pairing).
* `New.heckeSplit_comm`: the operators at two split places commute on vectors spherical at both.
* `New.IsUnitary.le_span_joint_eigenvectors`: in a representation unitary for a form `B`
  (`B y y > 0` for `y ≠ 0`, `B (π g x) (π g y) = B x y`), a finite-dimensional stable space of
  spherical vectors is spanned by joint eigenvectors. `New.IsUnitary.le_span_hecke_eigenvectors` is
  the form for places given by a predicate.
* `New.heckePolyEval`, `New.heckePolyOp`: the Hecke polynomial `∑ (-X)^i q^(i choose 2) T_{w,i}`,
  where `i` runs from `0` to `n`, `q` is the order of the residue field at `w`, and
  `New.heckePolyOp` takes the `T_{w,i}` to be the operators `New.heckeSplit`, while
  `New.heckePolyEval` allows any coefficients `t i`.
* `New.HasHeckePolynomial`: vectors spherical at `w` (`New.sphericalAt`) on which this polynomial
  acts by given scalars.

Notions from other files:
* `New.levelSpace`: For a representation π of G, a subgroup K and a character χ of K, the submodule
  of vectors v with π(k)v = χ(k)v for all k in K.
* `New.heckeFun`: For a function f on G, the operator ∑ f(g)π(g), summed over representatives g of
  G/K.
* `New.stdLevel`: The subgroup K₀ = G_f ∩ GL_n(Ô) of the finite adelic unitary group.
* `New.Gf.supportedOn`: The subgroup of G_f of elements supported on S ∪ S̄, that is, with component
  1 at every place outside S ∪ S̄; `New.Gf.trivialOn`: those with component 1 at every place in S.
* `New.localIntGL`: For a finite place w of E, the subgroup GL_n(O_w) of GL_n(E_w) of matrices that,
  with their inverses, have entries in the local integers.

## Relation to the literature

Known; see `Lib.General.LinearAlgebra.IntegralLattices` for sources.
-/

namespace New

/-! ## The Hecke polynomial at a split place -/

section HeckePolynomial

variable (n : Type*)
  {W E : Type*} [Fintype n] [DecidableEq n] [AddCommGroup W] [Module ℂ W] [Field E] [NumberField E]
  [NumberField.IsCMField E] (π : Representation ℂ (Gf E n) W) (w : FinPlace E)

variable {n w} (hw : star w ≠ w)

/-- The Hecke polynomial at `w` as a family of operators on `π`: the function sending `X : ℂ` to
`∑ i ≤ n, (-X)^i q^(i choose 2) T_{w,i}`, with `n` the rank and `q` the order of the residue
field at `w`. Here `hw` is a proof that `star w ≠ w`. -/
noncomputable def heckePolyOp : ℂ → Module.End ℂ W := heckePolyEval n w (heckeSplit π hw)

end HeckePolynomial

/-!
## Spherical eigenvectors and adjoints of the Hecke polynomial

Eigenvectors of the `T_{w,i}` and of the Hecke polynomial, equivariant maps and adjoints.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.OffPlace
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Test functions with a deeper level at an auxiliary place

Let `v` be a split place at which the level `K` is maximal, and let `K'` be the part of `K` whose
component at `v` lies in a subgroup `J` of `GL_n(E_v)`. For a group algebra element `a` that is
integral at `v`, removing the components at `v` and its conjugate gives an element whose function
of level `K'` is the function of `a` of level `K`, cut off to the points with component at `v` in
`J`. So it is cuspidal at a place `w` other than `v` and its conjugate if the function of `a` is.
The function of a product with a factor at `v` in a set `S` is supported at `v` in `S J`.

Notions from other files:

* `Gf E n` is the finite adelic unitary group, and `g.atPlace v` is the component of `g` at `v`.
* For a split place `v` (one that differs from its conjugate), `ofSplitPlace hv k` is the element
  with component `k` at `v`, the inverse conjugate transpose of `k` at the conjugate of `v`, and `1`
  at all other places.
* `spanOn ℂ S` is the space of the group algebra elements that are combinations of the elements
  of the set `S`.
* `convIndicator` sends a group algebra element `a` to the test function `a ⋆ 1_K` of level `K`.
* `maxCompactAt n v` is the group of integral elements supported at `v` and its conjugate, and
  `localIntGL n v` is `GL_n(O_v)`.

## Relation to the literature

Known result: Test functions with a deeper level at an auxiliary split place, by removing the
components there. It serves `Lib.Adelic.TraceFormula.CuspidalComparison`.
-/

open _root_.NumberField _root_.MonoidAlgebra

namespace New

open _root_.GRHReadable.New.Variety

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {v w : FinPlace E}

/-- The homomorphism that removes from an element its components at the split place `v` and at
the conjugate of `v`. -/
noncomputable def offPlace (hv : v.IsSplit) : Gf E n →* Gf E n :=
  MonoidHom.mk' (fun g ↦ g * (ofSplitPlace hv (g.atPlace v))⁻¹) fun g h ↦ by
    have h_comm : Commute (ofSplitPlace hv (g.atPlace v)) (h * (ofSplitPlace hv (h.atPlace v))⁻¹) :=
      Gf.commute_supportedOn_trivialOn (ofSplitPlace_mem_supportedOn hv _) (by simp)
    simp only [map_mul, mul_inv_rev, mul_assoc, h_comm.inv_left.eq]

/-- Removing the components of `g` at `v` and its conjugate is dividing `g` by the element
`ofSplitPlace hv (g.atPlace v)`, which has these components and is `1` at all other places. -/
lemma offPlace_apply (hv : v.IsSplit) (g : Gf E n) :
    offPlace hv g = g * (ofSplitPlace hv (g.atPlace v))⁻¹ := rfl

@[simp] lemma atPlace_offPlace (hv : v.IsSplit) (g : Gf E n) : (offPlace hv g).atPlace v = 1 := by
  simp [offPlace_apply]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.ComplexPlace
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The place ℂ: polar coordinates, Cartan decomposition and the measure of the hyperboloid

The archimedean instance of the local theory: the place `ℂ` and the top floor `ϱ` of the group
`New.Shape.G₁`, the unitary group of `ϱ` hyperbolic planes plus `V_ϱ = X₀ ⊕ ℂ z`, where `X₀ = ℂ^κ`
is standard and `h(z, z) = -1`. `New.RealPlace.embedH` embeds `U(X₀)` (written `U 1`) in it.
`floorGroup l` is the subgroup that fixes the basis vectors of the floors below `l`.

* `New.Floors.complexPlace`, `New.Floors.complexBasis`: `ℂ` is a place (`New.Floors.Place`); a
  hyperbolic basis of `V_ϱ`.
* `New.Floors.lintegral_eq_polar`: polar coordinates on `ℂ^κ` by the unitary group.
* `New.Floors.cellChart`, `New.Floors.cellDensity`, `New.Floors.cellLaw`: for each floor a chart
  `ℂ → G₁` (a boost at the top for `c ≠ 0`, a Weyl element otherwise), its density, and the law of
  its inverse.
* `New.Floors.cartan_decomposition`: the Cartan decomposition `U(X₀) · boost · U(X₀)` of an element
  of the top floor group whose corner entry `h(z, σ z)` has absolute value above 1.
* `New.Floors.map_orbitPoint_cellLaw_top`: polar coordinates for the measure of the hyperboloid
  `h(v, v) = -1`.

Notions from other files:
* `New.Shape.middleGram`: for a scalar N, the diagonal matrix on κ plus one point, with entries 1 on
  κ and −N at the extra point.
* `New.Floors.FloorGroups.orbitPoint`: for b ≤ ϱ and an isometry g, the vector g⁻¹f_b, where
  f = (e_0, …, e_{ϱ-1}, z) is the frame; `𝔰.top` is the position ϱ of z.
* `New.Floors.HyperbolicBasis.floorQuadricMeasure`: the measure on a quadric in V_b, a level set of
  v ↦ h(v, v) (by default h(f_b, f_b)): the image of `New.Floors.Place.quadricMeasure` under the
  basis `F.floorBasis b`.
* `New.realFrameGram`: for y in G₁, the (ϱ+1)×(ϱ+1) complex matrix Z(y) of products h(f_j, y f_l) of
  the frame with its translate.

## Relation to the literature

Known results: polar coordinates on ℂ^κ, the Cartan decomposition of a unitary group of rank one,
and the invariant measure of the hyperboloid h(v, v) = −1, here written in the coordinates of the
top floor. Source: Knapp, Lie Groups Beyond an Introduction; Helgason, Groups and Geometric
Analysis, Ch. I §5.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Matrix _root_.Matrix _root_.Real _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.Complex _root_.ComplexConjugate _root_.GRHReadable.New.RealPlace _root_.Sum _root_.Set.Sum _root_.GRHReadable.New.Floors.FloorGroups _root_.GaussianFourier _root_.ComplexOrder _root_.GRHReadable.Function _root_.Function

variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {𝔰 : Shape}

/-! ### The top floor: Cartan decomposition and the hyperboloid -/

/-- For Γ + |c|² ≥ 0 the point `hyperboloidPoint Γ (c, u)` has h(v, v) = Γ. -/
lemma star_dotProduct_hyperboloidPoint {Γ : ℝ} {c : ℂ} (hΓ : 0 ≤ Γ + ‖c‖ ^ 2)
    (u : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    star (hyperboloidPoint Γ (c, u)) ⬝ᵥ
      (𝔰.middleGram (1 : ℂ)).splitGram *ᵥ hyperboloidPoint Γ (c, u) = Γ := by
  -- the column of `u` at `k₀` has norm one
  have h_col : ∑ i, (‖u.val.val i 𝔰.k₀‖ : ℂ) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, conj_mul'] using congr_fun₂ u.2 𝔰.k₀ 𝔰.k₀
  -- the part in X₀ has squared norm `Γ + ‖c‖²` and the entry at z contributes `-‖c‖²`
  suffices ((√(Γ + ‖c‖ ^ 2) ^ 2 : ℝ) : ℂ) + -(‖c‖ : ℂ) ^ 2 = Γ by
    simpa [apply_ite conj, -map_mul, ← Finset.sum_mul, ← Finset.mul_sum, h_col,
      abs_of_nonneg (sqrt_nonneg _), dotProduct, mulVec, splitGram, middleGram,
      Matrix.one_apply, Pi.single_apply, conj_mul', mul_pow, inclMatrix] using this
  simp [sq_sqrt hΓ]

/-- Polar coordinates on the slice of X₀ ⊕ ℂz with coordinate c at z, for |κ| > 1: with r the
squared norm of the part in X₀ and r = 2t + |c|², the integral over x ∈ X₀ of f(h(v, v), v) is,
where v is (x, c) in the indices `MiddleIndex` of X₀ ⊕ ℂz, put by `inclMatrix` into the coordinates
`BesselIndex` of the whole space, ∫ S((2t + |c|²)⁺) ∫ f(2t, `hyperboloidPoint (2t) (c, u)`) du dt, S
being `sphereDensity k`. -/
lemma lintegral_slice_eq_hyperboloid (hk : 1 < 𝔰.k) (c : ℂ)
    {f : ℂ × (𝔰.BesselIndex → ℂ) → ENNReal} (hf : Measurable f) :
    (∫⁻ x : 𝔰.κ → ℂ,
        let v : 𝔰.BesselIndex → ℂ :=
          inclMatrix ℂ (inr ∘ inl : 𝔰.MiddleIndex → 𝔰.BesselIndex) *ᵥ (x ⊕ᵥ fun _ : Unit ↦ c)
        f (star v ⬝ᵥ (𝔰.middleGram (1 : ℂ)).splitGram *ᵥ v, v)) =
      ∫⁻ t : ℝ, .ofReal (sphereDensity 𝔰.k (2 * t + ‖c‖ ^ 2)⁺) *
        ∫⁻ u : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
          f ((2 * t : ℝ), hyperboloidPoint (2 * t) (c, u)) := by
  let F (r : ℝ) : ENNReal :=
    ∫⁻ u : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
      f ((r - ‖c‖ ^ 2 : ℝ), hyperboloidPoint (r - ‖c‖ ^ 2) (c, u))
  have h_point {r : ℝ} (u : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
      inclMatrix ℂ (inr ∘ inl : 𝔰.MiddleIndex → 𝔰.BesselIndex) *ᵥ
          ((u.val.val *ᵥ √r • Pi.single 𝔰.k₀ 1) ⊕ᵥ fun _ ↦ c) =
        hyperboloidPoint (r - ‖c‖ ^ 2) (c, u) := by
    simp [mul_comm, inclMatrix, funext_iff, mulVec, dotProduct, Matrix.one_apply, Pi.single_apply]
  calc _ = ∫⁻ r in Ioi 0, .ofReal (sphereDensity 𝔰.k r / 2) * F r := by
        rw [lintegral_eq_polar 𝔰.k₀ (by fun_prop)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        simp [F, h_point, star_dotProduct_hyperboloidPoint, hr.le]
    _ = ∫⁻ r, .ofReal (sphereDensity 𝔰.k r⁺ / 2) * F r := by
        -- for `k > 1` the density vanishes at `r⁺ = 0`
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun r ↦ ?_
        by_cases hr : 0 < r <;> simp [hr, le_of_not_gt, le_of_lt, show 𝔰.k - 1 ≠ 0 by omega]
    _ = ∫⁻ t, 2 * (.ofReal (sphereDensity 𝔰.k (2 * t + ‖c‖ ^ 2)⁺ / 2) *
          F (2 * t + ‖c‖ ^ 2)) := by
        conv_lhs =>
          rw [← lintegral_add_right_eq_self _ (‖c‖ ^ 2), ← smul_map_volume_mul_left two_ne_zero]
        rw [lintegral_smul_measure, lintegral_map (by fun_prop) (by fun_prop), smul_eq_mul,
          ← lintegral_const_mul' _ _ (by simp)]
        norm_num
    _ = _ := lintegral_congr fun t ↦ by
        simp [F, ← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul, mul_div_cancel₀]

/-- For k = |κ| > 1, let h be standard on X₀ = ℂ^κ with h(z, z) = −1. The measures
`hyperboloidMeasure (2 Im β)` on the level sets h(v, v) = 2 Im β, β skew, disintegrate the volume of
V_ϱ = X₀ ⊕ ℂz along h(v, v). The volume is extended by zero to the whole space, and integrating
f(δ⁻¹β, v) against them and then over β = ri (Lebesgue in r) gives the integral of f(h(v, v), v);
here δ = i/2, so δ⁻¹β = 2 Im β. -/
lemma isDisintegration_hyperboloidMeasure (hk : 1 < 𝔰.k) :
    complexPlace.IsDisintegration
      (volume.map (inclMatrix ℂ (inr ∘ inl : 𝔰.MiddleIndex → 𝔰.BesselIndex) *ᵥ ·))
      (𝔰.middleGram (1 : ℂ)).splitGram
      fun β : skewAdjoint ℂ ↦ hyperboloidMeasure (2 * im (β : ℂ)) := by
  refine ⟨fun {g} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) ↦ ?_, fun f hf ↦ ?_⟩
  · -- the integrands vanish off one compact set of `(c, h)`, as `c` is the coordinate at `z`
    simp (disch := with_unfolding_all fun_prop) only [lintegral_map,
      lintegral_withDensity_eq_lintegral_mul, Pi.mul_apply]
    have h_compact : IsCompact
        (((· 𝔰.z) '' tsupport g) ×ˢ (univ : Set (U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)))) :=
      (hg_supp.image_of_continuous (· 𝔰.z)).prod isCompact_univ
    -- the first coordinate of a point where the integrand is nonzero is the value at `z`
    exact continuous_lintegral_and_lt_top h_compact (by fun_prop) fun _ _ h_ne ↦
      ⟨⟨_, subset_closure (right_ne_zero_of_mul h_ne), by simp⟩, trivial⟩
  -- split off the coordinate `c` at `z`
  have h_split (g : (𝔰.MiddleIndex → ℂ) → ENNReal) (hg : Measurable g) :
      ∫⁻ a, g a = ∫⁻ c : ℂ, ∫⁻ x : 𝔰.κ → ℂ, g (x ⊕ᵥ fun _ ↦ c) := by
    rw [← (measurePreserving_sumElim (A := ℂ) (ι := 𝔰.κ) (κ := Unit)).lintegral_comp hg,
      volume_eq_prod, lintegral_prod_symm _ (by fun_prop),
      ← (volume_preserving_funUnique Unit ℂ).symm.lintegral_comp (by fun_prop)]
    rfl
  simp (disch := with_unfolding_all fun_prop) only [lintegral_hyperboloidMeasure]
  rw [lintegral_map (by fun_prop) (by fun_prop), lintegral_lintegral_swap (by fun_prop),
    h_split _ (by fun_prop)]
  refine lintegral_congr fun c ↦ ?_
  -- the skew elements are `t * I`, and `δ⁻¹ (t * I) = 2 t`
  rw [lintegral_slice_eq_hyperboloid hk c hf, complexPlace_skewMeasure,
    lintegral_map (by fun_prop) (by fun_prop)]
  simp [mul_comm, mul_left_comm, ← mul_assoc I, I_mul_I]

/-- Polar coordinates on the hyperboloid h(v, v) = −1 of V_ϱ = X₀ ⊕ ℂz, where X₀ has an orthonormal
basis indexed by κ and h(z, z) = −1, assuming `1 < 𝔰.k` (i.e. |κ| > 1). Let c have the law
`cellDensity`(c) dc, let w_ϱ(c) be the boost `cellChart 𝔰 ϱ c`, and let h ∈ U(X₀), embedded in G₁ by
`embedH`, have the Haar probability law. Then the map σ ↦ σ⁻¹z (`orbitPoint` at the top position)
carries the law of w_ϱ(c)⁻¹h to `floorQuadricMeasure`, the image of `quadricMeasure` of that
hyperboloid under the basis `complexBasis 𝔰`. -/
lemma map_orbitPoint_cellLaw_top (hk : 1 < 𝔰.k) :
    (cellLaw 𝔰.ϱ ∗ₘ volume.map embedH).map (orbitPoint 𝔰.top) =
    (complexBasis 𝔰).floorQuadricMeasure 𝔰.top := by
  -- By uniqueness of disintegrations the right side is `hyperboloidMeasure (-1)`; the left side
  -- becomes this measure on substituting `-c` for `c` and `h⁻¹` for `h`.
  have h_quadric : (complexBasis 𝔰).floorQuadricMeasure 𝔰.top = hyperboloidMeasure (-1) := by
    rw [((complexBasis 𝔰).isDisintegration_floorVolume 𝔰.top
      map_inclMatrix_middle_eq_floorVolume).unique (isDisintegration_hyperboloidMeasure hk)]
    simp [splitGram, middleGram]
  refine ext_of_lintegral _ fun f hf ↦ ?_
  rw [h_quadric, lintegral_hyperboloidMeasure _ hf]
  simp (disch := with_unfolding_all fun_prop) only [lintegral_map, lintegral_mconv,
    lintegral_withDensity_eq_lintegral_mul, Pi.mul_apply]
  show ∫⁻ c : ℂ, cellDensity 𝔰 𝔰.ϱ c *
      ∫⁻ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), f (orbitPoint 𝔰.top ((cellChart 𝔰 𝔰.ϱ c)⁻¹ * embedH h)) =
    ∫⁻ c : ℂ, .ofReal (sphereDensity 𝔰.k (-1 + ‖c‖ ^ 2)⁺) *
      ∫⁻ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), f (hyperboloidPoint (-1) (c, h))
  rw [← lintegral_neg_eq_self]
  refine lintegral_congr fun c ↦ ?_
  rw [← lintegral_inv_eq_self]
  by_cases hc : 1 < ‖c‖
  · have hc_neg : 1 ≤ ‖-c‖ := by simpa using hc.le
    -- `h` times the boost at `-c` takes `z` to `√(‖c‖² - 1) h x + c z`
    have h_point (h : U 1) : orbitPoint 𝔰.top ((cellBoost 𝔰 (-c) hc_neg)⁻¹ * embedH h⁻¹) =
        hyperboloidPoint (-1) (c, h) := by
      simp [cellBoost, hyperboloidPoint, mul_comm, orbitPoint,
        val_toBesselH_apply_coe, inclMatrix, neg_add_eq_sub, funext_iff, mulVec, dotProduct,
        Matrix.mul_apply, Pi.single_apply, Matrix.one_apply]
    simp only [cellChart_top_of_one_le hc_neg, h_point]
    simp [cellDensity, neg_add_eq_sub]
  · -- for `‖c‖ ≤ 1` both densities vanish, as `k > 1`
    have h_pos : (‖c‖ ^ 2 - 1)⁺ = 0 :=
      posPart_eq_zero.2 (sub_nonpos.2 (pow_le_one₀ (norm_nonneg c) (not_lt.1 hc)))
    simp [cellDensity, neg_add_eq_sub, h_pos, show 𝔰.k - 1 ≠ 0 by omega]

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Exponentials in U(diag ε) and holomorphic extension of coefficients of highest vectors

The group is `New.USign ε = U(diag ε)` with compact subgroup `New.maxCompactU ε = U(diag ε) ∩ U(n)`.
Every element of the compact subgroup is an exponential, and every element of the group is a product
of two exponentials, so each element is joined to `1` by an analytic path in the group. A function
`F` on a product of copies of this group is holomorphic of weight `u` for the order `o`
(`New.IsHolOfWeight ε o u F ε'`) if it extends analytically to products `h * b` of tuples by
`F' (h * b) = (∏ τ, diagChar (u τ) (b τ)) * F h`. Here each `b τ` is triangular for `o`, and `h τ`,
`b τ` are block diagonal for `ε'` (no condition for `ε' = 1`). For injective `o`, products of
principal minors `New.weightMinors` of dominant weights (`weightMinors l g` is the product over
integers `t` of the principal minor of `g` on `{i | t ≤ l i}`, divided by `det g` when `t ≤ 0`) and
coefficients of highest vectors are such functions. For dominant weights the file computes their
weighted means over circles and, for a single copy of the group, their integrals against
`conj (weightMinors w)` over `New.maxCompactU ε`.

## Main definitions and results

* `New.exists_expU_eq_maxCompactU`: an element of the compact subgroup
  `New.maxCompactU ε = U(diag ε) ∩ U(n)` is the exponential of a block diagonal element of the Lie
  algebra (take the logarithm by the functional calculus).
* `New.exists_eq_expU_mul_expU`: every element of the group is a product of two exponentials, by the
  polar decomposition `New.exists_polar`.
* `New.isHolOfWeight_weightMinors`, `New.HCParam.IsKHighest.isHolOfWeight_coeffMap`: products of
  principal minors `New.weightMinors` and coefficients of highest vectors are holomorphic of a
  weight (`New.IsHolOfWeight`).
* `New.IsHolOfWeight.integral_mul_conj_weightMinors`: the integral of `F` against
  `conj (weightMinors w)` over the compact group `New.maxCompactU ε`.

Notions from other files:
* `New.unitaryLie J`, `New.expU`: the Lie algebra of U(J), made of the matrices `X` with
  `Xᴴ J + J X = 0`, and its exponential map to U(J).
* `New.blockDiagAlg ε`: the matrices that commute with `diag ε` (`New.signMatrix ε`), that is the
  block diagonal matrices for the signs `ε`.
* `New.IsBorelMatrix o b`: `b` is invertible and `b i j = 0` whenever `o j < o i`.
* `New.diagChar w b`: the product `∏ i, b i i ^ w i` of powers of the diagonal entries.
* `New.IsKDominant ε o w`: `w j ≤ w i` whenever `ε i = ε j` and `o i < o j`.

## Relation to the literature

Known result: the coefficient of the highest vector of a holomorphic discrete series representation
and its reproducing property. Here the setting is powers of U(p,q), using functions on the group
that extend holomorphically to the group times a Borel subgroup instead of the bounded domain.
Source: Harish-Chandra, Representations of semisimple Lie groups IV-VI, Amer. J. Math. 77 (1955), 78
(1956); A. Knapp (1986); A. Koranyi, A simplified approach to the holomorphic discrete series, arXiv
2312.16350.
-/

/-! ## Exponentials in U(diag ε) and its maximal compact subgroup -/

/-!
## Holomorphic functions of weight u: coefficients of highest vectors and circle means

The extension of coefficients and the circle mean both use a local factorisation `y = a * b` near
`1` with `b` triangular, which the inverse function theorem gives (`New.exists_borel_chart`).
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.Topology _root_.GRHReadable.Circle _root_.Circle _root_.Filter _root_.GRHReadable.New.DiscreteSeries _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Metric _root_.ComplexConjugate _root_.Matrix.Norms.L2Operator _root_.ContinuousLinearMap _root_.GRHReadable.New.U

variable {n Φ : Type} [Fintype n] [DecidableEq n] [Fintype Φ] (ε ε' : n → ℤˣ) (o : n → ℤ)

variable {ε ε' : n → ℤˣ} {o : n → ℤ} {M X : Type*} [AddCommGroup M] [Module ℂ M]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

variable [CompleteSpace X]

/-- The exponential of `lowerLiePart ε ε' o 0 Z = N - J Nᴴ J` is block diagonal for `ε'`. Here
`J = diag ε` and `N` is the part of `Z` below the diagonal for `o` inside the blocks of `ε'`. -/
lemma exp_lowerLiePart_zero_mem_blockDiagAlg (Z : Matrix n n ℂ) :
    NormedSpace.exp (lowerLiePart ε ε' o 0 Z) ∈ blockDiagAlg ε' := by
  have h_mem : lowerLiePart ε ε' o 0 Z ∈ blockDiagAlg ε' :=
    mem_blockDiagAlg.2 fun i j h_sign ↦ by simp [lowerLiePart, signMatrix, h_sign, Ne.symm h_sign]
  rw [mem_blockDiagAlg_iff_commute] at h_mem ⊢
  exact h_mem.exp_right

/-- Let `x` be highest of weight `u` for the order `-o` and the blocks of `ε'`, with `o` injective.
Then `lowerLiePart ε ε' o 0 Y = N - J Nᴴ J` acts on `x` as `N = lowerMask ε' o Y`: the strictly
upper triangular part `J Nᴴ J` kills `x`. -/
lemma HCParam.IsKHighest.apply_lowerLiePart_zero (ho : o.Injective) {ρ : GlModule n M}
    {u : n → ℤ} {x : M} (hx : (toHCParam ε' (-o)).IsKHighest ρ u x) (Y : Matrix n n ℂ) :
    ρ (lowerLiePart ε ε' o 0 Y) x = ρ (lowerMask ε' o Y) x := by
  let U : Matrix n n ℂ := signMatrix ε * (lowerMask ε' o Y)ᴴ * signMatrix ε
  have eq_lower_sub : lowerLiePart ε ε' o 0 Y = lowerMask ε' o Y - U := by
    simp [lowerLiePart, U, star_eq_conjTranspose]
  have U_block : U ∈ blockDiagAlg ε' :=
    mem_blockDiagAlg.2 fun i j hij ↦ by simp [U, signMatrix, Ne.symm hij]
  have U_tri : U.BlockTriangular o := fun i j hij ↦ by simp [U, signMatrix, hij.not_gt]
  have U_diag (a : n) : U a a = 0 := by simp [U, signMatrix]
  have U_apply : ρ U x = 0 := by simp [hx.apply_triangular ho U U_block U_tri, U_diag]
  rw [eq_lower_sub, map_sub, LinearMap.sub_apply, U_apply, sub_zero]

/-- Let `x` be highest for the order `-o` and the blocks of `ε'`, with `o` injective, and let `c` be
a continuous coefficient map for `ρ` (its derivative along `exp (s • Y)` is given by `ρ Y`). Write
`v Z = lowerLiePart ε ε' o 0 Z = N - J Nᴴ J`, with `J = diag ε` and `N` the part of `Z` below the
diagonal inside the blocks of `ε'`. Then `Z ↦ c (h * exp (v Z)) x` is complex differentiable at `0`,
although `v` is only real linear. -/
theorem HCParam.IsKHighest.differentiableAt_coeffMap_expU (ho : o.Injective) {ρ : GlModule n M}
    {u : n → ℤ} {x : M} {c : USign ε → M →ₗ[ℂ] X} (hx : (toHCParam ε' (-o)).IsKHighest ρ u x)
    (hc : ρ.IsCoeffMap c) (hc_cont : ∀ y : M, Continuous fun h : USign ε ↦ c h y) (h : USign ε) :
    DifferentiableAt ℂ (fun Z : Matrix n n ℂ ↦
      c (h * expU ⟨lowerLiePart ε ε' o 0 Z, lowerLiePart_mem_unitaryLie ε ε' o 0 Z⟩) x) 0 := by
  let v (Z : Matrix n n ℂ) : unitaryLie (signMatrix ε) :=
    ⟨lowerLiePart ε ε' o 0 Z, lowerLiePart_mem_unitaryLie ε ε' o 0 Z⟩
  -- The upper part of `v Y` kills `x`, so the derivative along real rays is complex linear.
  let D (Z : Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] X :=
    (c (h * expU (v Z)) ∘ₗ ρ.ρ.flip x).toContinuousLinearMap ∘L lowerMask ε' o
  have D_cont : Continuous D := continuous_clm_apply.2 fun Y ↦ (hc_cont _).comp (by fun_prop)
  have D_apply (Y Z : Matrix n n ℂ) : D Z Y = c (h * expU (v Z)) (ρ (v Y : Matrix n n ℂ) x) := by
    simp [D, v, hx.apply_lowerLiePart_zero ho, -lowerMask]
  have ray (Y : Matrix n n ℂ) (t : ℝ) :
      HasDerivAt (fun t : ℝ ↦ c (h * expU (v (t • Y))) x) (D (t • Y) Y) t := by
    have v_smul (s : ℝ) : v (s • Y) = s • v Y := Subtype.ext (by simp [v])
    simpa only [D_apply, v_smul] using hc h (v Y) x t
  exact (hasFDerivAt_of_rays (fun Z ↦ c (h * expU (v Z)) x) D D_cont ray).differentiableAt

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Matrix.PosDef end GRHReadable.Matrix.PosDef
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Decay, tail bounds and the L² model of the discrete series coefficient c_λ

Let `G = New.USign ε` be the unitary group of `diag ε`, let `l = 2λ` be a parameter, and let
`c_λ = New.HCParam.dsCoeff l` be its discrete series matrix coefficient. Norms of matrices are
operator norms on Euclidean space, and `a_g = New.blockDiagPart ε g` is the block diagonal part of
`g`. When `l` has gap `h`, Fischer's inequality gives `|c_λ(g)|² |det a_g|^h ≤ 1`, and the lower
bound `(‖g‖/2)² ≤ |det a_g|` turns this into polynomial decay of `c_λ`. The decay yields the
realisation of the module `U(𝔤)c_λ` in `L²(G)`. The file also gives explicit Lipschitz and tail
estimates for `l` with a big gap (`New.HCParam.HasLargeGap`) and entries bounded by `L`. Their
constants are polynomial in `L`.

## Main definitions and results

* `New.DiscreteSeries.norm_dsCoeff_le_pow`: if `l` has gap `h` (`New.HCParam.HasGap`) and `n` is
  nonempty, then |c_λ(g)| ≤ (2/‖g‖)^c for natural numbers c ≤ h.
* `New.HCParam.DsModule`, `New.HCParam.dsAction`, `New.HCParam.dsGenerator`: the module, its
  `gl n`-action by right derivatives, and its generator, which is `K`-highest by
  `New.isKHighest_dsGenerator`.
* `New.exists_smear_dsCoeffSmooth_eq`: every element of the module is an average
  ∫ α(y⁻¹) c_λ(g y) dy against a bump function α (a smearing of c_λ). This gives the decay bound
  `New.HCParam.HasLargeGap.exists_decay_bound`.
* `New.dsCoeff_schur_orthogonality`: Schur's product formula with the formal degree
  `New.HCParam.formalDegree`.
* `New.HCParam.HasLargeGap.toL2`: the embedding in `L²(G)`. The action is the derivative of right
  translation (`New.HCParam.HasLargeGap.isDerivedAction_toL2`), and each function is its own matrix
  coefficient against the generator
  (`New.HCParam.HasLargeGap.inner_toL2_dsGenerator_rightRegularL2`).
* `New.HCParam.HasLargeGap.isUnitaryCasimirGe`: the induced inner product is invariant, and the
  Casimir operator is at least `New.HCParam.casimirValue l`.

Notions from other files:
* `New.HCParam.IsKHighest`: a vector x of a gl_n-module is K-highest of weight ν if each E_aa acts
  on it by ν_a and the compact raising operators kill it.
* `New.HCParam.dsCoeff`: the function c_λ(g) = Ξ(a, a⁻¹g) of a complex matrix g, with a the block
  diagonal part of g and Ξ the normalised integral `New.HCParam.flenstedJensen`.
* `New.HCParam.HasGap`: the entries of `l = 2λ` are distinct and congruent to `n − 1` mod 2, and
  `|λ_i − λ_j| ≥ h` whenever `ε_i ≠ ε_j`.
* `New.HCParam.formalDegree`: for signs ε and l = 2λ, the reciprocal of the integral of |c_λ|² over
  U(diag ε) for the Haar measure normalised by the compact dual.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`,
`Lib.DiscreteSeries.FlenstedJensen.PsiKTypes` and `Lib.DiscreteSeries.CuspKernel` for sources.
-/

noncomputable section

/-! ## Right translation on L²(U(diag ε)) as a unitary representation -/

namespace New

/-!
## The determinant of the block diagonal part a_g

* `New.norm_det_blockDiagPart`: `|det a_g|` is the square of the absolute value of the minor on the
  indices of either sign; so the principal minor of g ∈ U(diag ε) on {i | ε i = σ}, for either sign
  σ, is nonzero (`New.U.principalMinor_sign_ne_zero`).
-/

/-!
## Decay bounds for c_λ

* `New.norm_dsCoeff_sq_mul_det_pow_le_one`: if `l` has gap `h` (`New.HCParam.HasGap`), then
  |c_λ(g)|² · |det a_g|^c ≤ 1 for natural numbers c ≤ h.
-/

section PsiDecay

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.ComplexOrder _root_.Matrix.Norms.L2Operator _root_.GRHReadable.Matrix.PosDef _root_.Matrix.PosDef _root_.GRHReadable.New.U

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l : HCParam ε}

/-- For a positive definite matrix z and an integer vector w, the product `weightMinors w z` of
principal minors of z (divided by powers of det z) is positive. -/
theorem weightMinors_pos {z : Matrix n n ℂ} (hz : z.PosDef) (w : n → ℤ) : 0 < weightMinors w z := by
  -- Each factor is a principal minor of `z`, possibly divided by `det z`; all are positive.
  refine finprod_induction _ one_pos (fun _ _ ↦ mul_pos) fun t ↦ ?_
  simp [principalMinor, toSquareBlockProp, toBlock, det_pos, hz, hz.submatrix, apply_ite]

end PsiDecay

end New

/-!
## The module U(𝔤)c_λ and its L² model

Conventions: `New.HCParam.HasLargeGap l A` is gap `500 n³ + A`; `K = U(diag ε) ∩ U(n)`; `casimirK 1`
(all signs equal) is the Casimir operator `Ω = ∑ E_ab E_ba` of `gl n`.
-/

section SchurOrthogonality

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.Complex _root_.GRHReadable.New.DiscreteSeries _root_.GRHReadable.New.GlModule _root_.InnerProductSpace _root_.Real _root_.Matrix.Norms.L2Operator _root_.Submodule _root_.MeasureTheory.Lp _root_.Real.Lp _root_.MeasureTheory.Lp.simpleFunc _root_.MeasureTheory.MemLp

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {h A : ℕ} {l : HCParam ε}

/-! ### The module generated by `c_λ` -/

/-- Equivariance on the right of the function `y ↦ (-l).dsCoeff y⁻¹`, for `l` with gap `h`. If
`x` is block diagonal, invertible and upper triangular in the order of decreasing `l`, then passing
from a group element `g` to `g * x` multiplies this function by `∏ i, x i i ^ Λ i`, where `Λ` is
the highest weight `l.lowestKType` of the lowest `K`-type. -/
theorem dsCoeff_neg_mul_borel_inv (hg : l.HasGap h) (g : USign ε) {x : Matrix n n ℂ}
    (hx_mem : x ∈ blockDiagAlg ε) (hx_borel : IsBorelMatrix (-l) x) :
    (-l).dsCoeff ((g : Matrix n n ℂ) * x)⁻¹ =
      diagChar l.lowestKType x * (-l).dsCoeff (g : Matrix n n ℂ)⁻¹ := by
  have hx_det : x.det ≠ 0 := hx_borel.2
  have h_det : (blockDiagPart ε (g : Matrix n n ℂ)⁻¹).det ≠ 0 := by
    simpa using (isAccretive_blockDiagPart_inv_mul g⁻¹).1
  -- `x` cancels in the denominator of the integrand and stays only as a right factor in the
  -- argument of `weightMinors`, which it multiplies by the character; the sides then differ only
  -- in the order of the factors.
  simp [hx_mem, hx_borel, hx_det, h_det, dsCoeff, flenstedJensen, ← mul_assoc, weightMinors_neg,
    hg.isKDominant_lowestKType.weightMinors_mul_borel hg.neg.injective, ← integral_const_mul,
    mul_div, Matrix.mul_inv_rev, GeneralLinearGroup.det_ne_zero, ne_of_gt]
  ac_rfl

/-! ### Smearing -/

end New

end SchurOrthogonality

/-!
## Lipschitz and tail bounds for c_λ

* `New.norm_dsCoeff_sub_le`: the Lipschitz bound for `c_λ` under right translation.
* `New.measure_ball_le_integral_dsCoeff`: since `‖c_λ‖ ≥ 1 / 2` on a small ball about `1`
  (`New.half_le_norm_dsCoeff`), a covering argument bounds the measure of a ball of radius `r` in
  terms of `∫ ‖c_λ‖ ^ 2`, on any group with a homomorphism to `New.USign ε`.
* `New.integral_formalDegree_mul_two_div_norm_pow_le`: the resulting bound for the integral of
  `l.formalDegree * (2 / ‖g‖) ^ c`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.WeylKernel
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Weyl kernel and its Gram matrix: the hook number bound, positivity, Schur's lemma

This file studies the reproducing kernel `K(x, y) = f(yᵀ x)` (`New.weylKernel`), where
`f = New.highestPoly` is the product of leading principal minors. `G = New.weylGram` is the integer
Gram matrix of `K` in the basis `b_i = New.nablaBasis` (products of minors) of the semi-invariants
`New.nablaFamily`. The hook number `New.hookNumber κ N = ⟨f, f⟩ = f(∂) f(0)` is the Fock pairing
of `f` with itself. It is positive and at most `(L ^ L) ^ 3` when the diagrams have at most `L`
boxes in total (`New.hookNumber_pos`, `New.hookNumber_le`). This file also proves that the unitary
group is Zariski dense, and derives Schur's lemma for the Schur matrices.

## Main definitions and results

* `New.toPoly_weylEval`, `New.toPoly_schur`: `New.toPoly`, `ξ ↦ ∑ (G ξ)_i b_i`, sends the vector
  `ev_y = (b_i(y))` (`New.weylEval`) to `K(·, y)`. It turns the Schur matrix of `z` into
  substitution of `zᵀ`, applied after multiplying by the determinant powers `New.detPow` with
  exponents `New.schurDetExp`.
* `New.fillingMatrix_transpose_mul_self`: `G` is the matrix of the form restricted from tensors.
  Hence `G` is symmetric, positive definite, and makes the Schur matrices of `g` and `gᵀ` adjoint
  (`New.weylGram_isSymm`, `New.weylGramOver_posDef`, `New.weylGramOver_mul_schur`).
* `New.mem_range_scalar_of_commute_schur`: a matrix that commutes with `New.schur κ g` for all
  unitary `g` is scalar.

Notions from other files:
* `New.WeylIndexFamily n κ`: families that choose, for each place `τ`, a standard filling with rows
  `n τ`; they index the basis `b_i`.
* `New.schur κ z`: the Schur matrix `S_κ(z)` of matrices `z τ` of size `n' τ × n τ`. Row `i`
  holds the coordinates of `b'_i(z y)` in the products `b_j(y) · ∏_τ det(y_τ)^{d_τ}`, where `b'` is
  the basis for the rows `n'` and `d = New.schurDetExp n n' κ`.

## Relation to the literature

Known; see `Lib.GLn.SchurModule.SchurNorm` and `Lib.GLn.Dual` for sources.
-/

/-!
## Positivity and a bound for the hook number

* `New.hookNumber_pos`, `New.hookNumber_le`: the hook number is positive, and at most
  `(L ^ L) ^ 3` when the diagrams have at most `L` boxes in total.
-/

/-!
## The kernel and the Gram matrix

Linear identities are tested on the vectors `weylEval n κ y` (`New.GL.ext_weylEval`). An array `y`
has rows `(τ, a)` and columns in `ℕ`; `New.diagramWeight` is the partition with `κ τ h` columns of
height `h`.
-/

section Gram

open _root_.MvPolynomial _root_.Module _root_.GRHReadable.New _root_.GRHReadable.New.«GL» _root_.ComplexOrder _root_.Sigma _root_.GRHReadable.Function _root_.Function _root_.Fintype _root_.Equiv _root_.GRHReadable.Finset _root_.Finset _root_.Equiv.Finset _root_.GRHReadable.Matrix _root_.Matrix

variable {Φ : Type}
  {R S : Type _} [CommRing R] [CommRing S] [Fintype Φ] [DecidableEq Φ]
  {n n' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] {κ : Φ → ℕ → ℕ}
  (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) (φ : R →+* S)
  (N : Φ → ℕ) (ι : ∀ τ : Φ, n τ ⊕ Unit ≃ n' τ) (g : ∀ τ : Φ, Matrix (n τ) (n τ) R)
  (ξ η : WeylIndexFamily n κ → R) (s : Φ → R) (y : (Σ τ : Φ, n τ) × ℕ → R)

 namespace New

/-! ### The kernel formula -/

/-! ### The form restricted from tensors -/

/-- The polynomial of a vector is the pairing of its tensor with the tensor of the variables. -/
lemma toPoly_eq_sum_fillingPoly (ξ : WeylIndexFamily n κ → R) :
    toPoly n κ ξ = ∑ T : ColumnFilling n κ, (fillingMatrixOver R n κ *ᵥ ξ) T • fillingPoly R T := by
  rw [← nablaCombination_weylGramOver_mulVec, weylGramOver_eq_transpose_mul, ← mulVec_mulVec,
    nablaCombination_transpose_mulVec]

/-- For a family `g` of square matrices `g τ`, let `G = weylGramOver` be the integer Gram matrix
`New.weylGram` for rows `n` and column counts `κ`, mapped into `R` and indexed by
`WeylIndexFamily n κ`. Let `schur κ g` be the Schur matrix S_κ(g) of `g` acting on the Weyl module.
Then G·S_κ(g) = S_κ(gᵀ)ᵀ·G, so the Schur matrices of `g` and of the transposes `(g τ)ᵀ` are adjoint
for the form with Gram matrix G. -/
lemma weylGramOver_mul_schur :
    weylGramOver * schur κ g = (schur κ fun τ : Φ ↦ (g τ)ᵀ)ᵀ * weylGramOver := by
  -- Adjointness is inherited from the action on tensors.
  let F : Matrix (ColumnFilling n κ) (WeylIndexFamily n κ) R := fillingMatrixOver R n κ
  calc weylGramOver * schur κ g
    _ = Fᵀ * (minorsMatrix κ g * F) := by
      rw [weylGramOver_eq_transpose_mul, Matrix.mul_assoc, fillingMatrixOver_mul_schur]
    _ = (minorsMatrix κ (fun τ : Φ ↦ (g τ)ᵀ) * F)ᵀ * F := by
      rw [minorsMatrix_transpose, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = (schur κ fun τ : Φ ↦ (g τ)ᵀ)ᵀ * weylGramOver := by
      rw [← fillingMatrixOver_mul_schur, transpose_mul, weylGramOver_eq_transpose_mul,
        Matrix.mul_assoc]

/-! ### Schur matrices and substitution -/

end New

end Gram

/-!
## Zariski density of the unitary group and Schur's lemma

`New.weylEval n κ y` is the vector of the values at the array `y` of the basis minor products.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.GramMatrix
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fock pairing, Hermitian norm and Cartan products for the Gram matrix of the Weyl kernel

This file uses the Fock pairing `⟨P, Q⟩ = P(∂) Q (0)` (`New.fockPairing`) and Schur's lemma to show
that the Gram matrix `G = New.weylGram` times the matrix of the Fock pairings of the basis
`b_i = New.nablaBasis` (products of minors) of the semi-invariants `New.nablaFamily` is the hook
number `New.hookNumber κ N = ⟨f, f⟩`, the Fock pairing of `f = New.highestPoly` with itself.
It treats weights with one row at each place. It defines the squared
norm `New.weylNormSq ξ = re (ξ* G ξ)` and builds a tight frame of integral vectors. It shows that
this norm is submultiplicative under Cartan multiplication of polynomials of weights `κ` and `κ'`,
and defines the products of determinants `New.pairedDetProd`.

## Main definitions and results

* `New.weylGram_mul_fockPairing`, `New.fockPairing_toPoly_nablaBasis`: by Schur's lemma, `G` times
  the matrix of the Fock pairings `⟨b_i, b_j⟩` is the hook number `New.hookNumber`.
* `New.GL.comulMatrix`: the matrix `C`, in the bases `New.nablaBasis`, of multiplication of
  polynomials of weights `κ` and `κ'` into those of weight `κ + κ'`;
  `New.GL.vecMul_comulMatrix_eq_iff`: acting on row vectors, `C` multiplies polynomials;
  `New.GL.comulMatrix_mulVec_weylEval`: acting on columns, it sends an evaluation vector to a tensor
  product of two.
* `New.GL.comulMatrix_isometry`, `New.GL.comulMatrix_equivariant`, `New.GL.hasLeftInv_comulMatrix`:
  `C` is an isometry for the Gram matrices, intertwines the Schur matrices, and has a left inverse
  over `ℤ`.

Notions from other files:
* `New.WeylIndexFamily n κ`: families that choose, for each place `τ`, a standard filling with rows
  `n τ`; they index the basis `b_i`.
* `New.schur κ z`: the Schur matrix `S_κ(z)` of matrices `z τ` of size `n' τ × n τ`. Row `i`
  holds the coordinates of `b'_i(z y)` in the products `b_j(y) · ∏_τ det(y_τ)^{d_τ}`, where `b'` is
  the basis for the rows `n'` and `d = New.schurDetExp n n' κ`.
* `New.mem_range_scalar_of_commute_schur` (`Lib.GLn.SchurModule.WeylKernel`): Schur's lemma, a
  matrix that commutes with `New.schur κ g` for all unitary `g` is scalar.

## Relation to the literature

Known; see `Lib.GLn.SchurModule.SchurNorm` and `Lib.GLn.Dual` for sources.
-/

/-!
## The Fock form and the Gram matrix

A vector `ξ` pairs with a polynomial `P = ∑ c_k b_k` in two ways, by `ξ(P) = ∑ ξ_k c_k` and by the
Fock pairing `⟨ξ̂, P⟩` with `ξ̂ = New.toPoly n κ ξ`. By Schur's lemma the two are proportional, and
the factor is the hook number.
-/

/-!
## Weights with one row at each place

If only columns of height one occur, with `κ τ 1` of them at `τ`, the basis polynomials are
monomials in the first columns `z_τ` of variables.
-/

/-!
## The Hermitian norm

* `New.weylNormSq`: the squared norm `re (ξ* G ξ)` of a complex coordinate vector `ξ`.
* `New.GL.weylNormSq_weylEval_permArray`: the evaluation vector `New.weylEval` at the permutation
  array of enumerations of the rows has norm `1`.
* `New.GL.exists_tightFrame`: the hook number times the orthogonal projections of the basis tensors
  to the Weyl module form a tight frame of integral vectors; `New.GL.card_columnFilling_le` bounds
  the number of basis tensors.
-/

namespace New

open _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.ComplexOrder

variable {Φ : Type} {R : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ]
  {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  {κ : Φ → ℕ → ℕ} (ξ : WeylIndexFamily n κ → ℂ)

namespace «GL»

/-- Cauchy–Schwarz for the Hermitian form of a positive definite complex matrix M:
`‖x* M y‖ ^ 2 ≤ re (y* M y) * re (x* M x)`. -/
lemma posDef_cauchy_schwarz {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ} (h_posDef : PosDef M)
    (x y : ι → ℂ) :
    ‖star x ⬝ᵥ M *ᵥ y‖ ^ 2 ≤ (star y ⬝ᵥ M *ᵥ y).re * (star x ⬝ᵥ M *ᵥ x).re := by
  -- the Cauchy–Schwarz inequality of the inner product `⟪u, v⟫ = u* M v` that `M` defines
  let _ : SeminormedAddCommGroup (ι → ℂ) := M.toSeminormedAddCommGroup h_posDef.posSemidef
  let _ : InnerProductSpace ℂ (ι → ℂ) := M.toInnerProductSpace h_posDef.posSemidef
  have h_inner (u v : ι → ℂ) : inner ℂ u v = star u ⬝ᵥ M *ᵥ v := dotProduct_comm _ _
  have h_cs : ‖inner ℂ y x‖ * ‖inner ℂ x y‖ ≤ re (inner ℂ y y) * re (inner ℂ x x) :=
    inner_mul_inner_self_le y x
  rwa [norm_inner_symm y x, ← sq, h_inner, h_inner, h_inner] at h_cs

/-- Over any commutative ring, let f be a Borel semi-invariant of the weight given by κ
(`New.nablaFamily`). Then the hook number times f is `toPoly n κ ζ` for some coordinate vector ζ,
where `New.toPoly` sends ζ to `∑ i, (G ζ) i • b i` (G the Gram matrix, b the basis minor
products). -/
lemma exists_toPoly_eq_hookNumber_smul {f : MatrixPoly (Sigma n) R} (hf : f ∈ nablaFamily R n κ) :
    ∃ ζ : WeylIndexFamily n κ → R, toPoly n κ ζ = hookNumber κ (rankAt n) • f := by
  -- With `c` the coordinates of `f` in `nablaBasis` and `F` the matrix of Fock pairings of
  -- `nablaBasis`, take `ζ = F *ᵥ c`: the Gram matrix times `F` is the hook number times the
  -- identity.
  obtain ⟨c, rfl⟩ : f ∈ (nablaCombination κ).range := range_nablaCombination.ge hf
  let F : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℤ :=
    of fun i j ↦ fockPairing ℤ (nablaBasis ℤ n κ i) (nablaBasis ℤ n κ j)
  refine ⟨F.map (↑) *ᵥ c, ?_⟩
  rw [← nablaCombination_weylGramOver_mulVec, mulVec_mulVec, ← map_mul_intCast,
    weylGram_mul_fockPairing]
  simp [Matrix.map_intCast, ← Int.cast_smul_eq_zsmul R]

end «GL»

end New

/-!
## Cartan multiplication and norms of products

`New.WeylIndexFamily n κ` indexes the basis, and `New.weylEval n κ y` is the vector of values of the
basis at `y`. The tensor product `(p, q) ↦ a p * b q` is written `(vecMulVec b a).vec`, since
`Matrix.vec` swaps the two indices.
-/

/-!
## Products of determinants

* `New.pairedDetProd`: the product of the determinants `det (η τ k * Y τ)`, with one matrix `Y τ`
  for each `τ : Φ`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.LeadingRows
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fillings whose columns begin with the leading rows

At each place `τ` the rows `n τ`, in the order `rowEquivFin`, are `q τ` leading rows followed by as
many later rows as `m τ` has. A filling of the later rows, for the diagram without its first `q τ`
rows, becomes a filling of all rows: the leading rows go on top of each column, and a column of
height `h < q τ` gets the first `h` rows. The hook number of the smaller diagram times the product
of minors of this filling is the polynomial of an integral vector of the Weyl module.

* `New.leadingWedge`: puts the first `q τ` rows on top of a filling of the later rows.
* `New.aeval_fillingPoly_leadingWedge`: where the top blocks of `y` are invertible, its product of
  minors at `y` is a factor independent of the filling times the product of minors of the given
  filling at the Schur complement of `y`.
* `New.leadingWedgeMatrix_mulVec_weylEval`: the induced map on tensors sends the tensor of the
  evaluation vector at an integer array `y` to that at `diag(1, y)`.
* `New.exists_fillingMatrix_mulVec_eq_leadingWedgeMatrix_mulVec`: hence it maps the smaller Weyl
  module into the larger one.
* `New.exists_toPoly_eq_hookNumber_smul_leadingWedge`: the integrality statement.

The integrality statement follows from `New.GL.exists_toPoly_eq_hookNumber_smul` for the smaller
diagram, carried over by the map of tensors above, and the formula for the determinant of a block
matrix by the Schur complement (`Matrix.det_fromBlocks₁₁`).

Notions from other files:
* `rankAt n τ` is the number of rows at `τ`, and `rowEquivFin n τ` numbers them by
  `Fin (rankAt n τ)`.
* `ColumnFilling n κ`: for each of the `κ τ h` columns of height `h < rankAt n τ`, an
  `IncreasingMap (rankAt n τ) h`, that is a strictly increasing sequence of `h` row numbers.
* `fillingPoly ℤ T`: the product of the minors that the columns of the filling `T` cut out of the
  array of variables `X (row, column)`, as an element of `MatrixPoly`.
* `WeylIndexFamily n κ` indexes the standard basis of the Weyl module for the column counts `κ`,
  `toPoly n κ` sends a coordinate vector in this basis to its polynomial, `fillingMatrix n κ`
  embeds this module into the tensors, and `hookNumber` is the Fock pairing of the product of
  leading minors with itself.

## Relation to the literature

Part of a known result, the branching rule from GL(n+1) to GL(n), for any number of removed rows.
-/

noncomputable section

open _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New _root_.GRHReadable.New.«GL»

namespace New

/-! ### Increasing sequences -/

/-- Let `f` be an increasing sequence of `k` of the numbers below `M` (an `IncreasingMap`). The
numbers below `p`, followed by `p + f 0, p + f 1, …`, form an increasing sequence. -/
lemma strictMono_append_natAdd {p M k : ℕ} (f : IncreasingMap M k) :
    StrictMono (Fin.append (Fin.castAdd M) (Fin.natAdd p ∘ f.1)) := by
  intro s t hst
  induction s using Fin.addCases with
  | left a =>
    induction t using Fin.addCases with
    | left b => simpa only [Fin.lt_def, Fin.append_left, Fin.val_castAdd] using hst
    | right b => simpa [Fin.lt_def] using a.isLt.trans_le (Nat.le_add_right p (f.1 b))
  | right a =>
    induction t using Fin.addCases with
    | left b =>
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hst
      omega
    | right b => simpa using f.2 ((Fin.natAdd_lt_natAdd_iff p).1 hst)

/-- In an increasing sequence of numbers below `N` (an `IncreasingMap`), the term of index `a` is at
least `a`. -/
lemma le_val_of_increasingMap {N h : ℕ} (f : IncreasingMap N h) (a : ℕ) (ha : a < h) :
    a ≤ (f.1 ⟨a, ha⟩ : ℕ) := by
  induction a with
  | zero => exact Nat.zero_le _
  | succ a ih => exact (ih (Nat.lt_of_succ_lt ha)).trans_lt (f.2 (Fin.mk_lt_mk.2 a.lt_succ_self))

/-- Let `f` be an increasing sequence of `h` numbers below `N` (an `IncreasingMap`) that takes each
value less than both `p` and `h`. Then each term of index less than `p` is equal to its index. -/
lemma val_eq_of_forall_exists_val_eq {N h p : ℕ} (f : IncreasingMap N h)
    (h_onto : ∀ s : Fin h, (s : ℕ) < p → ∃ t : Fin h, (f.1 t : ℕ) = s)
    (a : ℕ) (ha : a < h) (hap : a < p) : (f.1 ⟨a, ha⟩ : ℕ) = a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    obtain ⟨⟨t, ht⟩, h_val⟩ : ∃ t : Fin h, (f.1 t : ℕ) = a := h_onto ⟨a, ha⟩ hap
    have h_le : t ≤ a := (le_val_of_increasingMap f t ht).trans_eq h_val
    rcases h_le.eq_or_lt with rfl | h_lt
    · exact h_val
    · have h_self : (f.1 ⟨t, ht⟩ : ℕ) = t := ih t h_lt ht (h_lt.trans hap)
      omega

/-! ### Putting the leading rows on top -/

section LeadingRows

variable {Φ : Type} {n m : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, Fintype (m τ)]
  {q : Φ → ℕ} {κ : Φ → ℕ → ℕ}

/-- The column counts after deleting the first `q τ` rows of the diagram with `κ τ h` columns of
height `h` at the place `τ`: the columns of height `h` are the old columns of height `q τ + h`. -/
abbrev flatColumns (q : Φ → ℕ) (κ : Φ → ℕ → ℕ) : Φ → ℕ → ℕ :=
  fun (τ : Φ) (h : ℕ) ↦ κ τ (q τ + h)

/-- A column filling gives for each column an increasing sequence of row numbers. The filling
`leadingWedge h_rank T` of the rows `n τ` puts the first `q τ` of them on top of each column of a
filling `T` of the later rows `m τ`, and fills each column of height `h < q τ` with the first `h`
rows. -/
def leadingWedge (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (T : ColumnFilling m (flatColumns q κ)) : ColumnFilling n κ :=
  fun (τ : Φ) (h : Fin (rankAt n τ)) ↦
    Fin.addCases (motive := fun h : Fin (q τ + rankAt m τ) ↦
        Fin (κ τ h) → IncreasingMap (rankAt n τ) h)
      (fun (h : Fin (q τ)) (_ : Fin (κ τ h)) ↦
        ⟨Fin.castLE ((Fin.castAdd (rankAt m τ) h).cast (h_rank τ)).isLt.le,
          Fin.strictMono_castLE _⟩)
      (fun (k : Fin (rankAt m τ)) (j : Fin (κ τ (q τ + k))) ↦
        ⟨Fin.cast (h_rank τ) ∘
            Fin.append (Fin.castAdd (rankAt m τ)) (Fin.natAdd (q τ) ∘ (T τ k j).1),
          (Fin.cast_strictMono (h_rank τ)).comp (strictMono_append_natAdd (T τ k j))⟩)
      (Fin.cast (h_rank τ).symm h)

/-- Let `T` be a filling of the later rows, where `n τ` has `q τ` rows more than `m τ`. In
`leadingWedge h_rank T`, which puts the first `q τ` rows on top of `T`, a column of height
`h < q τ` is filled with the first `h` rows: its entry of index `s` is `s`. -/
lemma leadingWedge_castAdd (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (T : ColumnFilling m (flatColumns q κ)) (τ : Φ) (h : Fin (q τ)) (j : Fin (κ τ h)) (s : Fin h) :
    ((leadingWedge h_rank T τ (Fin.cast (h_rank τ) (Fin.castAdd (rankAt m τ) h)) j).1 s : ℕ) =
      s := by
  simp [leadingWedge]

/-- Let `T` be a filling of the later rows, where `n τ` has `q τ` rows more than `m τ`. In
`leadingWedge h_rank T`, which puts the first `q τ` rows on top of `T`, a column of height
`q τ + k` consists of those rows followed by the entries of `T`, shifted by `q τ`. -/
lemma leadingWedge_natAdd (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (T : ColumnFilling m (flatColumns q κ)) (τ : Φ) (k : Fin (rankAt m τ))
    (j : Fin (κ τ (q τ + k))) :
    (leadingWedge h_rank T τ (Fin.cast (h_rank τ) (Fin.natAdd (q τ) k)) j).1 =
      Fin.cast (h_rank τ) ∘
        Fin.append (Fin.castAdd (rankAt m τ)) (Fin.natAdd (q τ) ∘ (T τ k j).1) := by
  simp [leadingWedge]

/-- The map `leadingWedge h_rank`, which puts the first `q τ` rows on top of a filling of the later
rows, is injective: the filling is recovered from the later entries of each column. -/
lemma leadingWedge_injective (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ) :
    Function.Injective (leadingWedge (κ := κ) h_rank) := by
  intro T T' hT
  funext τ k j
  refine Subtype.ext (funext fun s : Fin k ↦ ?_)
  have h_rows := congrArg (fun U : ColumnFilling n κ ↦
    (U τ (Fin.cast (h_rank τ) (Fin.natAdd (q τ) k)) j).1 (Fin.natAdd (q τ) s)) hT
  simpa [leadingWedge_natAdd, Fin.ext_iff] using h_rows

/-- A filling `U` is in the range of `leadingWedge h_rank`, which puts the first `q τ` rows on top
of a filling of the later rows, if in every column of `U` the entry of index `a < q τ` is row
`a`. -/
lemma mem_range_leadingWedge (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    {U : ColumnFilling n κ}
    (h_fixed : ∀ (τ : Φ) (h : Fin (rankAt n τ)) (j : Fin (κ τ h)) (a : ℕ) (ha : a < h),
      a < q τ → ((U τ h j).1 ⟨a, ha⟩ : ℕ) = a) :
    U ∈ Set.range (leadingWedge h_rank) := by
  -- In a column of height `q τ + k` take the last `k` entries and subtract `q τ`.
  let column (τ : Φ) (k : Fin (rankAt m τ)) (j : Fin (κ τ (q τ + k))) :
      IncreasingMap (rankAt n τ) (q τ + k) :=
    U τ (Fin.cast (h_rank τ) (Fin.natAdd (q τ) k)) j
  let later (τ : Φ) (k : Fin (rankAt m τ)) (j : Fin (κ τ (q τ + k))) (s : Fin k) :
      Fin (rankAt n τ) := (column τ k j).1 (Fin.natAdd (q τ) s)
  have h_le (τ : Φ) (k : Fin (rankAt m τ)) (j : Fin (κ τ (q τ + k))) (s : Fin k) :
      q τ ≤ (later τ k j s : ℕ) :=
    (Nat.le_add_right (q τ) s).trans
      (le_val_of_increasingMap (column τ k j) (q τ + s) (Fin.natAdd (q τ) s).isLt)
  have h_lt (τ : Φ) (k : Fin (rankAt m τ)) (j : Fin (κ τ (q τ + k))) (s : Fin k) :
      later τ k j s - q τ < rankAt m τ :=
    Nat.sub_lt_left_of_lt_add (h_le τ k j s) ((later τ k j s).isLt.trans_eq (h_rank τ).symm)
  have h_mono (τ : Φ) (k : Fin (rankAt m τ)) (j : Fin (κ τ (q τ + k))) :
      StrictMono fun s : Fin k ↦ (⟨later τ k j s - q τ, h_lt τ k j s⟩ : Fin (rankAt m τ)) :=
    fun s t hst ↦ Nat.sub_lt_sub_right (h_le τ k j s)
      ((column τ k j).2 ((Fin.natAdd_lt_natAdd_iff (q τ)).2 hst))
  let T : ColumnFilling m (flatColumns q κ) := fun τ k j ↦
    ⟨fun s : Fin k ↦ ⟨later τ k j s - q τ, h_lt τ k j s⟩, h_mono τ k j⟩
  refine ⟨T, ?_⟩
  refine funext fun τ ↦ funext fun h ↦ funext fun j ↦ Subtype.ext (funext fun s ↦ Fin.ext ?_)
  obtain ⟨p, rfl⟩ : ∃ p, Fin.cast (h_rank τ) p = h := ⟨Fin.cast (h_rank τ).symm h, rfl⟩
  induction p using Fin.addCases with
  | left h =>
    exact (leadingWedge_castAdd h_rank T τ h j s).trans
      (h_fixed τ _ j s s.isLt (s.isLt.trans h.isLt)).symm
  | right k =>
    rw [leadingWedge_natAdd h_rank T τ k j]
    induction s using Fin.addCases with
    | left a =>
      simp only [Function.comp_apply, Fin.append_left, Fin.val_cast, Fin.val_castAdd]
      exact (h_fixed τ _ j a (Fin.castAdd k a).isLt a.isLt).symm
    | right s => simpa [T] using Nat.add_sub_cancel' (h_le τ k j s)

/-! ### The Schur complement of the top block -/

variable {S : Type} [CommRing S]

/-- The entry of the array `y` in column `t` and in the row of `n τ` whose position, in the order
`rowEquivFin`, is `p`. The first `q τ` positions are the leading rows, the others the later ones. -/
abbrev positionEntry (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, n τ) × ℕ → S) (τ : Φ) (p : Fin (q τ + rankAt m τ)) (t : ℕ) : S :=
  y (⟨τ, (rowEquivFin n τ).symm (Fin.cast (h_rank τ) p)⟩, t)

/-- The square block of the array `y` in the first `q τ` rows and the first `q τ` columns. -/
def topBlock (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ) (y : (Σ τ : Φ, n τ) × ℕ → S)
    (τ : Φ) : Matrix (Fin (q τ)) (Fin (q τ)) S :=
  of fun a b : Fin (q τ) ↦ positionEntry h_rank y τ (Fin.castAdd (rankAt m τ) a) b

/-- Two integral polynomials in the entries of an array (`MatrixPoly`) are equal if, over every
commutative ring, they agree at every array whose top blocks, the squares in the first `q τ` rows
and columns (`topBlock`), are all invertible. -/
lemma eq_of_aeval_eq_of_isUnit_topBlock (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    {P P' : MatrixPoly (Σ τ : Φ, n τ) ℤ}
    (h_agree : ∀ (S : Type) [CommRing S] (y : (Σ τ : Φ, n τ) × ℕ → S),
      (∀ τ : Φ, IsUnit (topBlock h_rank y τ).det) → aeval y P = aeval y P') : P = P' := by
  -- Take for `y` the array of the variables, in the field of rational functions. Its top blocks
  -- are invertible: their determinants are nonzero, as each block specializes to the unit matrix.
  let A : Type := MatrixPoly (Σ τ : Φ, n τ) ℤ
  let φ : A →+* FractionRing A := algebraMap A (FractionRing A)
  have h_inj : Function.Injective φ := IsFractionRing.injective A (FractionRing A)
  have h_generic (τ : Φ) : (topBlock (S := A) h_rank X τ).det ≠ 0 := by
    let unitArray : (Σ τ : Φ, n τ) × ℕ → ℤ := permArray fun σ a ↦ (rowEquivFin n σ a : ℕ)
    have h_one : (eval unitArray).mapMatrix (topBlock (S := A) h_rank X τ) = 1 :=
      Matrix.ext fun a b ↦ by simp [topBlock, unitArray, permArray, one_apply, Fin.val_inj]
    exact ne_zero_of_map (f := eval unitArray) (by simp [RingHom.map_det, h_one])
  have h_unit (τ : Φ) : IsUnit (topBlock h_rank (φ ∘ X) τ).det := by
    change IsUnit (φ.mapMatrix (topBlock h_rank X τ)).det
    rw [← RingHom.map_det, isUnit_iff_ne_zero, map_ne_zero_iff φ h_inj]
    exact h_generic τ
  have h_value : eval₂Hom (Int.castRingHom _) (φ ∘ X) = φ :=
    MvPolynomial.ringHom_ext (by simp) (by simp)
  exact h_inj (by
    simpa only [aeval_def, algebraMap_int_eq, ← coe_eval₂Hom, h_value] using
      h_agree _ (φ ∘ X) h_unit)


/-- The Schur complement of the top block: with `y = (A, B; C, D)` and `A` the top block, the array
`D - C A⁻¹ B` of the later rows and columns. The inverse is the adjugate one (`Matrix.inv`), so
this is the true Schur complement only where `A` is invertible. -/
def schurComplementArray (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, n τ) × ℕ → S) : (Σ τ : Φ, m τ) × ℕ → S :=
  fun (⟨τ, i⟩, t) ↦
    let row : Fin (q τ + rankAt m τ) := Fin.natAdd (q τ) (rowEquivFin m τ i)
    positionEntry h_rank y τ row (q τ + t) -
      (fun a : Fin (q τ) ↦ positionEntry h_rank y τ row a) ⬝ᵥ (topBlock h_rank y τ)⁻¹ *ᵥ
        fun b : Fin (q τ) ↦ positionEntry h_rank y τ (Fin.castAdd (rankAt m τ) b) (q τ + t)

/-- At the place `τ` the rows are read in the order `rowEquivFin` through `positionEntry`, and the
top block is the one in the first `q τ` rows and columns. If this block of `y` is invertible, the
minor on the first `q τ` rows, the later rows `I` and the first `q τ + k` columns is its determinant
times the minor of the Schur complement (`schurComplementArray`) on the rows `I` and the first `k`
columns. -/
lemma det_positionEntry_append (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, n τ) × ℕ → S) {τ : Φ} (hy : IsUnit (topBlock h_rank y τ).det) {k : ℕ}
    (I : Fin k → Fin (rankAt m τ)) :
    (of fun s t : Fin (q τ + k) ↦ positionEntry h_rank y τ
        (Fin.append (Fin.castAdd (rankAt m τ)) (Fin.natAdd (q τ) ∘ I) s) t).det =
      (topBlock h_rank y τ).det * (of fun s t : Fin k ↦
        schurComplementArray h_rank y (⟨τ, (rowEquivFin m τ).symm (I s)⟩, t)).det := by
  -- Split the matrix into blocks and apply the determinant formula for the Schur complement.
  let B : Matrix (Fin (q τ)) (Fin k) S :=
    of fun a t ↦ positionEntry h_rank y τ (Fin.castAdd (rankAt m τ) a) (q τ + t)
  let C : Matrix (Fin k) (Fin (q τ)) S :=
    of fun s b ↦ positionEntry h_rank y τ (Fin.natAdd (q τ) (I s)) b
  let D : Matrix (Fin k) (Fin k) S :=
    of fun s t ↦ positionEntry h_rank y τ (Fin.natAdd (q τ) (I s)) (q τ + t)
  have h_blocks : (of fun s t : Fin (q τ + k) ↦ positionEntry h_rank y τ
      (Fin.append (Fin.castAdd (rankAt m τ)) (Fin.natAdd (q τ) ∘ I) s) t).submatrix
        finSumFinEquiv finSumFinEquiv = fromBlocks (topBlock h_rank y τ) B C D := by
    ext (a | s) (b | t) <;> simp [B, C, D, topBlock]
  have h_complement : D - C * (topBlock h_rank y τ)⁻¹ * B = of fun s t : Fin k ↦
      schurComplementArray h_rank y (⟨τ, (rowEquivFin m τ).symm (I s)⟩, t) :=
    Matrix.ext fun s t ↦ by
      simp [schurComplementArray, B, C, D, Matrix.mul_assoc, mul_apply, mulVec, dotProduct]
  let _ : Invertible (topBlock h_rank y τ) := invertibleOfIsUnitDet _ hy
  rw [← det_submatrix_equiv_self finSumFinEquiv, h_blocks, det_fromBlocks₁₁, invOf_eq_nonsing_inv,
    h_complement]

/-- The array `diag(1, y)`: an array `y` of the later rows, moved to the later columns and completed
by the unit matrix in the first `q τ` rows and columns. -/
def blockArray (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ) (y : (Σ τ : Φ, m τ) × ℕ → S) :
    (Σ τ : Φ, n τ) × ℕ → S :=
  fun (⟨τ, x⟩, t) ↦
    Fin.addCases (fun a : Fin (q τ) ↦ if t = a then 1 else 0)
      (fun i : Fin (rankAt m τ) ↦
        if q τ ≤ t then y (⟨τ, (rowEquivFin m τ).symm i⟩, t - q τ) else 0)
      (Fin.cast (h_rank τ).symm (rowEquivFin n τ x))

/-- The product of the leading `h × h` minors of `y` over the columns of height `h < q τ`, times the
determinant of the top block for each column of height `h` with `q τ ≤ h < rankAt n τ`. -/
def leadingFactor [Fintype Φ] (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, n τ) × ℕ → S) (κ : Φ → ℕ → ℕ) : S :=
  ∏ τ : Φ, (∏ h : Fin (q τ), (of fun s t : Fin h ↦ positionEntry h_rank y τ
      (Fin.castAdd (rankAt m τ) (Fin.castLE h.is_le' s)) t).det ^ κ τ h) *
    ∏ k : Fin (rankAt m τ), (topBlock h_rank y τ).det ^ κ τ (q τ + k)

/-- Let `leadingWedge h_rank T` be the filling that begins each column of height `h` with the first
`min h (q τ)` rows and goes on as the filling `T` of the later rows `m τ`, whose column counts
`flatColumns q κ` are those of the diagram without its first `q τ` rows. At an array `y` with
invertible top blocks, its product of minors `fillingPoly` is the product of minors of `T` at the
Schur complement of the top blocks times `leadingFactor h_rank y κ`, a product of leading minors and
top determinants which does not depend on `T`. -/
lemma aeval_fillingPoly_leadingWedge [Fintype Φ]
    (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, n τ) × ℕ → S) (hy : ∀ τ : Φ, IsUnit (topBlock h_rank y τ).det)
    (T : ColumnFilling m (flatColumns q κ)) :
    aeval y (fillingPoly ℤ (leadingWedge h_rank T)) =
      leadingFactor h_rank y κ * aeval (schurComplementArray h_rank y) (fillingPoly ℤ T) := by
  -- A column of height below `q τ` gives a leading minor.
  have h_short (τ : Φ) (h : Fin (q τ)) (j : Fin (κ τ h)) :
      aeval y (minor ℤ (Sigma.mk τ ∘ fillingRows (leadingWedge h_rank T) τ
          (Fin.cast (h_rank τ) (Fin.castAdd (rankAt m τ) h)) j)) =
        (of fun s t : Fin h ↦ positionEntry h_rank y τ
          (Fin.castAdd (rankAt m τ) (Fin.castLE h.is_le' s)) t).det := by
    have h_row (s : Fin h) :
        (leadingWedge h_rank T τ (Fin.cast (h_rank τ) (Fin.castAdd (rankAt m τ) h)) j).1 s =
          Fin.cast (h_rank τ) (Fin.castAdd (rankAt m τ) (Fin.castLE h.is_le' s)) :=
      Fin.ext (leadingWedge_castAdd h_rank T τ h j s)
    simp [minor, AlgHom.map_det, fillingRows, h_row, Matrix.map]
  -- Any other column gives the determinant of the top block times a minor of the complement.
  have h_tall (τ : Φ) (k : Fin (rankAt m τ)) (j : Fin (κ τ (q τ + k))) :
      aeval y (minor ℤ (Sigma.mk τ ∘ fillingRows (leadingWedge h_rank T) τ
          (Fin.cast (h_rank τ) (Fin.natAdd (q τ) k)) j)) =
        (topBlock h_rank y τ).det *
          aeval (schurComplementArray h_rank y) (minor ℤ (Sigma.mk τ ∘ fillingRows T τ k j)) := by
    simpa [minor, AlgHom.map_det, fillingRows, Matrix.map, leadingWedge_natAdd] using
      det_positionEntry_append h_rank y (hy τ) (T τ k j).1
  simp only [fillingPoly, tableauPoly, leadingFactor, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  -- Split the heights of the columns into those below `q τ` and the others.
  rw [← Function.Bijective.prod_comp (e := Fin.cast (h_rank τ)) (finCongr (h_rank τ)).bijective,
    Fin.prod_univ_add, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · simp [h_short]
  · simp [h_tall, Finset.prod_mul_distrib]

end LeadingRows

/-! ### The tensor of `diag(1, y)` -/

variable {Φ : Type} {n m : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, Fintype (m τ)]
  {q : Φ → ℕ} {κ : Φ → ℕ → ℕ} [Fintype Φ]

/-- The product of minors `fillingPoly` of `leadingWedge h_rank T` (the first `q τ` rows on top of
the columns of a filling `T` of the later rows `m τ`, whose column counts `flatColumns q κ` are
those of `κ` without the first `q τ` rows), evaluated at the block array `diag(1, y)`, is the
product of minors of `T` at `y`. -/
lemma aeval_fillingPoly_blockArray (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, m τ) × ℕ → ℤ) (T : ColumnFilling m (flatColumns q κ)) :
    aeval (blockArray h_rank y) (fillingPoly ℤ (leadingWedge h_rank T)) =
      aeval y (fillingPoly ℤ T) := by
  have h_top (τ : Φ) : topBlock h_rank (blockArray h_rank y) τ = 1 :=
    Matrix.ext fun a b ↦ by simp [topBlock, blockArray, one_apply, Fin.val_inj, eq_comm]
  have h_corner (τ : Φ) (h : Fin (q τ)) : (of fun s t : Fin h ↦ positionEntry h_rank
      (blockArray h_rank y) τ (Fin.castAdd (rankAt m τ) (Fin.castLE h.is_le' s)) t) = 1 :=
    Matrix.ext fun s t ↦ by simp [blockArray, one_apply, Fin.val_inj, eq_comm]
  have h_complement : schurComplementArray h_rank (blockArray h_rank y) = y := funext fun _ ↦ by
    simp [schurComplementArray, blockArray, dotProduct, Fin.is_lt, not_le.2]
  rw [aeval_fillingPoly_leadingWedge h_rank _ fun τ ↦ by simp [h_top], h_complement]
  simp [leadingFactor, h_top, h_corner]

/-- Let `U` be a filling of all rows `n τ`, by their positions. If its product of minors
`fillingPoly` does not vanish at the block array `diag(1, y)`, whose unit block has size `q τ`, then
the column `j` of height `h` of `U` at `τ` holds each row `s < q τ` with `s < h`. -/
lemma exists_row_eq_of_aeval_blockArray_ne_zero (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    {y : (Σ τ : Φ, m τ) × ℕ → ℤ} {U : ColumnFilling n κ}
    (h_ne : aeval (blockArray h_rank y) (fillingPoly ℤ U) ≠ 0) (τ : Φ)
    (h : Fin (rankAt n τ)) (j : Fin (κ τ h)) (s : Fin h) (hs : (s : ℕ) < q τ) :
    ∃ t : Fin h, ((U τ h j).1 t : ℕ) = s := by
  -- At `τ`, column `s` of `diag(1, y)` vanishes outside row `s`, so a minor without it is zero.
  by_contra! h_miss
  have h_zero (p : Fin (q τ + rankAt m τ)) (hp : (p : ℕ) ≠ s) :
      positionEntry h_rank (blockArray h_rank y) τ p s = 0 := by
    induction p using Fin.addCases with
    | left a => simpa [blockArray] using hp.symm
    | right i => simp [blockArray, hs.not_ge]
  have h_minor : aeval (blockArray h_rank y) (minor ℤ (Sigma.mk τ ∘ fillingRows U τ h j)) = 0 := by
    rw [minor, AlgHom.map_det]
    refine det_eq_zero_of_column_eq_zero s fun t ↦ ?_
    simpa [fillingRows, positionEntry] using
      h_zero (Fin.cast (h_rank τ).symm ((U τ h j).1 t)) (h_miss t)
  apply h_ne
  simp only [fillingPoly, tableauPoly, map_prod, Finset.prod_eq_zero_iff]
  exact ⟨τ, by simp, h, by simp, j, by simp, h_minor⟩

/-- A filling `U` of all rows `n τ` whose product of minors `fillingPoly` does not vanish at the
block array `diag(1, y)` is `leadingWedge h_rank T` for a filling `T` of the later rows `m τ`: in
each column of height `h` at `τ` it begins with the first `min h (q τ)` rows. -/
lemma mem_range_leadingWedge_of_aeval_blockArray_ne_zero
    (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ) {y : (Σ τ : Φ, m τ) × ℕ → ℤ}
    {U : ColumnFilling n κ} (h_ne : aeval (blockArray h_rank y) (fillingPoly ℤ U) ≠ 0) :
    U ∈ Set.range (leadingWedge h_rank) :=
  mem_range_leadingWedge h_rank fun τ h j ↦ val_eq_of_forall_exists_val_eq (U τ h j)
    (exists_row_eq_of_aeval_blockArray_ne_zero h_rank h_ne τ h j)

variable (κ) in
/-- The matrix of the map on tensors that sends the basis tensor of a filling `T` of the later rows
to the basis tensor of `leadingWedge h_rank T`. -/
def leadingWedgeMatrix (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ) :
    Matrix (ColumnFilling n κ) (ColumnFilling m (flatColumns q κ)) ℤ :=
  of fun (U : ColumnFilling n κ) (T : ColumnFilling m (flatColumns q κ)) ↦
    if leadingWedge h_rank T = U then 1 else 0

/-- For an integral tensor `x` indexed by the fillings of the later rows `m τ`, pairing its image
under `leadingWedgeMatrix` with the products of minors `fillingPoly` is the same as pairing `x` with
the products of minors of the fillings `leadingWedge h_rank T`, which have the first `q τ` rows on
top of the columns of `T`. -/
lemma sum_leadingWedgeMatrix_mulVec_smul [DecidableEq Φ]
    (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (x : ColumnFilling m (flatColumns q κ) → ℤ) :
    ∑ U : ColumnFilling n κ, (leadingWedgeMatrix κ h_rank *ᵥ x) U • fillingPoly ℤ U =
      ∑ T : ColumnFilling m (flatColumns q κ), x T • fillingPoly ℤ (leadingWedge h_rank T) := by
  simp only [mulVec, dotProduct, leadingWedgeMatrix, of_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp [ite_smul]

variable [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (m τ)]

/-- Over the integers, the image under `fillingMatrix n κ` of the evaluation vector `weylEval n κ y`
at an integer array `y` (a vector indexed by `WeylIndexFamily n κ`) has as coordinates the products
of minors `fillingPoly` of the fillings, evaluated at `y`. -/
lemma fillingMatrix_mulVec_weylEval_int (y : (Σ τ : Φ, n τ) × ℕ → ℤ) :
    fillingMatrix n κ *ᵥ weylEval n κ y =
      fun T : ColumnFilling n κ ↦ aeval y (fillingPoly ℤ T) :=
  funext fun T ↦ by rw [← fillingMatrixOver_int, fillingMatrixOver_mulVec_weylEval, aeval_eq_eval]

/-- Here `fillingMatrix` embeds the Weyl module into tensors, with basis the fillings, and
`weylEval` is its vector of evaluations at an integer array. Putting the first `q τ` rows on top of
the fillings of the rows `m τ` (the map `leadingWedgeMatrix`) sends the tensor of the evaluation
vector at `y`, for the column counts `flatColumns q κ` of the diagram without its first `q τ` rows,
to the tensor of the evaluation vector at `diag(1, y)` for the column counts `κ`. -/
lemma leadingWedgeMatrix_mulVec_weylEval (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, m τ) × ℕ → ℤ) :
    leadingWedgeMatrix κ h_rank *ᵥ
        fillingMatrix m (flatColumns q κ) *ᵥ weylEval m (flatColumns q κ) y =
      fillingMatrix n κ *ᵥ weylEval n κ (blockArray h_rank y) := by
  rw [fillingMatrix_mulVec_weylEval_int, fillingMatrix_mulVec_weylEval_int]
  funext U
  simp only [mulVec, dotProduct, leadingWedgeMatrix, of_apply, ite_mul, one_mul, zero_mul]
  -- In row `U` only the filling `T` with `leadingWedge h_rank T = U` counts, if there is one.
  by_cases hU : U ∈ Set.range (leadingWedge h_rank)
  · obtain ⟨T, rfl⟩ := hU
    simp [(leadingWedge_injective h_rank).eq_iff, aeval_fillingPoly_blockArray]
  · rw [show aeval (blockArray h_rank y) (fillingPoly ℤ U) = 0 from
      by_contra fun h_ne ↦ hU (mem_range_leadingWedge_of_aeval_blockArray_ne_zero h_rank h_ne)]
    exact Finset.sum_eq_zero fun T _ ↦ ite_eq_right fun h_eq ↦ hU ⟨T, h_eq⟩

/-- Let `fillingMatrix` be the embedding of the integral Weyl module into tensors. The map
`leadingWedgeMatrix`, which puts the first `q τ` rows on top of the fillings of the later rows
`m τ`, maps the Weyl module for the column counts `flatColumns q κ` (the diagram without its first
`q τ` rows) into that for `κ`: the image of the tensor of every `ζ` is the tensor of some `η`. -/
lemma exists_fillingMatrix_mulVec_eq_leadingWedgeMatrix_mulVec
    (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
      (ζ : WeylIndexFamily m (flatColumns q κ) → ℤ) :
    ∃ η : WeylIndexFamily n κ → ℤ, fillingMatrix n κ *ᵥ η =
      leadingWedgeMatrix κ h_rank *ᵥ fillingMatrix m (flatColumns q κ) *ᵥ ζ := by
  -- With `Q` a left inverse of `F = fillingMatrix n κ`, the map `F Q` fixes the range of `F`. The
  -- images of the evaluation vectors lie in this range, and linear maps that agree on evaluation
  -- vectors are equal.
  obtain ⟨Q, hQ⟩ := exists_fillingMatrix_leftInverse (n := n) (κ := κ)
  let W : Matrix (ColumnFilling n κ) (WeylIndexFamily m (flatColumns q κ)) ℤ :=
    leadingWedgeMatrix κ h_rank * fillingMatrix m (flatColumns q κ)
  have h_agree (y : (Σ τ : Φ, m τ) × ℕ → ℤ) :
      (fillingMatrix n κ * (Q * W)) *ᵥ weylEval m (flatColumns q κ) y =
        W *ᵥ weylEval m (flatColumns q κ) y := by
    simp [W, ← mulVec_mulVec, leadingWedgeMatrix_mulVec_weylEval, mulVec_mulVec _ Q, hQ]
  have h_fix : fillingMatrix n κ * (Q * W) = W := toLin'.injective
    (ext_weylEval (d := 0) (s := Set.univ) (fun y _ _ ↦ h_agree y) Set.infinite_univ)
  exact ⟨(Q * W) *ᵥ ζ, by rw [mulVec_mulVec, h_fix, mulVec_mulVec]⟩

/-- Let `T₀` be a filling of the later rows `m τ` for the column counts `flatColumns q κ`, that is,
for the diagram without its first `q τ` rows, and let `leadingWedge h_rank T₀` be the filling of all
rows `n τ` that begins each column of height `h` with the first `min h (q τ)` rows and goes on as
`T₀`. Then the product of minors `fillingPoly` of this filling, times the hook number of the smaller
diagram (`hookNumber`, the Fock pairing of its product of leading minors with itself), is the
polynomial `toPoly` of an integral coordinate vector of the Weyl module for `κ`. -/
theorem exists_toPoly_eq_hookNumber_smul_leadingWedge
    (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ) (T₀ : ColumnFilling m (flatColumns q κ)) :
    ∃ η : WeylIndexFamily n κ → ℤ, toPoly n κ η =
      hookNumber (flatColumns q κ) (rankAt m) • fillingPoly ℤ (leadingWedge h_rank T₀) := by
  -- Take such a vector `ζ` for the smaller diagram, and let `η` be its image. At an array with
  -- invertible top blocks the claim is the identity for `ζ` at the Schur complement, times
  -- `leadingFactor`.
  obtain ⟨ζ, hζ⟩ : ∃ ζ : WeylIndexFamily m (flatColumns q κ) → ℤ, toPoly m (flatColumns q κ) ζ =
      hookNumber (flatColumns q κ) (rankAt m) • fillingPoly ℤ T₀ :=
    exists_toPoly_eq_hookNumber_smul (prod_tableauPoly_mem_nabla (T := fillingRows T₀))
  obtain ⟨η, hη⟩ := exists_fillingMatrix_mulVec_eq_leadingWedgeMatrix_mulVec h_rank ζ
  let x : ColumnFilling m (flatColumns q κ) → ℤ := fillingMatrix m (flatColumns q κ) *ᵥ ζ
  rw [toPoly_eq_sum_fillingPoly, fillingMatrixOver_int] at hζ
  refine ⟨η, ?_⟩
  rw [toPoly_eq_sum_fillingPoly, fillingMatrixOver_int, hη, sum_leadingWedgeMatrix_mulVec_smul]
  refine eq_of_aeval_eq_of_isUnit_topBlock h_rank fun (S : Type) _ y hy ↦ ?_
  let y' : (Σ τ : Φ, m τ) × ℕ → S := schurComplementArray h_rank y
  calc aeval y (∑ T, x T • fillingPoly ℤ (leadingWedge h_rank T))
    _ = leadingFactor h_rank y κ * aeval y' (∑ T, x T • fillingPoly ℤ T) := by
      simp [aeval_fillingPoly_leadingWedge h_rank y hy, Finset.mul_sum, mul_left_comm, y']
    _ = aeval y (hookNumber (flatColumns q κ) (rankAt m) •
          fillingPoly ℤ (leadingWedge h_rank T₀)) := by
      rw [hζ, map_zsmul, map_zsmul, aeval_fillingPoly_leadingWedge h_rank y hy, mul_smul_comm]

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.Branching.NormBound
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Branching from GL(n+1) to GL(n) × GL(1): the branching vector and the norm bound

This file treats the branching from `GL(n + 1)` to `GL(n) × GL(1)` for the representations of
`∏ τ, GL (N τ)`. The rows `N τ` are the rows `n τ` together with one new row, given by `ι τ`. A
weight `κ` is given by the numbers `κ τ h` of columns of height `h` at the place `τ`. This file
defines the branching vector and writes products of kernels as the minors of one filling. It
proves the norm bound for an equivariant matrix through the transposed contraction
`New.GL.extendedTensor`.

## Main definitions and results

* `New.GL.branchVector`: the product of the leading minors to the powers `γ`, with the new row
  first, so that every column of positive height contains it, and to the powers `κ`, with the new
  row last, so that no column contains it.
* `New.GL.weylNormSq_mulVec_le_of_equivariant`: the norm bound for an equivariant matrix whose
  transpose sends the extremal vector to a multiple of the branching vector.

Notions from other files:
* `New.MatrixPoly`: Polynomials over `R` in an array of variables `X (a, i)`, with rows `a : m` and
  columns `i : ℕ`.
* `New.rankAt`: The number of elements of the finite row type n_τ at the place τ;
  `New.GL.rowEquivFin n τ : n τ ≃ Fin (rankAt n τ)` is the fixed numbering of these rows, and a
  row's position is its number.
* `New.permArray`: For maps e_τ from rows to natural numbers, the array over R whose entry at row
  (τ,a), column i is 1 if e_τ(a)=i and 0 otherwise.
* `New.toPoly`: The linear map from coordinate vectors ξ to polynomials, ξ ↦ Σ_i (Gξ)_i b_i, with G
  the Gram matrix `New.weylGram` (`New.weylGramOver` is its image over another ring) and b_i the
  basis `New.nablaBasis` of products of minors; `New.GL.nablaCombination` is ξ ↦ Σ_i ξ_i b_i.
* `New.weylEval`: For an array y, the evaluation vector `ev_y` with entries b_i(y); its polynomial
  under `New.toPoly` is `New.weylKernel n κ y`.

## Relation to the literature

Known; see `Lib.GLn.Branching.IntegralMap` for sources.
-/

noncomputable section

/-!
## The branching vector and integrality of products of minors

A weight `κ` is given by the numbers `κ τ h` of columns of height `h` at the place `τ`.
`New.weylKernel n κ (permArray e)` is the product over `h < rankAt n τ` of the minors on the first
`h` rows in the order `e` and the first `h` columns, to the powers `κ τ h`; `New.rowSubst z f` is
`y ↦ f (z y)`; `New.toPoly n κ` sends a coordinate vector `ξ` to `∑ i, (G ξ) i • b i`, with `G` the
Gram matrix and `b` the basis of minor products.
-/

section BranchingVector

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix

namespace New.GL

variable {Φ : Type} (R : Type) [CommRing R] [Fintype Φ] {n N : Φ → Type}
  [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (N τ)]
  (ι : ∀ τ : Φ, n τ ⊕ Unit ≃ N τ) {κ₀ γ κ' : Φ → ℕ → ℕ}

open scoped _root_.Classical in
/-- The numbering of the rows `N τ` by `0, …, rankAt N τ - 1` that gives the added row the number
`i τ` and keeps the rows of `n τ` in their fixed order. -/
def newRowOrder (i : ∀ τ : Φ, Fin (rankAt n τ + 1)) (τ : Φ) : N τ ≃ Fin (rankAt N τ) :=
  -- Insert the new row at position `i τ` into the fixed numbering `rowEquivFin n τ`, then invert.
  finCongr (rankAt_eq_succ ι τ)
    |>.trans (finSuccEquiv' (i τ))
    |>.trans (rowEquivFin n τ).symm.optionCongr
    |>.trans (Equiv.optionEquivSumPUnit (n τ))
    |>.trans (ι τ)
    |>.symm

/-- The product over `τ` and `h < rankAt N τ` of the leading `h × h` minors to the power `γ τ h`
with the added row first, and to the power `κ τ h` with it last. -/
def branchVector (γ κ : Φ → ℕ → ℕ) : MatrixPoly ((τ : Φ) × N τ) R :=
  weylKernel N γ (permArray fun (τ : Φ) (i : N τ) ↦ (newRowOrder ι 0 τ i : ℕ)) *
    weylKernel (R := R) N κ (permArray fun (τ : Φ) (i : N τ) ↦ (newRowOrder ι ⊤ τ i : ℕ))

/-- Multiplying the new row by `s τ` (substituting the matrix `blockScalar ι 1 s`, that is
`diag(1, s τ)` at each `τ`) multiplies `branchVector R ι γ κ'` by the product over `τ` of `s τ` to
the power `diagramWeight (rankAt N) γ (τ, 0)`, the number of columns of `γ` of height
`1, …, rankAt n τ`. -/
lemma rowSubst_branchVector (s : Φ → R) :
    rowSubst (blockScalar ι 1 s) (branchVector R ι γ κ') =
      (∏ τ : Φ, s τ ^ diagramWeight (rankAt N) γ (τ, 0)) • branchVector R ι γ κ' := by
  classical
  -- `blockScalar ι 1 s` is diagonal, so it multiplies each kernel by a power of `s`. The new row is
  -- first in the order for `γ`, so it lies in all columns of positive height; it is last in the
  -- order for `κ'`, so it lies in none.
  have h_triangular (e : ∀ τ : Φ, N τ ≃ Fin (rankAt N τ)) (τ : Φ) :
      (blockScalar (R := R) ι 1 s τ)ᵀ.BlockTriangular (e τ) := by
    have h_diagonal : blockScalar (R := R) ι 1 s τ =
        diagonal (Sum.elim (fun _ : n τ ↦ (1 : R)) (fun _ : Unit ↦ s τ) ∘ (ι τ).symm) := by
      rw [blockScalar, Pi.one_apply, ← diagonal_one, fromBlocks_diagonal, reindex_apply,
        submatrix_diagonal_equiv]
    rw [h_diagonal, diagonal_transpose]
    exact blockTriangular_diagonal _
  rw [branchVector, map_mul, rowSubst_weylKernel_permArray _ _ (h_triangular _),
    rowSubst_weylKernel_permArray _ _ (h_triangular _)]
  simp [newRowOrder, blockScalar, rankAt_eq_succ ι, reindex_equiv (ι _), diagramWeight_apply,
    Nat.Ioo_eq_range']

/-! ### The product of the two kernels as the minors of one filling -/

variable {R} {κ : Φ → ℕ → ℕ}

/-- For numberings `e τ` of the rows, the kernel at the array `permArray e` is the product over `τ`
and `h` of the minor on the first `h` rows in the order `e τ`, to the power `κ τ h`. -/
lemma weylKernel_permArray_eq_prod_minor (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) :
    weylKernel n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) =
      ∏ τ : Φ, ∏ h : Fin (rankAt n τ),
        minor R (Sigma.mk τ ∘ (e τ).symm ∘ Fin.castLE h.is_le') ^ κ τ h := by
  classical
  have h_entry (τ : Φ) (h : Fin (rankAt n τ)) (s t : Fin h) :
      ∑ a : n τ, permArray (R := R) (fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) (⟨τ, a⟩, s) •
          MvPolynomial.X (R := R) ((⟨τ, a⟩ : Σ τ : Φ, n τ), (t : ℕ)) =
        MvPolynomial.X (⟨τ, (e τ).symm (Fin.castLE h.is_le' s)⟩, (t : ℕ)) := by
    have h_iff (a : n τ) : (e τ a : ℕ) = s ↔ a = (e τ).symm (Fin.castLE h.is_le' s) := by
      simp [Equiv.eq_symm_apply, Fin.ext_iff]
    simp [permArray, h_iff, ite_smul]
  simp only [weylKernel, rowSubst_highestPoly, prod_range, h_entry, minor, Function.comp_apply]

omit [Fintype Φ] in
/-- Substituting the permutation matrices of `σ` carries the minor on given rows to the minor on
their images under `σ τ`. -/
lemma rowSubst_permMatrix_minor (σ : ∀ τ : Φ, Equiv.Perm (n τ)) {τ : Φ} {h : ℕ}
    (rows : Fin h → n τ) :
    rowSubst (fun τ : Φ ↦ (σ τ).permMatrix R) (minor R (Sigma.mk τ ∘ rows)) =
      minor R (Sigma.mk τ ∘ σ τ ∘ rows) := by
  rw [minor, minor, AlgHom.map_det]
  refine congrArg det (Matrix.ext fun s t ↦ ?_)
  simp [rowSubst, PEquiv.toMatrix_apply, ite_smul]

/-- The cyclic permutation of `Fin N` that moves `p` to the front and each position below `p` to the
next one; it is the identity if `N ≤ p`. -/
def frontPermutation (N p : ℕ) : Equiv.Perm (Fin N) :=
  if hp : p < N then Fin.cycleRange ⟨p, hp⟩ else 1

/-- For `p < N` the permutation sends a position below `p` to the next one and `p` to `0`, and it
fixes the later positions. -/
lemma frontPermutation_val {N p : ℕ} (hp : p < N) (i : Fin N) :
    (frontPermutation N p i : ℕ) =
      if (i : ℕ) < p then (i : ℕ) + 1 else if (i : ℕ) = p then 0 else (i : ℕ) := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
  rw [frontPermutation, dite_eq_left hp]
  split_ifs with h_lt h_eq
  · exact Fin.coe_cycleRange_of_lt h_lt
  · rw [Fin.cycleRange_of_eq (show i = ⟨p, hp⟩ from Fin.ext h_eq), Fin.val_zero]
  · rw [Fin.cycleRange_of_gt (show ⟨p, hp⟩ < i by grind)]

/-- The rotation of `Fin N` sends each position other than the last to the next one. -/
lemma finRotate_val {N : ℕ} (i : Fin N) (hi : (i : ℕ) + 1 < N) :
    (finRotate N i : ℕ) = i + 1 := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
  exact coe_finRotate_of_ne_last fun h_last ↦ by simp [h_last] at hi

variable (n) in
/-- The renaming of the rows `n τ` that moves the row at position `p τ` to the front and each
earlier row to the next position. -/
def frontRenaming (p : Φ → ℕ) (τ : Φ) : Equiv.Perm (n τ) :=
  (rowEquivFin n τ).symm.permCongr (frontPermutation (rankAt n τ) (p τ))

/-- The rows of column `j` among the columns of height `h`, when the first `k` of these columns hold
the rows at the positions `0, …, h - 1` and the others those at the positions `1, …, h`. -/
def extremalRows {τ : Φ} (k : ℕ) (h : Fin (rankAt n τ)) (j : ℕ) : Fin h → n τ :=
  if j < k then (rowEquivFin n τ).symm ∘ Fin.castLE h.is_le'
  else (rowEquivFin n τ).symm ∘ finRotate (rankAt n τ) ∘ Fin.castLE h.is_le'

/-- Let `κ₀ τ h = κ' τ h + γ τ h` for `0 < h < rankAt n τ`. The product of the kernel of `γ` at the
row order shifted by one and the kernel of `κ'` at the row order `rowEquivFin` is the product, over
the columns of `κ₀`, of the minors on the rows `extremalRows (κ' τ h) h j`. -/
lemma weylKernel_mul_weylKernel_eq_prod_minor
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = (κ' + γ) τ h) :
    weylKernel n γ (permArray fun (τ : Φ) (a : n τ) ↦
          ((finRotate (rankAt n τ)).symm (rowEquivFin n τ a) : ℕ)) *
        weylKernel n κ' (permArray fun (τ : Φ) (a : n τ) ↦ (rowEquivFin n τ a : ℕ)) =
      ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ₀ τ h),
        minor R (Sigma.mk τ ∘ extremalRows (κ' τ h) h j) := by
  -- Both sides are products over `τ` and `h`. For a height `h > 0` the first `κ' τ h` columns
  -- give the minor in the order `rowEquivFin`, and the other `γ τ h` the minor in the shifted
  -- order.
  have h_shift : weylKernel n γ (permArray fun (τ : Φ) (a : n τ) ↦
        ((finRotate (rankAt n τ)).symm (rowEquivFin n τ a) : ℕ)) =
      ∏ τ : Φ, ∏ h : Fin (rankAt n τ), minor R (Sigma.mk τ ∘ (rowEquivFin n τ).symm ∘
        finRotate (rankAt n τ) ∘ Fin.castLE h.is_le') ^ γ τ h :=
    weylKernel_permArray_eq_prod_minor fun τ ↦ (rowEquivFin n τ).trans (finRotate _).symm
  simp only [weylKernel_permArray_eq_prod_minor (rowEquivFin n), h_shift, ← prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ Finset.prod_congr rfl fun h _ ↦ ?_
  obtain h_zero | h_pos : (h : ℕ) = 0 ∨ 0 < (h : ℕ) := Nat.eq_zero_or_pos h
  · have h_empty : IsEmpty (Fin h) := ⟨fun s ↦ s.pos.ne' h_zero⟩
    simp [minor]
  have h_split : κ₀ τ h = κ' τ h + γ τ h := hκ₀ τ h (mem_Ioo.mpr ⟨h_pos, h.isLt⟩)
  rw [h_split, Fin.prod_univ_add, mul_comm]
  simp [extremalRows]

/-- A filling of the diagram of `κ₀` without its first `p τ` rows, with entries in the last
`rankAt n τ - p τ` rows, numbered from `0`. Among the columns of height `k`, the first
`κ' τ (p τ + k)` hold the rows `0, …, k - 1` and the others the rows `1, …, k`. -/
def extremalFilling (p : Φ → ℕ) (κ₀ κ' : Φ → ℕ → ℕ) :
    ColumnFilling (fun τ : Φ ↦ Fin (rankAt n τ - p τ)) (flatColumns p κ₀) :=
  fun (τ : Φ) (k : Fin (rankAt (fun σ : Φ ↦ Fin (rankAt n σ - p σ)) τ)) (j : Fin (κ₀ τ (p τ + k))) ↦
    if (j : ℕ) < κ' τ (p τ + k) then ⟨Fin.castLE k.is_le', Fin.strictMono_castLE _⟩
    else ⟨fun s : Fin k ↦ ⟨s + 1, by omega⟩, fun _ _ hst ↦ Nat.add_lt_add_right hst 1⟩

omit [Fintype Φ] [∀ τ, DecidableEq (n τ)] in
/-- Put the first `p τ` rows on top of `extremalFilling p κ₀ κ'`. In column `j` of height `h` the
entry of index `s` is then the position `s` if `s < p τ` or `j < κ' τ h`, and `s + 1` otherwise. -/
lemma leadingWedge_extremalFilling {p : Φ → ℕ}
    (h_rank : ∀ τ : Φ, p τ + rankAt (fun σ : Φ ↦ Fin (rankAt n σ - p σ)) τ = rankAt n τ) (τ : Φ)
    (h : Fin (rankAt n τ)) (j : Fin (κ₀ τ h)) (s : Fin h) :
    ((leadingWedge h_rank (extremalFilling p κ₀ κ') τ h j).val s : ℕ) =
      if (s : ℕ) < p τ ∨ (j : ℕ) < κ' τ h then (s : ℕ) else (s : ℕ) + 1 := by
  obtain ⟨h, rfl⟩ : ∃ i : Fin (p τ + rankAt (fun σ : Φ ↦ Fin (rankAt n σ - p σ)) τ),
      Fin.cast (h_rank τ) i = h := ⟨Fin.cast (h_rank τ).symm h, rfl⟩
  induction h using Fin.addCases with
  | left h =>
    rw [ite_eq_left (Or.inl (s.isLt.trans h.isLt))]
    exact leadingWedge_castAdd h_rank _ τ h j s
  | right k =>
    rw [leadingWedge_natAdd h_rank (extremalFilling p κ₀ κ') τ k j]
    induction s using Fin.addCases with
    | left a => simp [Fin.append_left]
    | right a =>
      by_cases hj : (j : ℕ) < κ' τ (p τ + k) <;>
        simp [Fin.append_right, extremalFilling, hj, add_assoc]

omit [Fintype Φ] [∀ τ, DecidableEq (n τ)] in
/-- Let a column of height `h` hold the positions `f s = s` if `s < p τ` or `j < k`, and
`f s = s + 1` otherwise, where `j < k` does not occur for `0 < h ≤ p τ`. After the row at position
`p τ` is moved to the front, its minor is that on `extremalRows k h j` up to sign. -/
lemma exists_minor_extremalRows_eq_smul {τ : Φ} {p : Φ → ℕ} {h : Fin (rankAt n τ)}
    (hp : p τ < rankAt n τ) {j k : ℕ} {f : Fin h → Fin (rankAt n τ)}
    (hf : ∀ s : Fin h, (f s : ℕ) = if (s : ℕ) < p τ ∨ j < k then (s : ℕ) else (s : ℕ) + 1)
    (h_low : 0 < (h : ℕ) → (h : ℕ) ≤ p τ → k ≤ j) :
    ∃ ε : ℤˣ, minor ℤ (Sigma.mk τ ∘ extremalRows k h j) =
      (ε : ℤ) • minor ℤ (Sigma.mk τ ∘ frontRenaming n p τ ∘ (rowEquivFin n τ).symm ∘ f) := by
  obtain h_zero | h_pos : (h : ℕ) = 0 ∨ 0 < (h : ℕ) := Nat.eq_zero_or_pos h
  · have h_empty : IsEmpty (Fin h) := ⟨fun s ↦ s.pos.ne' h_zero⟩
    exact ⟨1, by simp [minor]⟩
  by_cases hj : j < k
  · -- As `p τ < h`, the renaming permutes the first `h` rows among themselves.
    have hp_lt : p τ < h := lt_of_not_ge fun h_le ↦ (h_low h_pos h_le).not_gt hj
    let ρ : Equiv.Perm (Fin h) := (frontPermutation h (p τ)).symm
    have h_rows : extremalRows k h j = (frontRenaming n p τ ∘ (rowEquivFin n τ).symm ∘ f) ∘ ρ := by
      funext s
      obtain ⟨t, rfl⟩ := (frontPermutation h (p τ)).surjective s
      simp [extremalRows, frontRenaming, ρ, Fin.ext_iff, hj, hf, frontPermutation_val hp_lt,
        frontPermutation_val hp]
    refine ⟨Equiv.Perm.sign ρ, ?_⟩
    rw [h_rows, minor, minor, zsmul_eq_mul]
    exact det_permute ρ (of fun s t : Fin h ↦ MvPolynomial.X (R := ℤ)
      ((⟨τ, frontRenaming n p τ ((rowEquivFin n τ).symm (f s))⟩ : Σ σ : Φ, n σ), (t : ℕ)))
  · -- The renaming sends the positions of the column, which omit `p τ`, to `1, …, h` in this order.
    have h_rows : extremalRows k h j = frontRenaming n p τ ∘ (rowEquivFin n τ).symm ∘ f := by
      funext s
      have h_rotate : (finRotate (rankAt n τ) (Fin.castLE h.is_le' s) : ℕ) = s + 1 :=
        finRotate_val _ (show (s : ℕ) + 1 < rankAt n τ by omega)
      have h_front : (frontPermutation (rankAt n τ) (p τ) (f s) : ℕ) = s + 1 := by
        grind [frontPermutation_val]
      simpa [extremalRows, frontRenaming, Fin.ext_iff, hj] using h_rotate.trans h_front.symm
    exact ⟨1, by simp [h_rows]⟩

/-- Let `p τ` be below the number of rows `rankAt n τ` whenever there are rows, and let `h_rank`
say that the first `p τ` rows and the remaining `rankAt n τ - p τ` make up all the rows. Let `κ'`
have no column of height `h` with `0 < h ≤ p τ`, and let `κ₀ τ h = κ' τ h + γ τ h` for
`0 < h < rankAt n τ`. Put the first `p τ` rows on top of `extremalFilling p κ₀ κ'` and move the row
at position `p τ` to the front. Up to sign, the product of minors becomes the product of the kernel
of `γ` at the row order shifted by one and the kernel of `κ'` at the row order `rowEquivFin`. -/
lemma exists_smul_rowSubst_extremalFilling {p : Φ → ℕ}
    (h_rank : ∀ τ : Φ, p τ + rankAt (fun σ : Φ ↦ Fin (rankAt n σ - p σ)) τ = rankAt n τ)
    (hp : ∀ τ : Φ, 0 < rankAt n τ → p τ < rankAt n τ)
    (h_low : ∀ (τ : Φ) (h : ℕ), 0 < h → h ≤ p τ → κ' τ h = 0)
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = (κ' + γ) τ h) :
    ∃ ε : ℤˣ, (ε : ℤ) • rowSubst (fun τ : Φ ↦ (frontRenaming n p τ).permMatrix ℤ)
        (fillingPoly ℤ (leadingWedge h_rank (extremalFilling p κ₀ κ'))) =
      weylKernel n γ (permArray fun (τ : Φ) (a : n τ) ↦
          ((finRotate (rankAt n τ)).symm (rowEquivFin n τ a) : ℕ)) *
        weylKernel n κ' (permArray fun (τ : Φ) (a : n τ) ↦ (rowEquivFin n τ a : ℕ)) := by
  set T : ColumnFilling n κ₀ := leadingWedge h_rank (extremalFilling p κ₀ κ')
  have h_column : ∀ (τ : Φ) (h : Fin (rankAt n τ)) (j : Fin (κ₀ τ h)), ∃ ε : ℤˣ,
      minor ℤ (Sigma.mk τ ∘ extremalRows (κ' τ h) h j) =
        (ε : ℤ) • minor ℤ (Sigma.mk τ ∘ frontRenaming n p τ ∘ fillingRows T τ h j) :=
    fun τ h j ↦ exists_minor_extremalRows_eq_smul (hp τ h.pos)
      (leadingWedge_extremalFilling h_rank τ h j) fun h_pos h_le ↦ by simp [h_low τ h h_pos h_le]
  choose ε hε using h_column
  have h_subst : rowSubst (fun τ : Φ ↦ (frontRenaming n p τ).permMatrix ℤ) (fillingPoly ℤ T) =
      ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ₀ τ h),
        minor ℤ (Sigma.mk τ ∘ frontRenaming n p τ ∘ fillingRows T τ h j) := by
    simp only [fillingPoly, tableauPoly, map_prod, rowSubst_permMatrix_minor]
  refine ⟨∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ₀ τ h), ε τ h j, ?_⟩
  rw [weylKernel_mul_weylKernel_eq_prod_minor hκ₀, h_subst]
  simp only [hε, zsmul_eq_mul, Units.coe_prod, Int.cast_prod, Finset.prod_mul_distrib]

/-- Let `κ'` have no column of height below `q`, and let `κ₀ τ h = κ' τ h + γ τ h` for
`0 < h < rankAt n τ`. Here `weylKernel n κ y` is the polynomial `f(yᵀx)` in `x`, with `f` the
product of leading minors for `κ`, and `toPoly n κ₀ η` is `Σ_i (Gη)_i b_i` for a Weyl vector `η`
(Gram matrix `G`, basis minor products `b_i`). Then some integer `c` with `0 < c` (a hook number)
satisfies two claims. (a) `c ≤ (L ^ L) ^ 3` for every bound `L` of the number of boxes of `κ₀` in
the columns of height `h` with `q ≤ h < rankAt n τ`. (b) `c` times `weylKernel n γ` at the
permutation array of `rowEquivFin` shifted cyclically by one, times `weylKernel n κ'` at that of
`rowEquivFin`, equals `toPoly n κ₀ η` for some `η : WeylIndexFamily n κ₀ → ℤ`. -/
lemma exists_smul_weylKernel_mul_eq_toPoly [DecidableEq Φ] {q : ℕ}
    (hq : ∀ τ : Φ, ∀ i < q, κ' τ i = 0)
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = (κ' + γ) τ h) :
    ∃ c : ℤ, 0 < c ∧
      (∀ L : ℕ, ∑ τ : Φ, ∑ h ∈ Ico q (rankAt n τ), h * κ₀ τ h ≤ L → c ≤ (L ^ L) ^ 3) ∧
      ∃ η : WeylIndexFamily n κ₀ → ℤ,
        c • (weylKernel n γ (permArray fun (τ : Φ) (a : n τ) ↦
              ((finRotate (rankAt n τ)).symm (rowEquivFin n τ a) : ℕ)) *
            weylKernel n κ' (permArray fun (τ : Φ) (a : n τ) ↦ (rowEquivFin n τ a : ℕ)) :
              MatrixPoly (Σ τ : Φ, n τ) ℤ) =
          toPoly n κ₀ η := by
  -- Let `p` be `q - 1`, capped at the last position. Every column of height above `p` contains the
  -- rows at the positions `1, …, p`, and a column of height `h ≤ p` holds those at `1, …, h`. Up to
  -- a renaming of the rows and a sign, the product is thus that of a filling with `p` leading rows,
  -- and the hook number `c` of the diagram without its first `p` rows makes `c` times that product
  -- the image of an integral vector.
  let p : Φ → ℕ := fun τ ↦ min (q - 1) (rankAt n τ - 1)
  have h_rank (τ : Φ) : p τ + rankAt (fun σ : Φ ↦ Fin (rankAt n σ - p σ)) τ = rankAt n τ := by
    simp [rankAt, p]
  have hp (τ : Φ) (h_pos : 0 < rankAt n τ) : p τ < rankAt n τ := by grind
  have h_low (τ : Φ) (h : ℕ) (h_pos : 0 < h) (h_le : h ≤ p τ) : κ' τ h = 0 := hq τ h (by grind)
  let c : ℤ := hookNumber (flatColumns p κ₀) (rankAt fun τ : Φ ↦ Fin (rankAt n τ - p τ))
  obtain ⟨η, hη⟩ : ∃ η : WeylIndexFamily n κ₀ → ℤ,
      toPoly n κ₀ η = c • fillingPoly ℤ (leadingWedge h_rank (extremalFilling p κ₀ κ')) :=
    exists_toPoly_eq_hookNumber_smul_leadingWedge h_rank _
  obtain ⟨ε, hε⟩ := exists_smul_rowSubst_extremalFilling h_rank hp h_low hκ₀
  -- The Schur matrix of the transposed permutation matrices acts as the renaming of the rows.
  let P (τ : Φ) : Matrix (n τ) (n τ) ℤ := (frontRenaming n p τ).permMatrix ℤ
  have h_rename :
      toPoly n κ₀ (schur κ₀ (fun τ : Φ ↦ (P τ)ᵀ) *ᵥ η) = rowSubst P (toPoly n κ₀ η) := by
    simp [toPoly_schur FitsRanks.refl, detPow]
  refine ⟨c, hookNumber_pos, fun L hL ↦ ?_, (ε : ℤ) • schur κ₀ (fun τ : Φ ↦ (P τ)ᵀ) *ᵥ η, ?_⟩
  · -- A column of height `h ≥ p τ` leaves `h - p τ` boxes below the first `p τ` rows, which is
    -- `0` if `h < q`.
    have h_boxes (τ : Φ) :
        ∑ h ∈ range (rankAt (fun σ : Φ ↦ Fin (rankAt n σ - p σ)) τ), h * flatColumns p κ₀ τ h ≤
          ∑ h ∈ Ico q (rankAt n τ), h * κ₀ τ h :=
      calc
        _ = ∑ h ∈ Ico (p τ) (rankAt n τ), (h - p τ) * κ₀ τ h := by
          simp [sum_Ico_eq_sum_range, flatColumns, rankAt]
        _ ≤ ∑ h ∈ Ico q (rankAt n τ), (h - p τ) * κ₀ τ h := by
          refine sum_le_sum_of_ne_zero fun h h_mem h_ne ↦ ?_
          have h_above : h - p τ ≠ 0 := left_ne_zero_of_mul h_ne
          grind
        _ ≤ ∑ h ∈ Ico q (rankAt n τ), h * κ₀ τ h := by
          gcongr
          exact Nat.sub_le _ _
    exact hookNumber_le ((sum_le_sum fun τ _ ↦ h_boxes τ).trans hL)
  · rw [map_smul, h_rename, hη, map_smul, smul_comm (ε : ℤ) c, hε]

end New.GL

end BranchingVector

/-!
## The norm of a branching map

The matrix of a branching map is a multiple of the contraction of tensors followed by the orthogonal
projection to the Weyl module. The contraction takes the coefficient of the new basis vector in the
shortened columns and deletes the terms that contain it in the others. It is used here through its
transpose `New.GL.extendedTensor`, which is isometric on the evaluation vectors after division by
a power of the determinant. The norm bound follows because an orthogonal projection does not
increase norms.
-/

section Contraction

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexOrder

namespace New.GL

variable {Φ : Type} [Fintype Φ] {n N : Φ → Type} [∀ τ : Φ, Fintype (n τ)]
  [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (N τ)] [∀ τ : Φ, DecidableEq (N τ)]
  (ι : ∀ τ : Φ, n τ ⊕ Unit ≃ N τ) {κ₀ γ κ' : Φ → ℕ → ℕ} {R : Type} [CommRing R]

/-- The minor of `z` on the first `h` rows and the first `h` columns in the numbering `e`. -/
def leadingMinorAlong {m : Type} {k : ℕ} (e : m ≃ Fin k) (z : Matrix m m R) {h : ℕ}
    (h_le : h ≤ k) : R :=
  (z.submatrix (e.symm ∘ Fin.castLE h_le) (e.symm ∘ Fin.castLE h_le)).det

/-- The tableau of `branchVector` at `τ`. Of the columns of height `h`, the first `γ τ h` hold the
first `h` rows in the numbering with the new row first, and the other `κ' τ h` hold the first `h`
rows in the numbering with the new row last. -/
def branchRows (γ κ' : Φ → ℕ → ℕ) (τ : Φ) : Tableau (N τ) (rankAt N τ) ((γ + κ') τ) :=
  fun h : Fin (rankAt N τ) ↦ Fin.addCases
    (fun _ : Fin (γ τ h) ↦ (newRowOrder ι 0 τ).symm ∘ Fin.castLE h.is_le')
    (fun _ : Fin (κ' τ h) ↦ (newRowOrder ι ⊤ τ).symm ∘ Fin.castLE h.is_le')

omit [∀ τ : Φ, DecidableEq (n τ)] in
/-- The branching vector is the product of the minors on the columns of `branchRows`. -/
lemma branchVector_eq_prod_tableauPoly :
    branchVector R ι γ κ' = ∏ τ : Φ, tableauPoly R (Sigma.mk τ) (branchRows ι γ κ' τ) := by
  simp [branchVector, weylKernel_permArray_eq_prod_minor, branchRows, tableauPoly,
    Fin.prod_univ_add, Finset.prod_mul_distrib]

/-- The transpose of the contraction, applied to the tensor whose factor in a column of height `h`
is the exterior product of the first `h` rows of `a`. The transpose puts the new basis vector in
front of the shortened columns and leaves the others unchanged, so the coordinate at a filling `T`
is the product over the columns of the minor of `diag(a, 1)` with rows from `branchRows` and
columns from `T`. -/
def extendedTensor (γ κ' : Φ → ℕ → ℕ) (a : ∀ τ : Φ, Matrix (n τ) (n τ) R)
    (T : ColumnFilling N (γ + κ')) : R :=
  ∏ τ : Φ, ∏ h : Fin (rankAt N τ), ∏ j : Fin ((γ + κ') τ h),
    ((blockScalar ι a 1 τ).submatrix (branchRows ι γ κ' τ h j) (fillingRows T τ h j)).det

section

omit [Fintype Φ]

omit [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (N τ)] in
/-- In the numbering `newRowOrder ι i τ` that gives the new row the number `i τ`, the old row with
number `s` has the number `s` if `s < i τ` and `s + 1` otherwise. -/
lemma newRowOrder_symm_of_val_eq_succAbove {i : ∀ τ : Φ, Fin (rankAt n τ + 1)} {τ : Φ}
    (s : Fin (rankAt n τ)) {t : Fin (rankAt N τ)} (h_val : (t : ℕ) = (i τ).succAbove s) :
    (newRowOrder ι i τ).symm t = ι τ (.inl ((rowEquivFin n τ).symm s)) := by
  obtain rfl : t = Fin.cast (rankAt_eq_succ ι τ).symm ((i τ).succAbove s) := Fin.ext h_val
  simp [newRowOrder, ← Equiv.optionCongr_symm]

omit [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (N τ)] in
/-- With the new row first, the leading minor of size `h + 1` of `diag(p, 1)` is the leading minor
of size `h` of `p`. -/
lemma leadingMinorAlong_newRowOrder_zero (p : ∀ τ : Φ, Matrix (n τ) (n τ) R) (τ : Φ) {h : ℕ}
    (h_old : h ≤ rankAt n τ) (h_new : h + 1 ≤ rankAt N τ) :
    leadingMinorAlong (newRowOrder ι 0 τ) (blockScalar ι p 1 τ) h_new =
      leadingMinorAlong (rowEquivFin n τ) (p τ) h_old := by
  have h_rows : (newRowOrder ι 0 τ).symm ∘ Fin.castLE h_new =
      ι τ ∘ Fin.cons (.inr ()) fun s : Fin h ↦ .inl ((rowEquivFin n τ).symm (s.castLE h_old)) := by
    funext s
    cases s using Fin.cases with
    | zero => rfl
    | succ s => exact newRowOrder_symm_of_val_eq_succAbove ι (Fin.castLE h_old s) rfl
  rw [leadingMinorAlong, h_rows, det_succ_row_zero]
  simp [Fin.sum_univ_succ, blockScalar, leadingMinorAlong, submatrix]

omit [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (N τ)] in
/-- With the new row last, the leading minors of `diag(p, 1)` of size at most `rankAt n τ` are
those of `p`. -/
lemma leadingMinorAlong_newRowOrder_top (p : ∀ τ : Φ, Matrix (n τ) (n τ) R) (τ : Φ) {h : ℕ}
    (h_old : h ≤ rankAt n τ) (h_new : h ≤ rankAt N τ) :
    leadingMinorAlong (newRowOrder ι ⊤ τ) (blockScalar ι p 1 τ) h_new =
      leadingMinorAlong (rowEquivFin n τ) (p τ) h_old := by
  have h_rows : (newRowOrder ι ⊤ τ).symm ∘ Fin.castLE h_new =
      fun s : Fin h ↦ ι τ (.inl ((rowEquivFin n τ).symm (Fin.castLE h_old s))) :=
    funext fun s ↦ newRowOrder_symm_of_val_eq_succAbove ι _ (by simp [Fin.top_eq_last])
  rw [leadingMinorAlong, h_rows]
  simp [blockScalar, leadingMinorAlong, submatrix]

omit [∀ τ : Φ, DecidableEq (N τ)] in
/-- Let `κ₀ τ h = κ' τ h + γ τ (h + 1)` for `0 < h < rankAt n τ`, and let `p τ` be square matrices
over a commutative ring `R`. In the tableau `branchRows ι γ κ' τ`, of the columns of height `h`, the
first `γ τ h` hold the first `h` rows with the new row first, and the other `κ' τ h` hold the first
`h` rows with the new row last. The product over all these columns of the principal minor of
`diag(p τ, 1)` (`blockScalar ι p 1 τ`) on the column's rows equals `det (p τ) ^ κ' τ (rankAt n τ)`
times the product over `h < rankAt n τ` of the `h`-th leading minor of `p τ` along `rowEquivFin`
raised to the power `κ₀ τ h`. -/
lemma prod_det_blockScalar_branchRows
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = κ' τ h + γ τ (h + 1))
    (p : ∀ τ : Φ, Matrix (n τ) (n τ) R) (τ : Φ) :
    ∏ h : Fin (rankAt N τ), ∏ j : Fin ((γ + κ') τ h),
        ((blockScalar ι p 1 τ).submatrix (branchRows ι γ κ' τ h j) (branchRows ι γ κ' τ h j)).det =
      (p τ).det ^ κ' τ (rankAt n τ) *
        ∏ h : Fin (rankAt n τ), leadingMinorAlong (rowEquivFin n τ) (p τ) h.is_le' ^ κ₀ τ h := by
  set k : ℕ := rankAt n τ
  let A (h : Fin (k + 1)) : R := leadingMinorAlong (rowEquivFin n τ) (p τ) h.is_le
  let e : Fin (k + 1) ≃ Fin (rankAt N τ) := finCongr (rankAt_eq_succ ι τ).symm
  set Z : Matrix (N τ) (N τ) R := blockScalar ι p 1 τ
  have h_columns (h : Fin (rankAt N τ)) :
      ∏ j : Fin ((γ + κ') τ h),
          (Z.submatrix (branchRows ι γ κ' τ h j) (branchRows ι γ κ' τ h j)).det =
        leadingMinorAlong (newRowOrder ι 0 τ) Z h.is_le' ^ γ τ h *
          leadingMinorAlong (newRowOrder ι ⊤ τ) Z h.is_le' ^ κ' τ h := by
    refine (Fin.prod_univ_add _).trans ?_
    simp [branchRows, leadingMinorAlong]
  have h_first (h : Fin k) :
      leadingMinorAlong (newRowOrder ι 0 τ) Z (e h.succ).is_le' = A h.castSucc :=
    leadingMinorAlong_newRowOrder_zero ι p τ _ _
  have h_last (h : Fin (k + 1)) : leadingMinorAlong (newRowOrder ι ⊤ τ) Z (e h).is_le' = A h :=
    leadingMinorAlong_newRowOrder_top ι p τ _ _
  have h_empty : A 0 = 1 := det_fin_zero
  have h_full : A (Fin.last k) = (p τ).det := det_submatrix_equiv_self (rowEquivFin n τ).symm (p τ)
  calc
    _ = (∏ h : Fin (k + 1), leadingMinorAlong (newRowOrder ι 0 τ) Z (e h).is_le' ^ γ τ h) *
          ∏ h : Fin (k + 1), A h ^ κ' τ h := by
      rw [← e.prod_comp, ← Finset.prod_mul_distrib]
      simp only [h_columns, h_last]
      simp [e]
    _ = (∏ h : Fin k, A h.castSucc ^ γ τ (h + 1)) *
          ((∏ h : Fin k, A h.castSucc ^ κ' τ h) * (p τ).det ^ κ' τ k) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc (fun h : Fin (k + 1) ↦ A h ^ κ' τ h), h_full]
      simp only [h_first]
      simp [e, leadingMinorAlong]
    _ = (p τ).det ^ κ' τ k * ∏ h : Fin k, A h.castSucc ^ κ₀ τ h := by
      rw [← mul_assoc, mul_comm, ← Finset.prod_mul_distrib]
      refine congrArg _ (Finset.prod_congr rfl fun h _ ↦ ?_)
      obtain h_zero | h_pos := Nat.eq_zero_or_pos (h : ℕ)
      · simp [show h.castSucc = 0 from Fin.ext h_zero, h_empty]
      · rw [hκ₀ τ h (mem_Ioo.2 ⟨h_pos, h.isLt⟩), pow_add, mul_comm]

end

variable [DecidableEq Φ]

omit [∀ τ : Φ, DecidableEq (N τ)] in
/-- The extended tensors of `a` and `b` pair to the product of the leading minors of `a bᵀ` for
`κ₀`, times a power of the determinant. This is the Cauchy–Binet formula in each column. -/
lemma extendedTensor_dotProduct
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = κ' τ h + γ τ (h + 1))
    (a b : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    extendedTensor ι γ κ' a ⬝ᵥ extendedTensor ι γ κ' b =
      ∏ τ : Φ, (a τ * (b τ)ᵀ).det ^ κ' τ (rankAt n τ) * ∏ h : Fin (rankAt n τ),
        leadingMinorAlong (rowEquivFin n τ) (a τ * (b τ)ᵀ) h.is_le' ^ κ₀ τ h := by
  have h_binet (τ : Φ) {h : ℕ} (U : Fin h → N τ) :
      ∑ I : IncreasingMap (rankAt N τ) h,
          ((blockScalar ι a 1 τ).submatrix U ((rowEquivFin N τ).symm ∘ I.1)).det *
            ((blockScalar ι b 1 τ).submatrix U ((rowEquivFin N τ).symm ∘ I.1)).det =
        ((blockScalar ι (fun σ : Φ ↦ a σ * (b σ)ᵀ) 1 τ).submatrix U U).det := by
    have h_prod : blockScalar ι (fun σ : Φ ↦ a σ * (b σ)ᵀ) 1 τ =
        blockScalar ι a 1 τ * (blockScalar ι b 1 τ)ᵀ := by
      simp [blockScalar, fromBlocks_transpose, fromBlocks_multiply]
    rw [h_prod, submatrix_mul _ _ U (rowEquivFin N τ).symm U (rowEquivFin N τ).symm.bijective,
      det_mul_eq_sum_increasing]
    refine Finset.sum_congr rfl fun I _ ↦ congrArg _ ?_
    rw [← det_transpose]
    rfl
  simp only [← prod_det_blockScalar_branchRows ι hκ₀ (fun σ : Φ ↦ a σ * (b σ)ᵀ), ← h_binet,
    Fintype.prod_sum, dotProduct, extendedTensor, ← Finset.prod_mul_distrib]
  -- The rows of a column filling are `fillingRows` by definition.
  rfl

/-- Let `v` be the Gram matrix `weylGramOver` times the evaluation vector at the permutation array
of `rowEquivFin`. Let the integral matrix `B` be equivariant for the block group, and let the row
vector `v ᵥ* B` be the coordinates of `c • branchVector ℂ ι γ κ'` in the basis of products of
minors. Then `B` is `c` times the contraction followed by the projection to the Weyl module, in the
following sense. Up to a power of the determinant, the Gram pairing of the evaluation vector at `y`
with `B ξ` is `c` times the pairing of the extended tensor of `y` with the tensor
`fillingMatrixOver ℂ N (γ + κ') *ᵥ ξ` of `ξ`, a vector indexed by column fillings. -/
lemma det_mul_dotProduct_mulVec_eq_extendedTensor {c : ℤ}
    {B : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℤ}
    (B_top : nablaCombination (γ + κ') ((weylGramOver *ᵥ weylEval n κ₀
        (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) ᵥ*
          B.map (Int.cast : ℤ → ℂ)) =
      (c : ℂ) • branchVector ℂ ι γ κ')
    (B_block : ∀ g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ,
      B.map (Int.cast : ℤ → ℂ) * schur (γ + κ') (blockScalar ι g 1) =
        (∏ τ : Φ, (g τ).det ^ κ' τ (rankAt n τ)) • (schur κ₀ g * B.map (Int.cast : ℤ → ℂ)))
    (ξ : WeylIndexFamily N (γ + κ') → ℂ) (y : (Σ τ : Φ, n τ) × ℕ → ℂ) :
    (∏ τ : Φ, (squarePart (rowEquivFin n) y τ).det ^ κ' τ (rankAt n τ)) *
        (weylEval n κ₀ y ⬝ᵥ weylGramOver *ᵥ B.map (Int.cast : ℤ → ℂ) *ᵥ ξ) =
      c * (extendedTensor ι γ κ' (fun τ : Φ ↦ (squarePart (rowEquivFin n) y τ)ᵀ) ⬝ᵥ
        fillingMatrixOver ℂ N (γ + κ') *ᵥ ξ) := by
  -- Move the value on the extremal vector to the array `y` by the action of `diag(yᵀ, 1)`.
  let rows (τ : Φ) : Matrix (n τ) (n τ) ℂ := (squarePart (rowEquivFin n) y τ)ᵀ
  let G₀ : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily n κ₀) ℂ := weylGramOver
  let T : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℂ := B.map (↑)
  let E : Matrix (ColumnFilling N (γ + κ')) (WeylIndexFamily N (γ + κ')) ℂ :=
    fillingMatrixOver ℂ N (γ + κ')
  let top : WeylIndexFamily n κ₀ → ℂ := weylEval n κ₀ (permArray fun τ i ↦ rowEquivFin n τ i)
  have h_subst : (G₀ *ᵥ top) ᵥ* T ᵥ* schur (γ + κ') (blockScalar ι rows 1) =
      (c : ℂ) • Eᵀ *ᵥ extendedTensor ι γ κ' rows := by
    refine (vecMul_schur_eq_iff FitsRanks.refl _).2 ?_
    rw [B_top, map_smul, map_smul, branchVector_eq_prod_tableauPoly, rowSubst_prod_tableauPoly,
      nablaCombination_transpose_mulVec]
    simp [extendedTensor]
  have h_adjoint : (G₀ *ᵥ top) ᵥ* schur κ₀ rows = weylEval n κ₀ y ᵥ* G₀ := by
    have h_symm : G₀ᵀ = G₀ := by rw [← transpose_map, weylGram_isSymm.eq]
    rw [← mulVec_transpose, mulVec_mulVec,
      ← weylGramOver_mul_schur (g := squarePart (rowEquivFin n) y),
      ← mulVec_mulVec, schur_squarePart_mulVec, ← mulVec_transpose, h_symm]
  calc
    _ = ((∏ τ : Φ, (rows τ).det ^ κ' τ (rankAt n τ)) • (G₀ *ᵥ top) ᵥ* schur κ₀ rows ᵥ* T) ⬝ᵥ ξ := by
      simp only [rows, det_transpose, h_adjoint, smul_dotProduct, dotProduct_mulVec, smul_eq_mul,
        G₀, T]
    _ = ((G₀ *ᵥ top) ᵥ* T ᵥ* schur (γ + κ') (blockScalar ι rows 1)) ⬝ᵥ ξ := by
      rw [vecMul_vecMul, vecMul_vecMul, B_block, vecMul_smul]
    _ = c * (extendedTensor ι γ κ' rows ⬝ᵥ E *ᵥ ξ) := by
      rw [h_subst, smul_dotProduct, mulVec_transpose, dotProduct_mulVec, smul_eq_mul]

/-- Let the vectors `m y` have the same Hermitian pairings for the standard form as the vectors
`v y` have for the form `G`, and let `η` lie in the span of the `v y`. If `η` pairs with each `v y`
as `u` pairs with `m y`, so that `η` corresponds to the orthogonal projection of `u` to the span of
the `m y`, then the squared norm of `η` is at most that of `u`. -/
lemma re_dotProduct_mulVec_le_of_forall_dotProduct_eq {I J Y : Type} [Fintype I] [Fintype J]
    {G : Matrix I I ℂ} {v : Y → I → ℂ} {m : Y → J → ℂ} {η : I → ℂ} {u : J → ℂ}
    (h_isometry : ∀ y z : Y, star (v y) ⬝ᵥ G *ᵥ v z = star (m y) ⬝ᵥ m z)
    (h_span : η ∈ Submodule.span ℂ (Set.range v))
    (h_pairing : ∀ y : Y, star (v y) ⬝ᵥ G *ᵥ η = star (m y) ⬝ᵥ u) :
    (star η ⬝ᵥ G *ᵥ η).re ≤ (star u ⬝ᵥ u).re := by
  classical
  -- Write `η = ∑ a y • v y` and put `M = ∑ a y • m y`. Then `‖η‖² = ‖M‖² = ⟪M, u⟫`.
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h_span
  let M : J → ℂ := a.sum fun (y : Y) (t : ℂ) ↦ t • m y
  have h_left {ζ : I → ℂ} {w : J → ℂ} (h : ∀ y : Y, star (v y) ⬝ᵥ G *ᵥ ζ = star (m y) ⬝ᵥ w) :
      star η ⬝ᵥ G *ᵥ ζ = star M ⬝ᵥ w := by
    simp only [← ha, M, Finsupp.sum, star_sum, star_smul, sum_dotProduct, smul_dotProduct, h]
  have h_norm : star η ⬝ᵥ G *ᵥ η = star M ⬝ᵥ M := h_left fun y : Y ↦ by
    simp only [← ha, M, Finsupp.sum, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul,
      h_isometry]
  have h_cauchy : ‖star M ⬝ᵥ u‖ ^ 2 ≤ (star u ⬝ᵥ u).re * (star M ⬝ᵥ M).re := by
    simpa using posDef_cauchy_schwarz PosDef.one M u
  have h_re : (star M ⬝ᵥ M).re ≤ ‖star M ⬝ᵥ u‖ := by
    rw [← h_left h_pairing, h_norm]
    exact Complex.re_le_norm _
  have hu_nonneg : 0 ≤ (star u ⬝ᵥ u).re := (dotProduct_star_self_nonneg u).1
  rw [h_norm]
  nlinarith

end New.GL

end Contraction

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.Branching.IntegralMap
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Branching from GL(n+1) to GL(n) × GL(1): integral equivariant branching maps

This file constructs the integral branching map from `GL(n + 1)` to `GL(n) × GL(1)` from its
value at one point, proves its norm bound, and shows that it spans the maps that are equivariant
for the unitary block group. Vectors are coordinates indexed by `New.WeylIndexFamily n κ`
(standard fillings), and `New.schur κ z` is the matrix of `z` in these coordinates. `New.weylRep κ
e` is its twist by `det ^ e` on invertible matrices, `New.weylNormSq` is the squared norm for the
Gram matrix, and `New.GL.blockScalar ι g s` is the matrix `diag(g, s)`.

## Main definitions and results

* `New.SpansBranchingMaps`: a matrix spans the maps that are equivariant for the unitary block
  group.
* `New.GL.exists_int_branching_of_weylKernel`: an integral equivariant matrix from its value at one
  point.
* `New.exists_branching_matrix`: the branching map, its norm bound and its uniqueness.

Notions from other files:
* `New.rankAt`: The number of elements of the finite row type n_τ at the place τ;
  `New.GL.rowEquivFin n τ : n τ ≃ Fin (rankAt n τ)` is the fixed numbering of these rows, and a
  row's position is its number.
* `New.permArray`: For maps e_τ from rows to natural numbers, the array over R whose entry at row
  (τ,a), column i is 1 if e_τ(a)=i and 0 otherwise.
* `New.toPoly`: The linear map from coordinate vectors ξ to polynomials, ξ ↦ Σ_i (Gξ)_i b_i, with G
  the Gram matrix `New.weylGram` (`New.weylGramOver` is its image over another ring) and b_i the
  basis `New.nablaBasis` of products of minors; `New.GL.nablaCombination` is ξ ↦ Σ_i ξ_i b_i.
* `New.weylEval`: For an array y, the evaluation vector `ev_y` with entries b_i(y); its polynomial
  under `New.toPoly` is `New.weylKernel n κ y`.
* `New.GL.branchVector`: the product of the leading minors to the powers `γ` with the new row first
  and to the powers `κ'` with the new row last.

## Relation to the literature

Branching from GL(n+1) to GL(n) with multiplicity one. Here the branching map is given for one
interlacing pair as an integer matrix that is equivariant over every field of characteristic 0 and
satisfies an explicit norm bound, and every unitarily equivariant map is a multiple of it. That it
is non-zero is not part of the statement. Source: Goodman, Wallach 2009, Theorem 8.1.1;
Zhelobenko, Compact Lie Groups and their Representations, 1973, ch. X; Molev, Gelfand-Tsetlin bases
for classical Lie algebras, arXiv math/0211289.
-/

noncomputable section

section Branching

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexOrder _root_.Matrix.Norms.L2Operator _root_.RingHom

namespace New.GL

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {n N : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (N τ)]
  [∀ τ : Φ, DecidableEq (N τ)] (ι : ∀ τ : Φ, n τ ⊕ Unit ≃ N τ) {κ κ₀ γ κ' : Φ → ℕ → ℕ}

/-- `New.SpansBranchingMaps ι e₀ e A` says that `A` spans the complex maps that are equivariant for
the unitary points of the block group: let `T` be a complex matrix such that, for every tuple `g`
of unitary matrices (`(g τ)ᴴ * g τ = 1`), some `x` with blocks `x τ = diag(g τ, 1)` along `ι`
satisfies `T * ρ_{κ,e}(x) = ρ_{κ₀,e₀}(g) * T`; then `T` is a multiple of `A`. Here `ρ_{κ,e}` is
`New.weylRep κ e`, the Schur matrix times the powers `e τ` of the determinants, and
`New.GL.blockScalar ι g 1` is the block matrix `diag(g τ, 1)`. -/
def _root_.GRHReadable.New.SpansBranchingMaps (e₀ e : Φ → ℤ)
    (A : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N κ) ℂ) : Prop :=
  ∀ T : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N κ) ℂ,
    (∀ g : ∀ τ : Φ, GL (n τ) ℂ, (∀ τ : Φ, (g τ).valᴴ * (g τ).val = 1) →
      ∃ x : (τ : Φ) → GL (N τ) ℂ,
        (∀ τ : Φ, (x τ).val = blockScalar ι (fun τ : Φ ↦ (g τ).val) 1 τ) ∧
        T * weylRep κ e x = weylRep κ₀ e₀ g * T) →
    ∃ a : ℂ, T = a • A

/-- There is a complex vector `v` whose images `schur κ (diag(g, 1)) *ᵥ v`, for `g` ranging over
tuples of lower triangular matrices on the rows `n τ`, span the whole space: a row vector `r`
killing all of them is zero. Here `schur κ` is the Schur matrix, acting on the vectors indexed by
`WeylIndexFamily N κ`, `diag(g, 1)` is `blockScalar ι g 1`, and "lower triangular" is written
`(g τ)ᵀ.BlockTriangular (rowEquivFin n τ)` for the fixed numbering `rowEquivFin n τ` of the rows.

This cyclic vector gives multiplicity at most one in the branching rule from GL (n + 1) to GL n
(`New.GL.spansBranchingMaps_of_equivariant`). -/
lemma exists_cyclic_lower_triangular (κ : Φ → ℕ → ℕ) :
    ∃ v : WeylIndexFamily N κ → ℂ, ∀ r : WeylIndexFamily N κ → ℂ,
      (∀ g : (τ : Φ) → Matrix (n τ) (n τ) ℂ, (∀ τ : Φ, (g τ)ᵀ.BlockTriangular (rowEquivFin n τ)) →
        r ⬝ᵥ schur κ (blockScalar ι g 1) *ᵥ v = 0) →
      r = 0 := by
  -- Let `u` be the identity matrix with new row `(1, …, 1)` and `v` the evaluation vector at the
  -- permutation array `permArray E` of the row order `E` (new row last); the cyclic vector is
  -- `schur κ u *ᵥ v`.
  -- The map `M ↦ (u + M - u * U M) * (1 + U M)` is a submersion at `0`, and the polynomial
  -- function `z ↦ r ⬝ᵥ schur κ z *ᵥ v` vanishes on its image, hence everywhere.
  -- Below, `(1 - u • U) M` is `M - u * U M`.
  let E : ∀ τ : Φ, N τ ≃ Fin (rankAt N τ) := newRowOrder ι ⊤
  let u (τ : Φ) : Matrix (N τ) (N τ) ℂ := of fun a c ↦ if a = ι τ (.inr ()) ∨ a = c then 1 else 0
  let v : WeylIndexFamily N κ → ℂ := weylEval N κ (permArray fun (τ : Φ) (a : N τ) ↦ (E τ a : ℕ))
  -- `U M` is upper triangular for the order `E`, equals `M` above the diagonal, and its column
  -- sums are the new row of `M`.
  let U₀ (M : ∀ τ : Φ, Matrix (N τ) (N τ) ℂ) (τ : Φ) : Matrix (N τ) (N τ) ℂ := of fun a c ↦
    (if E τ a < E τ c then M τ a c else 0) +
      if a = c then M τ (ι τ (.inr ())) c - ∑ d with E τ d < E τ c, M τ d c else 0
  have hU₀_linear : IsLinearMap ℂ U₀ := by
    constructor
    · simp [U₀, funext_iff, sum_add_distrib]
      grind
    · simp [U₀, funext_iff, ← mul_sum]
      grind
  let U : (∀ τ : Φ, Matrix (N τ) (N τ) ℂ) →L[ℂ] ∀ τ : Φ, Matrix (N τ) (N τ) ℂ :=
    (hU₀_linear.mk' U₀).toContinuousLinearMap
  refine ⟨schur κ u *ᵥ v, fun r hr ↦ ?_⟩
  -- The new row of `u * U M` is that of `M` and its other rows are those of `U M`; so the first
  -- factor has new row `(1, …, 1)` and zeros above the diagonal in the other rows.
  have h_factor (M : ∀ τ : Φ, Matrix (N τ) (N τ) ℂ) :
      ∃ g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ, (∀ τ : Φ, (g τ)ᵀ.BlockTriangular (rowEquivFin n τ)) ∧
        u + (1 - u • U) M = blockScalar ι g 1 * u := by
    refine ⟨fun τ ↦ ((1 + M - U M) τ).submatrix (ι τ ∘ .inl) (ι τ ∘ .inl), ?_⟩
    simp [funext_iff, ← ext_iff, Matrix.mul_apply, reindex_equiv (ι _), u, U, U₀, E, newRowOrder,
      sum_filter, BlockTriangular, Fin.top_eq_last, Matrix.one_apply, sub_eq_zero,
      blockScalar.eq_unfold, sum_add_distrib]
    grind -order
  -- The upper triangular second factor only scales `v`.
  have h_eigen (M : ∀ τ : Φ, Matrix (N τ) (N τ) ℂ) : schur κ (fun τ : Φ ↦ 1 + U M τ) *ᵥ v =
      (∏ τ : Φ, ∏ a : N τ, (1 + U M) τ a a ^ diagramWeight (rankAt N) κ (τ, E τ a)) • v := by
    have h_upper (τ : Φ) : (1 + U M τ)ᵀᵀ.BlockTriangular (E τ) := by
      simp [U, U₀, BlockTriangular, Matrix.one_apply]
      grind
    -- Both sides are coordinates of the kernel at `permArray E`, substituted by `1 + U M`.
    exact toPoly_injective (by simpa [v] using rowSubst_weylKernel_permArray E _ h_upper)
  let P : MvPolynomial ((τ : Φ) × N τ × N τ) ℂ := C ∘ r ⬝ᵥ schur κ (genericMatrixAt ℂ N) *ᵥ C ∘ v
  have hP (z : ∀ τ : Φ, Matrix (N τ) (N τ) ℂ) : evalMatrix z P = r ⬝ᵥ schur κ z *ᵥ v := by
    simp [P, Function.comp_def, map_dotProduct, map_mulVec]
  have h_vanish (M : ∀ τ : Φ, Matrix (N τ) (N τ) ℂ) :
      evalMatrix ((u + (1 - u • U) M) * (1 + U M)) P = 0 := by
    obtain ⟨g, hg, hM⟩ := h_factor M
    rw [hM, hP]
    simp [Pi.mul_def, hr g hg, schur_mul_left, h_eigen, ← mulVec_mulVec, mulVec_smul]
  have h_zero (z : ∀ τ : Φ, Matrix (N τ) (N τ) ℂ) : r ⬝ᵥ schur κ z *ᵥ v = 0 := by
    rw [← hP]
    refine eq_zero_of_submersion analyticOnNhd_evalMatrix
      (((1 - u • U).hasStrictFDerivAt.const_add u).fun_mul' (U.hasStrictFDerivAt.const_add 1))
      (a := 0) ?_ (.of_forall h_vanish) z
    -- Product rule; as `U 0 = 0`, the derivative at `0` is `u * U M + (M - u * U M) = M`.
    simp [Module.End.one_eq_id]
  -- The vectors `schur κ g *ᵥ v` span (`ext_schur_weylEval`), and `r` is orthogonal to all of them.
  refine (dotProductEquiv ℂ (WeylIndexFamily N κ)).injective (ext_schur_weylEval E fun g ↦ ?_)
  simpa [v] using h_zero fun τ : Φ ↦ (g τ).val

/-- The kernel of the branching map: for arrays `x` (rows `n`) and `y` (rows `N`) over a commutative
ring `S`, the value of `branchVector S ι γ κ'` at `diag(xᵀ, 1) y`, where `xᵀ` is the transposed
square part of `x` in the row order `rowEquivFin`. -/
def branchKernel (γ κ' : Φ → ℕ → ℕ) {S : Type} [CommRing S] (x : Sigma n × ℕ → S)
    (y : Sigma N × ℕ → S) : S :=
  eval y (rowSubst (blockScalar ι (fun τ : Φ ↦ (squarePart (rowEquivFin n) x τ)ᵀ) 1)
    (branchVector S ι γ κ'))

variable (n) in
/-- The linear map `θ ↦ toPoly n κ₀ θ * detPow S n d` with `d τ = κ' τ (rankAt n τ)`: the
polynomial of the coordinate vector `θ` times the powers `d τ` of the determinants. -/
def detPowToPoly (κ₀ κ' : Φ → ℕ → ℕ) (S : Type) [CommRing S] :
    (WeylIndexFamily n κ₀ → S) →ₗ[S] MatrixPoly (Sigma n) S :=
  .mulRight S (detPow S n fun τ : Φ ↦ κ' τ (rankAt n τ)) ∘ₗ toPoly n κ₀

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (N τ)] [∀ τ : Φ, DecidableEq (n τ)] in
/-- A ring homomorphism `φ` commutes with `branchKernel`: it sends the kernel at `x` and `y` to
the kernel at `φ ∘ x` and `φ ∘ y`. -/
lemma map_branchKernel {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T)
    (x : Sigma n × ℕ → S) (y : Sigma N × ℕ → S) :
    φ (branchKernel ι γ κ' x y) =
      branchKernel ι γ κ' (fun p : Sigma n × ℕ ↦ φ (x p)) fun p : Sigma N × ℕ ↦ φ (y p) := by
  simp [branchKernel, branchVector, weylKernel, eval_rowSubst, reindex_equiv (ι _), map_eval,
    apply_ite, blockScalar.eq_unfold, squarePart, permArray, Function.comp_def]

omit [∀ τ : Φ, DecidableEq (N τ)] [∀ τ : Φ, DecidableEq (n τ)] in
/-- In `y`, `branchKernel` is a semi-invariant of the upper triangular group: replacing `y` by
`borelMul Sigma.fst b y` multiplies it by the diagonal entries of `b` to the powers given by the
weights of `γ` and `κ'`. -/
lemma branchKernel_borelMul {S : Type} [CommRing S] (b : Φ × ℕ × ℕ → S)
    (x : Sigma n × ℕ → S) (y : Sigma N × ℕ → S) :
    branchKernel ι γ κ' x (borelMul Sigma.fst b y) =
      ((diagramWeight (rankAt N) γ + diagramWeight (rankAt N) κ').prod
        fun (p : Φ × ℕ) (k : ℕ) ↦ b (p.1, p.2, p.2) ^ k) * branchKernel ι γ κ' x y := by
  -- `branchVector` is a product of two kernels, each a semi-invariant; so is its substitution.
  have h_mem : branchVector S ι γ κ' ∈
      nabla S Sigma.fst (diagramWeight (rankAt N) γ + diagramWeight (rankAt N) κ') :=
    SetLike.mul_mem_graded (weylKernel_mem_nablaFamily _) (weylKernel_mem_nablaFamily _)
  simpa only [aeval_eq_eval, branchKernel] using mem_nabla.mp (rowSubst_mem_nabla _ h_mem) S b y

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (N τ)] in
/-- Let `y'` be the array `diag(g, s) y` and `x'` the array `gᵀ x`. The kernel at `x` and `y'` is
the kernel at `x'` and `y` times the product of the powers
`s τ ^ diagramWeight (rankAt N) γ (τ, 0)`. -/
lemma branchKernel_blockScalar {S : Type} [CommRing S] (g : ∀ τ : Φ, Matrix (n τ) (n τ) S)
    (s : Φ → S) (x : Sigma n × ℕ → S) (y : Sigma N × ℕ → S) :
    branchKernel ι γ κ' x (fun p : Sigma N × ℕ ↦
        ∑ a : N p.1.fst, blockScalar ι g s p.1.fst p.1.snd a * y (⟨p.1.fst, a⟩, p.2)) =
      (∏ τ : Φ, s τ ^ diagramWeight (rankAt N) γ (τ, 0)) *
        branchKernel ι γ κ' (fun p : Sigma n × ℕ ↦
          ∑ a : n p.1.fst, (g p.1.fst)ᵀ p.1.snd a * x (⟨p.1.fst, a⟩, p.2)) y := by
  -- With `a` the transposed square part of `x`, that of `gᵀ x` is `a g`. Now
  -- `diag(a, 1) diag(g, s) = diag(1, s) diag(a g, 1)`, and `diag(1, s)` scales `branchVector`.
  let a (τ : Φ) : Matrix (n τ) (n τ) S := (squarePart (rowEquivFin n) x τ)ᵀ
  have h_square : (fun τ : Φ ↦ (squarePart (rowEquivFin n) (fun p : Sigma n × ℕ ↦
      ∑ b : n p.1.fst, (g p.1.fst)ᵀ p.1.snd b * x (⟨p.1.fst, b⟩, p.2)) τ)ᵀ) =
        fun τ : Φ ↦ a τ * g τ := by
    ext τ i j
    simp [a, squarePart, Matrix.mul_apply, mul_comm]
  have h_block : (fun τ : Φ ↦ blockScalar ι a 1 τ * blockScalar ι g s τ) =
      fun τ : Φ ↦ blockScalar ι 1 s τ * blockScalar ι (fun σ : Φ ↦ a σ * g σ) 1 τ := by
    funext τ
    simp [blockScalar, fromBlocks_multiply]
  rw [branchKernel, branchKernel, h_square, ← eval_rowSubst, rowSubst_rowSubst, h_block,
    ← rowSubst_rowSubst, rowSubst_branchVector, map_smul, smul_eval]

/-- Up to the factor `∏ τ, det (g τ) ^ κ' τ (rankAt n τ)`, the Schur matrix of `g` acts on
`detPowToPoly n κ₀ κ' S θ` as the substitution `x ↦ gᵀ x`. -/
lemma detPowToPoly_smul_schur_mulVec {S : Type} [CommRing S] [IsDomain S] [CharZero S]
    (g : ∀ τ : Φ, Matrix (n τ) (n τ) S) (θ : WeylIndexFamily n κ₀ → S) :
    detPowToPoly n κ₀ κ' S ((∏ τ : Φ, (g τ).det ^ κ' τ (rankAt n τ)) • schur κ₀ g *ᵥ θ) =
      rowSubst (fun τ : Φ ↦ (g τ)ᵀ) (detPowToPoly n κ₀ κ' S θ) := by
  -- By `toPoly_schur` the Schur matrix becomes the substitution (with no power of `det`, as the
  -- ranks agree), and by `rowSubst_detPow` the substitution scales `detPow` by
  -- `∏ τ, det (g τ) ^ κ' τ (rankAt n τ)`.
  simp [detPowToPoly, toPoly_schur, rowSubst_detPow, det_transpose]

omit [∀ τ : Φ, DecidableEq (N τ)] in
/-- Let `c` times the product of the two kernels in `hη` be `toPoly n κ₀ η`, and let `y` have new
row `(t, 0, 0, …)` and block `g` on the rows `n τ`. Expanding the minors along the new row,
`branchKernel ι γ κ' x y` is a power of `t` times the product of those two kernels and of
`det ^ d`, with `d τ = κ' τ (rankAt n τ)`, all at `gᵀ x`. So `c` times it is `detPowToPoly` of
a coordinate vector: `η` moved by `g` and scaled. -/
lemma exists_eval_detPowToPoly_eq_mul_branchKernel {c : ℤ} {η : WeylIndexFamily n κ₀ → ℤ}
    (hη : c • (weylKernel n (fun (τ : Φ) (h : ℕ) ↦ γ τ (h + 1)) (permArray fun (τ : Φ) (a : n τ) ↦
          ((finRotate (Fintype.card (n τ))).symm (rowEquivFin n τ a) : ℕ)) *
        weylKernel n κ' (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) =
      toPoly n κ₀ η)
    (y : Sigma N × ℕ → MatrixPoly (Sigma N) ℤ)
    (hy : ∀ (τ : Φ) (j : ℕ), y (⟨τ, ι τ (.inr ())⟩, j + 1) = 0) :
    ∃ θ : WeylIndexFamily n κ₀ → MatrixPoly (Sigma N) ℤ, ∀ x : Sigma n × ℕ → MatrixPoly (Sigma N) ℤ,
      eval x (detPowToPoly n κ₀ κ' (MatrixPoly (Sigma N) ℤ) θ) = c * branchKernel ι γ κ' x y := by
  let g (τ : Φ) : Matrix (n τ) (n τ) (MatrixPoly (Sigma N) ℤ) :=
    of fun a b ↦ y (⟨τ, ι τ (.inl a)⟩, rowEquivFin n τ b)
  refine ⟨(∏ τ, ∏ h ∈ range (rankAt n τ), y (⟨τ, ι τ (.inr ())⟩, 0) ^ γ τ (h + 1)) •
    (∏ τ, (g τ).det ^ κ' τ (rankAt n τ)) • schur κ₀ g *ᵥ C ∘ η, fun x ↦ ?_⟩
  rw [map_smul, detPowToPoly_smul_schur_mulVec, detPowToPoly, LinearMap.comp_apply]
  -- Expand both sides into minors. The flags `↓←` and `-finRotate_symm_apply` keep `toPoly` and
  -- `finRotate.symm` in the form that `hη` has, for `← hη`.
  simp [↓← map_toPoly, ← hη, branchKernel, branchVector, weylKernel, rowSubst_highestPoly,
    rankAt_eq_succ ι, detPow, eval_rowSubst, mul_comm _ (x _), prod_range_succ' (_ ^ γ _ ·),
    prod_range_succ, Matrix.map, g, -finRotate_symm_apply, minor, map_det, mul_assoc,
    blockScalar.eq_unfold, squarePart, prod_mul_distrib]
  simp [det_succ_row_zero, Fin.sum_univ_succ, reindex_equiv (ι _), newRowOrder, mul_pow,
    submatrix, hy, -finRotate_symm_apply, permArray, mul_assoc, prod_mul_distrib, Fin.top_eq_last]
  rw [mul_left_comm]
  -- The minors on both sides agree up to transposition and the numbering of the rows: `congr!`
  -- pairs the factors, and each pair is closed by the same call. The hypotheses are cleared because
  -- `grind` below would also read them.
  clear g hη hy
  conv_rhs => simp +singlePass [← det_transpose, -finRotate_symm_apply]
  congr! <;> simp +instances (disch := grind) [ite_eq_right, ← Fin.eq_mk_iff_val_eq,
    Nat.mod_eq_of_lt, Fin.add_def, -finRotate_symm_apply, ← Equiv.eq_symm_apply] <;> rfl

/-- Let `c • (weylKernel n γ₁ P₁ * weylKernel n κ' P) = toPoly n κ₀ η` for an integer `c` and an
integer vector `η`, where `γ₁ τ h = γ τ (h + 1)`, `P` is the permutation array of the row order
`rowEquivFin` and `P₁` that of `rowEquivFin` shifted cyclically by one. (`New.weylKernel` is the
product of the leading minors to the powers given by the weight; `New.toPoly n κ₀` sends a
coordinate vector to its polynomial.) Then there is an integral matrix `B` with two properties. (a)
Applied on the right to `weylGramOver *ᵥ weylEval n κ₀ P`, the coordinates of `weylKernel n κ₀ P`,
it gives a vector ξ whose polynomial `nablaCombination (γ + κ')` ξ = Σ ξ_i b_i (b_i the basis minor
products) is `c • branchVector ℂ ι γ κ'`; the latter is the product of leading h×h minors to the
powers γ τ h with the added row first and κ' τ h with it last. (b) Over every field of
characteristic zero, `B * schur (γ + κ') (diag(g, s)) = χ • (schur κ₀ g * B)` with `χ = ∏ τ, s τ ^
diagramWeight (rankAt N) γ (τ, 0) * det (g τ) ^ κ' τ (rankAt n τ)`. Here `schur` is the Schur matrix
on the Weyl module and `diag(g, s)` is `blockScalar ι g s`. -/
lemma exists_int_branching_of_weylKernel {c : ℤ} {η : WeylIndexFamily n κ₀ → ℤ}
    (hη : c • (weylKernel n (fun (τ : Φ) (h : ℕ) ↦ γ τ (h + 1)) (permArray fun (τ : Φ) (a : n τ) ↦
          ((finRotate (Fintype.card (n τ))).symm (rowEquivFin n τ a) : ℕ)) *
        weylKernel n κ' (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) =
      toPoly n κ₀ η) :
    ∃ B : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℤ,
      -- (a)
      nablaCombination (γ + κ') ((weylGramOver *ᵥ weylEval n κ₀
          (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) ᵥ*
            B.map (Int.cast : ℤ → ℂ)) =
        (c : ℂ) • branchVector ℂ ι γ κ' ∧
      -- (b)
      ∀ (R : Type) [Field R] [CharZero R] (g : (τ : Φ) → Matrix (n τ) (n τ) R) (s : Φ → R),
        B.map (Int.cast : ℤ → R) * schur (γ + κ') (blockScalar ι g s) =
          (∏ τ : Φ, s τ ^ diagramWeight (rankAt N) γ (τ, 0) * (g τ).det ^ κ' τ (rankAt n τ)) •
            (schur κ₀ g * B.map (Int.cast : ℤ → R)) := by
  -- Say that `θ` represents `m` times the kernel at `y` if `detPowToPoly n κ₀ κ' S θ` has the
  -- values `m * branchKernel ι γ κ' x y`. We move `η` to the generic point, read off `B` from the
  -- coefficients of the kernel, and get both claims from one fact: `B ev_y` represents `c` times
  -- the kernel at `y`.
  -- Column operations on the generic point `X`, with `X₀ τ` and `X_j τ` its entries in the new row
  -- and columns `0` and `j`: column `0` is multiplied by `X₀ τ`, and column `j > 0` becomes
  -- `X₀ τ * column j - X_j τ * column 0`. They clear the new row beyond its first entry and
  -- multiply the kernel by a monomial `y ^ μ`.
  let β : Φ × ℕ × ℕ → MatrixPoly (Sigma N) ℤ := fun (τ, i, j) ↦
    (if i = j then 1 else if i = 0 then -1 else 0) * X (⟨τ, ι τ (.inr ())⟩, j - i)
  have h_new_row (τ : Φ) (j : ℕ) : borelMul Sigma.fst β X (⟨τ, ι τ (.inr ())⟩, j + 1) = 0 := by
    simp [β, borelMul, sum_range_succ', mul_comm]
  obtain ⟨θ, μ, hθ⟩ : ∃ (θ : WeylIndexFamily n κ₀ → MatrixPoly (Sigma N) ℤ) (μ : Sigma N × ℕ →₀ ℕ),
      ∀ x : Sigma n × ℕ → MatrixPoly (Sigma N) ℤ,
        eval x (detPowToPoly n κ₀ κ' (MatrixPoly (Sigma N) ℤ) θ) =
          monomial μ 1 * (branchKernel ι γ κ' x X * (c : MatrixPoly (Sigma N) ℤ)) := by
    obtain ⟨θ, hθ⟩ := exists_eval_detPowToPoly_eq_mul_branchKernel ι hη _ h_new_row
    -- `μ` is the exponent of the monomial that `branchKernel_borelMul` gives for `β`; it is found
    -- by unification in the `simpa`, so it is left as a hole.
    exact ⟨θ, _, by simpa [β, branchKernel_borelMul, Int.cast_comm, X_pow_eq_monomial,
      Finsupp.prod, ← monomial_sum_one, sum_add_distrib, mul_assoc] using hθ⟩
  -- `c` times the kernel at generic `x` and `y` is a polynomial in `y` over `ℤ[x]`. As a
  -- semi-invariant it is a combination of the basis `nablaBasis`, with coordinates `f`. The weight
  -- is written with the zero sum that `nabla_le_span_nablaBasis_mul_detPow 0` expects.
  have h_semi : c • branchKernel ι γ κ' (C ∘ (X : Sigma n × ℕ → MatrixPoly (Sigma n) ℤ)) X ∈
      nabla (MatrixPoly (Sigma n) ℤ) Sigma.fst (diagramWeight (rankAt N) (γ + κ') +
        ∑ τ : Φ, (0 : Φ → ℕ) τ • ∑ i ∈ range (rankAt N τ), Finsupp.single (τ, i) 1) := by
    simp [mem_nabla, map_branchKernel, branchKernel_borelMul, mul_left_comm, diagramWeight_add,
      aeval_def, ← coe_eval₂Hom]
  obtain ⟨f, hf⟩ := LinearMap.mem_range.mp (nabla_le_span_nablaBasis_mul_detPow 0 h_semi)
  -- Compare the coefficients of `y ^ (μ + δ)` in `hθ`: the coefficient of `y ^ δ` in that
  -- polynomial lies in the range of `detPowToPoly n κ₀ κ' ℤ`. By `coord_mem_of_coeff_mem` so do the
  -- coordinates `f j`; their preimages `B j` are the columns of the matrix.
  have h_coeff (δ : Sigma N × ℕ →₀ ℕ) :
      (c • branchKernel ι γ κ' (C ∘ (X : Sigma n × ℕ → MatrixPoly (Sigma n) ℤ)) X).coeff δ ∈
        (detPowToPoly n κ₀ κ' ℤ).range.toAddSubgroup := by
    refine ⟨fun i ↦ (θ i).coeff (μ + δ), MvPolynomial.funext fun x ↦ ?_⟩
    have h_shift : (eval (C ∘ x) (detPowToPoly n κ₀ κ' (MatrixPoly (Sigma N) ℤ) θ)).coeff (μ + δ) =
        (branchKernel ι γ κ' (fun p : Sigma n × ℕ ↦ (x p : MatrixPoly (Sigma N) ℤ)) X *
          (c : MatrixPoly (Sigma N) ℤ)).coeff δ := by
      rw [hθ, coeff_monomial_mul, one_mul]
      -- On `ℤ` the map `C` is the cast by definition.
      rfl
    simpa [← map_nablaBasis C, ← map_detPow C, detPowToPoly, weylEval, dotProduct, mulVec,
      -map_nablaBasis, -map_detPow, map_branchKernel, coeff_sum, mul_comm (eval x _), eval_toPoly,
      ← Int.cast_comm, ← zsmul_eq_mul, ← coeff_map, ← eval₂_comp] using h_shift
  have h_coord : ∀ j : WeylIndexFamily N (γ + κ'), ∃ b : WeylIndexFamily n κ₀ → ℤ,
      detPowToPoly n κ₀ κ' ℤ b = f j :=
    coord_mem_of_coeff_mem _ _ hf h_coeff
  choose B hB using h_coord
  -- Specialise `hf` at points `x` and `y` over any ring.
  have hB_kernel {T : Type} [CommRing T] (y : Sigma N × ℕ → T) (x : Sigma n × ℕ → T) :
      eval x (detPowToPoly n κ₀ κ' T ((of B)ᵀ.map (↑) *ᵥ weylEval N (γ + κ') y)) =
        c * branchKernel ι γ κ' x y := by
    simpa [← eval_map, dotProduct, detPowToPoly, ← hB, map_branchKernel, weylEval, mulVec_eq_sum,
      smul_eq_C_mul, mul_comm (eval y _), linearCombination_apply, eval_toPoly, aeval_def] using
      congrArg (eval₂ (aeval x).toRingHom y) hf
  refine ⟨(of B)ᵀ, MvPolynomial.funext fun y ↦ ?_, ?_⟩
  · -- For `x` the identity matrix, `det x = 1` and the kernel is `branchVector` evaluated at `y`.
    simpa [linearCombination_apply, branchKernel, detPowToPoly, detPow, ← dotProduct.eq_1,
      dotProduct_mulVec, Fin.val_inj, map.eq_1 (of _), vecMul_mulVec, ← transpose_map,
      weylGram_isSymm.eq, ← weylEval.eq_1, minor, eval_toPoly, map_det, permArray, ← diagonal.eq_1,
      blockScalar.eq_unfold, squarePart] using
      hB_kernel y (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))
  intro S _ _ g s
  -- It suffices to compare the two sides on the vectors `ev_y`, and there after applying
  -- `detPowToPoly n κ₀ κ' S`, which is injective because the product of the powers
  -- `det ^ κ' τ (rankAt n τ)` is not a zero divisor.
  refine toLin'.injective (ext_weylEval 0 (fun y _ _ ↦ ?_) Set.infinite_univ)
  refine toPoly_injective
    ((isRegular_detPow (R := S) (n := n) (e := fun τ : Φ ↦ κ' τ (rankAt n τ))).right ?_)
  change detPowToPoly n κ₀ κ' S _ = detPowToPoly n κ₀ κ' S _
  refine MvPolynomial.funext fun x ↦ ?_
  -- By `hB_kernel` the left side is `c` times the kernel at `x` and `diag(g, s) y`, and the right
  -- side is a power of `s` times `c` times the kernel at `gᵀ x` and `y`.
  simp [schur_mulVec_weylEval_of_schurDetExp_eq_zero, hB_kernel, branchKernel_blockScalar ι g s x y,
    detPowToPoly_smul_schur_mulVec g, mul_smul, eval_rowSubst, mul_left_comm, prod_mul_distrib,
    -mulVec_mulVec]

/-- Let `v` be the Gram matrix `weylGramOver` times the evaluation vector at the permutation array
of `rowEquivFin`. Let `B` be an integral matrix such that `nablaCombination` (ξ ↦ Σ ξ_i b_i over the
basis products of minors) sends the row vector `v ᵥ* B` to `c • branchVector ℂ ι γ κ'` with `c ≠ 0`.
Here `branchVector` is the product of the leading minors to the powers `γ`, with the added row
first, and of those to the powers `κ'`, with the added row last. Let `B` also be equivariant over
`ℂ`: `B * schur (γ + κ') (diag(g, 1)) = (∏ τ, det (g τ) ^ κ' τ (rankAt n τ)) • (schur κ₀ g * B)`
for all `g`, where `diag(g, 1)` is `blockScalar ι g 1`. If `e₀ τ = e τ + κ' τ (rankAt n τ)`, then
every complex matrix intertwining weights `(γ + κ', e)` and `(κ₀, e₀)` on the unitary points of the
block group is a multiple of `B` (`New.SpansBranchingMaps`). -/
lemma spansBranchingMaps_of_equivariant {c : ℤ} (hc : c ≠ 0) {e e₀ : Φ → ℤ}
    (he₀ : ∀ τ : Φ, e₀ τ = e τ + κ' τ (rankAt n τ))
    {B : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℤ}
    (B_top : nablaCombination (γ + κ') ((weylGramOver *ᵥ weylEval n κ₀
        (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) ᵥ*
          B.map (Int.cast : ℤ → ℂ)) =
      (c : ℂ) • branchVector ℂ ι γ κ')
    (B_block : ∀ g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ,
      B.map (Int.cast : ℤ → ℂ) * schur (γ + κ') (blockScalar ι g 1) =
        (∏ τ : Φ, (g τ).det ^ κ' τ (rankAt n τ)) • (schur κ₀ g * B.map (Int.cast : ℤ → ℂ))) :
    SpansBranchingMaps ι e₀ e (B.map (Int.cast : ℤ → ℂ)) := by
  -- `D g T` is the defect of equivariance of `T` at `g`. An equivariant `T` is determined by the
  -- number `x ᵥ* T ⬝ᵥ v`, with `x` the coordinates of `weylKernel n κ₀ (permArray (rowEquivFin n))`
  -- in the basis `nablaBasis` and `v` the cyclic vector.
  intro T hT
  set G₀ : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily n κ₀) ℂ := weylGramOver
  set x : WeylIndexFamily n κ₀ → ℂ :=
    G₀ *ᵥ weylEval n κ₀ (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))
  let d (g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ) : ℂ := ∏ τ, (g τ).det ^ κ' τ (rankAt n τ)
  obtain ⟨v, v_cyclic⟩ : ∃ v : WeylIndexFamily N (γ + κ') → ℂ, ∀ r : WeylIndexFamily N (γ + κ') → ℂ,
      (∀ g : (τ : Φ) → Matrix (n τ) (n τ) ℂ, (∀ τ : Φ, (g τ)ᵀ.BlockTriangular (rowEquivFin n τ)) →
        r ⬝ᵥ schur (γ + κ') (blockScalar ι g 1) *ᵥ v = 0) →
      r = 0 :=
    exists_cyclic_lower_triangular ι (γ + κ')
  let D {R : Type} [CommRing R] (g : (τ : Φ) → Matrix (n τ) (n τ) R) :
      Module.End R (Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) R) :=
    mulRightLinearMap _ R (schur (γ + κ') (blockScalar (R := R) ι g 1)) -
      (∏ τ, (g τ).det ^ κ' τ (rankAt n τ)) • mulLeftLinearMap _ R (schur κ₀ g)
  have eq_zero (T' : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℂ)
      (hT' : ∀ g : (τ : Φ) → Matrix (n τ) (n τ) ℂ, D g T' = 0) (h_value_zero : x ᵥ* T' ⬝ᵥ v = 0) :
      T' = 0 := by
    have h_row (g : (τ : Φ) → Matrix (n τ) (n τ) ℂ) :
        x ᵥ* T' ᵥ* schur (γ + κ') (blockScalar ι g 1) = d g • x ᵥ* schur κ₀ g ᵥ* T' := by
      simpa [D, d, sub_eq_zero, vecMul_sub, vecMul_smul] using congrArg (x ᵥ* ·) (hT' g)
    -- `x` is an eigenvector of the lower triangular group, under which `v` is cyclic.
    have x_mul_T : x ᵥ* T' = 0 := by
      refine v_cyclic _ fun g hg ↦ ?_
      -- The eigenvalue is the scalar of `rowSubst_weylKernel_permArray`; it is found by
      -- unification, so it is left as a hole.
      obtain ⟨a, ha⟩ : ∃ a : ℂ, x ᵥ* schur κ₀ g = a • x :=
        ⟨_, by simpa [vecMul_schur_eq_iff, x, G₀, nablaCombination_weylGramOver_mulVec] using
          rowSubst_weylKernel_permArray _ _ hg⟩
      simp [h_row, h_value_zero, dotProduct_mulVec, ha, smul_vecMul]
    -- By `h_row`, `T'` kills all `x ᵥ* schur κ₀ g` with `g` invertible, and these span.
    have T_mul_gram : T'ᵀ * G₀ = 0 := by
      refine toLin'.injective (ext_schur_weylEval (rowEquivFin n) fun g ↦ ?_)
      simpa [mulVec_mulVec _ weylGramOver, x_mul_T, d, G₀, mulVec_transpose, weylGramOver_mul_schur,
        ← mulVec_mulVec, prod_eq_zero_iff, GeneralLinearGroup.det_ne_zero] using
        (h_row fun τ ↦ (g τ).valᵀ).symm
    have G₀_invertible : Invertible G₀ := weylGramOver_posDef.isUnit.invertible (a := G₀)
    simpa using congrArg (fun M ↦ M * ⅟G₀) T_mul_gram
  -- `T` is equivariant for unitary `g`, hence for all `g` by Zariski density: an entry of the
  -- defect is a polynomial in `g`, and at a unitary `g` the factor `det ^ e` cancels from `hT`.
  have T_equiv (g : (τ : Φ) → Matrix (n τ) (n τ) ℂ) : D g T = 0 := by
    ext i j
    have h_eval (z : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ) :
        evalMatrix z (D (genericMatrixAt ℂ n) (T.map C) i j) = D z T i j := by
      simp [D, blockScalar.eq_unfold, map_matrix_mul, Function.comp_def, ← submatrix_map,
        fromBlocks_map, map_det]
    have h_unitary (z : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ) (hz : ∀ τ : Φ, (z τ)ᴴ * z τ = 1) :
        D z T i j = 0 := by
      obtain ⟨y, hy, h_equiv⟩ := hT (fun τ ↦ ⟨z τ, (z τ)ᴴ, mul_eq_one_symm (hz τ), hz τ⟩) hz
      simpa [D, he₀, hy, det_ne_zero_of_left_inverse (hz _), blockScalar.eq_unfold, sub_eq_zero,
        weylRep, Units.smul_def, _root_.zpow_add, prod_mul_distrib, mul_assoc, prod_eq_zero_iff,
        zpow_ne_zero] using congrFun₂ h_equiv i j
    rw [← h_eval]
    exact zariski_dense_unitary g _ fun z hz ↦ (h_eval z).trans (h_unitary z hz)
  have B_defect (g : (τ : Φ) → Matrix (n τ) (n τ) ℂ) : D g (B.map (Int.cast : ℤ → ℂ)) = 0 :=
    sub_eq_zero.mpr (B_block g)
  -- `B ≠ 0` because `c • branchVector ℂ ι γ κ' ≠ 0`, so `x ᵥ* B ⬝ᵥ v ≠ 0`.
  have h_kernel_ne (κ : Φ → ℕ → ℕ) (e : ∀ τ : Φ, N τ ≃ Fin (rankAt N τ)) :
      weylKernel (R := ℂ) N κ (permArray fun (τ : Φ) (a : N τ) ↦ (e τ a : ℕ)) ≠ 0 :=
    ne_zero_of_map (ne_zero_of_eq_one (eval_weylKernel_permArray e))
  have value_ne : x ᵥ* B.map (↑) ⬝ᵥ v ≠ 0 := by
    intro h
    simpa [eq_zero _ B_defect h, branchVector, hc, h_kernel_ne] using B_top.symm
  -- `T - a • B` is equivariant and `x ᵥ* (T - a • B) ⬝ᵥ v = 0`, so it is zero.
  set a : ℂ := x ᵥ* T ⬝ᵥ v / x ᵥ* B.map (↑) ⬝ᵥ v with ha
  refine ⟨a, sub_eq_zero.mp (eq_zero _ (fun g ↦ ?_) ?_)⟩
  · show D g (T - a • B.map Int.cast) = 0
    simp [T_equiv, B_defect]
  · show x ᵥ* (T - a • B.map Int.cast) ⬝ᵥ v = 0
    simp [ha, value_ne, vecMul_sub, vecMul_smul]

end New.GL

end Branching

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.SelmerModules
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

variable {E} {G O O' n : Type _} [CommRing O] [CommRing O'] [Fintype n] [DecidableEq n] [Monoid G]

/-! ### Characters that come from the norm-one torus -/

/-! ### Twists and Selmer modules -/

variable (ρ : Gal(Ω/E) → Matrix n n O) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O))
  (B : Type*) [AddCommGroup B] [Module O B]

/-- The O-submodule of functions from a topological space G to an O-module B consisting of the
locally constant functions. -/
def locConst [TopologicalSpace G] : Submodule O (G → B) where
  carrier := {f | IsLocallyConstant f}
  add_mem' hf hg := hf.add hg
  zero_mem' := IsLocallyConstant.const 0
  smul_mem' c _ hf := hf.comp fun b ↦ c • b

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.HeckeDegrees
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Iwahori degrees, partial Hecke sums and Satake's formula

Let `F` be the completion at `w`, with ring of integers `𝒪`, uniformiser `ϖ` and residue field of
order `q`, and let `K0 = New.proIwahori` be the pro-`p` Iwahori subgroup of `GL_N(𝒪)`. An exponent
is a linear form that is an eigenform for the torus character
`New.torusChar θ = ∏ θ_i(t_i) |t_i| ^ (N - 1 - i)`. This file computes the Hecke operator of a
dominant double coset `K0 t K0` on `K0`-fixed vectors by counting its cosets. It defines partial
Hecke operators as sums over the `g` in `New.basicDoubleCoset` (`ϖ 𝒪^N ⊆ g 𝒪^N ⊆ 𝒪^N`,
colength `j`) whose lattice contains the first `r` basis vectors. A count of hyperplanes over the
residue field relates `r` and `r + 1` and gives Satake's formula for the eigenvalue on an exponent.
It also proves a duality of lattices for these operators.

## Main definitions and results

* `New.heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul`: the operator of a dominant double coset
  `K t K` (`K = proIwahori`) on `K`-fixed vectors, through the number `New.iwahoriDegree t` of its
  cosets.
* `New.partialCosets`, `New.partialHecke`: the lattices that contain the first `r` basis vectors,
  and the sum over them. It is the `j`-th Hecke operator for `r = 0`, and `0` for `r = N`, `0 < j`.
* `New.echelonRows`, `New.card_echelonRows_mem_residueKer`: the rows `(0, …, 0, 1, *, …, *)` over
  the residue field, and how many of them kill a lattice.
* `New.partialHecke_hyperplane_count`: a count of hyperplanes that relates `r` and `r + 1`.
* `New.IsExponent.apply_partialHecke`: Satake's formula for the eigenvalue on an exponent, by
  descent in `r`.

Notions from other files:
* `New.dominantTorus`: The diagonal t with `v (t i) ≤ v (t j)` for i ≤ j.
* `New.blockParahoric`: For a level function b on the indices, the g in GL_N(𝒪) with g_ij in the
  maximal ideal whenever b(j) < b(i).
* `New.IsExponent`: For a character ξ of the torus, the linear form l satisfies l(ρ(t) · mean of x
  over K0) = ξ(t) l(x) for all x and all dominant t.
* `New.heckeCoset`: The Hecke operator of the double coset KgK: the sum of ρ(h) over chosen
  representatives h of the cosets hK in KgK.
* `New.compactMean`: The mean of ρ(h)x over h in a compact subgroup H, for a smooth ρ.

## Relation to the literature

Known; see `Lib.LocalGL.Iwahori.SphericalExponents` for sources.
-/

noncomputable section

section HeckeCounts

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.WithZero _root_.Valued _root_.GRHReadable.Finset _root_.Finset _root_.DoubleCoset _root_.GRHReadable.Ideal _root_.Ideal _root_.Pi _root_.Finset.Pi _root_.Fin _root_.Matrix.Fin _root_.Quotient _root_.Module.Quotient _root_.Ideal.Quotient _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Function.HasFiniteSupport

namespace New

variable {E V : Type*} [Field E] [NumberField E] {w : FinPlace E} [AddCommGroup V] [Module ℂ V]
  {N j : ℕ} {ρ : Representation ℂ (GL (Fin N) (LocField w)) V} {ϖ : (LocField w)ˣ}
  {g k : GL (Fin N) (LocField w)} {m : ℕ} {x : V} (r : Fin N)

/-! ### Double cosets of the pro-`p` Iwahori subgroup -/

attribute [local simp] WithZero.exp_neg

/-- The product of `‖t j / t i‖` over the pairs `i < j`. For dominant `t` it is the number of
cosets in `K0 t K0 / K0`, the factor in `New.heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul`. -/
@[simp]
def iwahoriDegree (t : Fin N → (LocField w)ˣ) : ℂ :=
  ∏ p : Fin N × Fin N with p.1 < p.2, ‖(t p.2 / t p.1).1‖

/-! ### Lattices that contain the first basis vectors -/

/-- The `g` in `New.basicDoubleCoset` (colength `j`) whose lattice `g 𝒪^N` contains the first `r`
basis vectors, that is, the first `r` columns of `g⁻¹` are integral. -/
def partialCosets (r j : ℕ) : Set (GL (Fin N) (LocField w)) :=
  {g ∈ basicDoubleCoset (Fin N) w j | ∀ b a : Fin N, b.val < r → v (g⁻¹ a b) ≤ 1}

/-- The sum of `ρ g` over the cosets `g localIntGL` in `New.partialCosets r j`, one for each such
lattice. -/
def partialHecke (ρ : Representation ℂ (GL (Fin N) (LocField w)) V) (r j : ℕ) : End ℂ V :=
  heckeFun ρ (localIntGL (Fin N) w) ((partialCosets r j).indicator 1)

/-- `partialCosets m j` is the set of `g` in the basic double coset of colength `j` whose lattice
`g 𝒪^N` contains the first `m` standard basis vectors. This set is (a) invariant under left
multiplication by the parahoric subgroup `blockParahoric (fun i ↦ i + 1 - m)`, whose first block has
size `m` and all others size `1`, and (b) invariant under right multiplication by `GL N (𝒪)`
(`localIntGL`). -/
@[simp]
lemma mul_mem_partialCosets_iff :
    -- (a)
    (k ∈ blockParahoric (fun i : ℕ ↦ i + 1 - m) →
     (k * g ∈ partialCosets m j ↔ g ∈ partialCosets m j)) ∧
    -- (b)
    (k ∈ localIntGL (Fin N) w → (g * k ∈ partialCosets m j ↔ g ∈ partialCosets m j)) := by
  -- Prove stability; for `k` and for `k⁻¹` it gives both directions of each equivalence.
  have h_mul_mul_mem (g k l : GL (Fin N) (LocField w)) (hl : l ∈ localIntGL (Fin N) w)
      (hk : k ∈ blockParahoric fun i ↦ i + 1 - m) (hg : g ∈ partialCosets m j) :
      k * g * l ∈ partialCosets m j := by
    obtain ⟨hg_basic, hg_cols⟩ := hg
    obtain ⟨hk_int, -⟩ := mem_blockParahoric.mp hk
    refine ⟨mul_mul_mem_basicDoubleCoset hg_basic hk_int hl, fun b a hb ↦ ?_⟩
    -- Every term of the entry `(i, b)` of `g⁻¹ * k⁻¹` is integral, for a column `b < m`.
    have h_term (i c : Fin N) : v (g⁻¹ i c) * v (k⁻¹ c b) ≤ 1 := by
      by_cases hc : c.val < m
      · exact mul_le_one' (hg_cols c i hc) (hk_int.isIntMatrix_inv c b)
      · -- Here `v (g⁻¹ i c) ≤ exp 1` only, but `k⁻¹ c b` lies in the maximal ideal as `b < m ≤ c`.
        have h_small : v (k⁻¹ c b) < 1 := (mem_blockParahoric.mp (inv_mem hk)).2 c b (by lia)
        obtain ⟨-, hg_inv_le, -⟩ := hg_basic
        grw [hg_inv_le]
        simpa [← lt_mul_exp_iff_le] using h_small
    -- `(k * g * l)⁻¹ = l⁻¹ * (g⁻¹ * k⁻¹)` and `l⁻¹` is integral.
    exact 𝒪[LocField w].sum_mem fun i _ ↦ mul_mem (hl.isIntMatrix_inv a i)
      (v.map_sum_le fun c _ ↦ (map_mul v _ _).trans_le (h_term i c))
  refine ⟨fun hk ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun hk ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · simpa using h_mul_mul_mem (k * g) k⁻¹ 1 (one_mem _) (inv_mem hk) h
  · simpa using h_mul_mul_mem g k 1 (one_mem _) hk h
  · simpa using h_mul_mul_mem (g * k) 1 k⁻¹ (inv_mem hk) (one_mem _) h
  · simpa using h_mul_mul_mem g 1 k hk (one_mem _) h

/-- No lattice of positive colength contains all `N` basis vectors, so
`New.partialHecke ρ N (j + 1)` is `0`. -/
@[simp]
lemma partialHecke_top_eq_zero : partialHecke ρ N (j + 1) = 0 := by
  -- `partialCosets N (j + 1)` is empty: `g` and `g⁻¹` integral force `v (det g) = 1`.
  have h_empty (g : GL (Fin N) (LocField w)) : g ∉ partialCosets N (j + 1) := by
    rintro ⟨⟨h_int, -, h_det⟩, h_inv⟩
    have hg : g ∈ localIntGL (Fin N) w := mem_intGL.mpr ⟨h_int, fun a b ↦ h_inv b a b.isLt⟩
    have h_exp_ne : (exp (-↑(j + 1)) : ℤᵐ⁰) ≠ 1 := fun h_eq ↦ nomatch h_eq
    exact h_exp_ne (h_det.symm.trans (mem_intGL_iff_det.mp hg).2)
  simp [partialHecke, heckeFun, h_empty]

/-! ### The hyperplane count, Satake's formula and the duality of lattices -/

end New

end HeckeCounts

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.AuxiliaryPrimes
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Auxiliary primes, anticyclotomic characters, slopes and ties

The setting is a CM field `E` and anticyclotomic characters of `Gal(Ω/E)` with values in `ℤ/q`. The
file defines data at auxiliary primes and sets of auxiliary primes. Chebotarev's theorem yields
auxiliary primes carrying such data.

## Main definitions and results

* `New.IsAuxPrimeDataAt`: a prime `P ≠ P̄` of norm `≡ 1 mod q` outside `T`, with a Frobenius
  element, a generator of tame inertia and a character to `ℤ/q` that comes from an idele class
  character of level `P` (`New.IsFromU1`).
* `New.IsAuxiliary`: finite sets of primes of prime norm, disjoint from their conjugates, with
  neither the primes nor their conjugates in `S`.
* `New.Selmer.exists_anticyclotomicChar_of_frob_fixes_roots`: a Galois character that sends the tame
  generator above a prime `P` to the generator `1 ∈ ℤ/q` and comes from an idele class character of
  level `P`.
* `New.Selmer.exists_isAuxPrimeDataAt`: an auxiliary prime `P` of `E` of prime norm with data
  `New.Selmer.AuxPrimeData`. These include a Frobenius element close to a given element of the
  normal closure of the inertia groups at the places of a finite set `R` outside `S ∪ S̄` and not
  above `ℓ`, and a character of `Gal(Ω/E)` to `ℤ/ℓ^N` that is trivial at this Frobenius element. The
  data satisfy `New.IsAuxPrimeDataAt` for every `T` contained in `S ∪ {v ∣ ℓ}`.
* `New.Selmer.IsTiedPrimes`: a set `J` of auxiliary primes with their data (place, tame generator
  `γ = tameGenerator`, Frobenius `φ = frob`, character, slopes) and a first prime `P₀`.
* `New.Selmer.tieRelations`: the relations `z γ = s • z φ` imposed on cocycles at the primes of `J`
  and their conjugates.

Notions from other files:
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsPlaceOver.tameGenerator`: a chosen generator of tame inertia at a place above `w`, as an
  element of the inertia group.
* `New.idOrConjInv`: `g` if `b` is true, and `g^{-c} = (conjGal g)⁻¹` if `b` is false.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` and `New.Congruences.Selmer.Descent` for related work.
-/

noncomputable section

/-!
## Auxiliary prime data and auxiliary sets of primes
-/

namespace New

/-- A finite set `I` of places is auxiliary for `S` if every place of `I` has prime norm, neither it
nor its conjugate lies in `S`, and its conjugate lies outside `I`. -/
@[grind]
def IsAuxiliary {E : Type*} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    (S I : Finset (FinPlace E)) : Prop :=
  ∀ v ∈ I, v ∉ S ∧ v.q.Prime ∧ star v ∉ I ∧ star v ∉ S

end New

/-!
## An anticyclotomic character ramified at a new prime with prescribed Frobenius

`P` comes from Chebotarev's theorem so that, for a suitable finite set `T` of places, all `T`-units
are `ℓ^N`-th powers modulo `P`. The discrete logarithm at `P` then descends to idele classes.
-/

/-!
## Auxiliary primes with slopes, and ties

Statements about a prime and its conjugate are indexed by `b : Bool` through `New.idOrConjInv`.

* `New.Selmer.pointChar`: the character `g ↦ ∏ j, y j ^ h j g` for `q`-th roots of unity `y j`.
-/

namespace New.Selmer

open _root_.IsDiscreteValuationRing _root_.Module _root_.Fintype _root_.Matrix.Module

open scoped _root_.Classical in
/-- The set `S ∪ J ∪ J̄` of places, for finite sets `S` and `J`. -/
@[grind] def unionWithConj {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    (S J : Finset (FinPlace E)) :
    Finset (FinPlace E) :=
  S ∪ (J ∪ J.image star)

/-- The character `g ↦ ∏ j, y j ^ h j g` of `G`, for characters `h j` to `ℤ/q` and `q`-th roots of
unity `y j`. -/
@[simps] def pointChar {G O σ : Type} [CommRing O] [Fintype σ] [Monoid G] {q : ℕ} [NeZero q]
    (h : σ → G →* Multiplicative (ZMod q)) (y : σ → O) (hy : ∀ j : σ, y j ^ q = 1) : G →* O where
  toFun g := ∏ j : σ, y j ^ (h j g).toAdd.val
  map_one' := by simp
  map_mul' := by simp [ZMod.val_add, ← pow_eq_pow_mod, hy, pow_add, Finset.prod_mul_distrib]

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.RealPlaceGauge
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Floor measures at the complex place: Haar measure, place datum and gauge

The group `New.Shape.G₁` is the unitary group of the complex form with basis `e_a`, `x_i` (`i : κ`),
`z`, `e*_a`. Here the `e_a, e*_a` are `ϱ` hyperbolic pairs, the `x_i` are orthonormal and
`h(z, z) = -1`. The filling argument at a place needs a place datum (`New.Floors.PlaceData`) and a
gauge (`New.Floors.Gauge`). A place datum consists of measures on the floors of a tower of
subgroups, a set of close pairs of vectors and a box; a gauge consists of sizes in which volumes are
bounded by powers of one constant. The place `ℂ` lies over a real place of the totally real field,
and the docstrings call it a real place.

## Main definitions and results

* `New.Floors.ascConv_heisenbergMeasure_eq_besselHaar`: the convolution of the measures
  `New.Floors.Place.heisenbergMeasure` on the Heisenberg groups of the floors is
  `New.Shape.besselHaar`, Lebesgue measure in the free entries of the unipotent group
  `New.Shape.Form.besselU`. Both are invariant, and the Gaussian `New.Floors.dualColumnGaussian`
  fixes the constant.
* `New.Floors.RealPlaceSizes.complexData`, `New.Floors.RealPlaceSizes.gauge`: the place datum and
  the gauge at `ℂ`.
* `New.Floors.RealPlaceSizes.haarRatio`,
  `New.Floors.RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul`: the product measure
  `New.Floors.PlaceData.groupMeasure` over all floors is a finite positive multiple of the Haar
  measure, and the multiple is bounded by a ratio of volumes `New.volU` of compact unitary groups.
  The bound (`New.Floors.RealPlaceSizes.inv_groupMeasure_le`) compares two descriptions of the fibre
  measure of the Gram map on tuples `(y_0, y*_0, …, y_(ϱ-1), y*_(ϱ-1), y_ϱ)`: by Haar measure, and
  by choosing the vectors in turn.
* `New.Floors.RealPlaceSizes.exists_orthonormal_mul_eq_zero_and_fixed`: common subspaces of two
  points at `ℂ`, orthogonal to `n` given vectors, of each rank up to the free rank less `3 n`.
* `New.Floors.lengthAt`, `New.Floors.inducedLength`, `New.Floors.realDepth`: the Euclidean length at
  a point of `G₁`, the induced length on a quotient along the frame, and the depth of a frame vector
  as the infimum of |ζ|_g² + |ζ|_g'² over its duals ζ.
* `New.Floors.RealPlaceSizes.stableProducts_eq`, `New.Floors.RealPlaceSizes.depth_eq`: the set 𝔡_a
  (`New.Floors.PlaceData.stableProducts`) is a disc, and its inverse area
  `New.Floors.PlaceData.depth` is `New.Floors.realDepth` divided by π.

Notions from other files:
* `New.Floors.complexPlace`: The place `ℂ`: `τ = 1/2`, `δ = i/2`, `ν` the image of Lebesgue measure
  under `r ↦ r i`, modulus `‖x‖ ^ 2`, character `x ↦ exp (x - x̄)` and constant
  `kernelBound = π ^ 2`.
* `New.Floors.cellChart`: The chart of floor `l`: if `l = ϱ` and `c ≠ 0`, the boost with parameter
  `c / min 1 ‖c‖`; otherwise the Weyl element `floorWeyl l c`, which is `1` if `l ≥ ϱ` or `c = 0`.
* `New.Floors.cellLaw`: for floor l, the image of the measure with density `cellDensity 𝔰 l` on ℂ
  under `c ↦ (cellChart 𝔰 l c)⁻¹`; the chart is a Weyl element below the top floor ϱ.
* `New.Floors.PlaceData.floorMeasure`: the measure θ_l of floor l of place data; `groupMeasure` is
  𝖬 = (η_{ϱ+1} ∗ θ_{ϱ+1}) ∗ ⋯ ∗ (η₀ ∗ θ₀), with η_l = `Place.heisenbergMeasure l`.
* `New.LeGramFibre J E m`: the law of `g E` under `m` is at most the fibre measure of the Gram map
  on the tuples with the Gram matrix of `E`.

## Relation to the literature

See `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

noncomputable section

/-!
## Convolution of the measures of the Heisenberg groups

The pair of index `a` has floor `a`, `z` has floor `ϱ` and the `x_i` have floor `ϱ + 1`
(`New.Floors.FloorGroups.floorOf`).
-/

/-!
## The place datum and the gauge at the complex place

`∗ₘ` is convolution of measures. In comments 𝖴 is the unipotent group `New.Shape.Form.besselU` and H
the image of `U(κ)` in `G₁`.
-/

section RealPlaceGauge

namespace New.Floors

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Matrix _root_.Matrix _root_.Real _root_.Metric _root_.Fintype _root_.ENNReal _root_.GRHReadable.New.RealPlace _root_.Sum _root_.Metric.Sum _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Floors.FloorGroups _root_.WithLp

variable (𝔰 : Shape) (ρ : ℝ)

variable {𝔰 : Shape} {ρ : ℝ} {s : ℕ} {b : ℝ} {L : ℝ} (hF : RealPlaceSizes 𝔰 ρ s b)

/-- If the squared Euclidean lengths of two vectors add up to less than `1`, all their entries have
modulus at most `1`. -/
lemma norm_apply_le_one_of_sq_add_sq_lt_one {ι : Type} [Fintype ι] {u v : ι → ℂ}
    (h : ‖toLp 2 u‖ ^ 2 + ‖toLp 2 v‖ ^ 2 < 1) (i : ι) : ‖u i‖ ≤ 1 ∧ ‖v i‖ ≤ 1 := by
  have hu : ‖toLp 2 u‖ ≤ 1 := by nlinarith [sq_nonneg ‖toLp 2 v‖]
  have hv : ‖toLp 2 v‖ ≤ 1 := by nlinarith [sq_nonneg ‖toLp 2 u‖]
  exact ⟨(PiLp.norm_apply_le (toLp 2 u) i).trans hu, (PiLp.norm_apply_le (toLp 2 v) i).trans hv⟩

/-- The place datum at `ℂ`: the unit `levelUnit = 1`, the close pairs `(ω₁, ω₂)` with
`|ω₁|² + |ω₂|² < 1` for the Euclidean length, the box `‖x‖ ≤ ρ` in operator norm, all positions
allowed, `measureH` the Haar measure of the compact group `U(κ)` carried into `𝔰.G₁`, and
`topFloorMeasure` the law `cellLaw ϱ` of floor `ϱ` convolved with `measureH`. -/
@[simps toHyperbolicBasis topFloorMeasure measureH levelUnit closePairs boxSet positions]
def RealPlaceSizes.complexData : PlaceData {i // i ≠ 𝔰.k₀} (𝔰.middleGram (1 : ℂ)) 0 where
  toHyperbolicBasis := complexBasis 𝔰
  topFloorMeasure := cellLaw 𝔰.ϱ ∗ₘ volume.map embedH
  measureH := volume.map embedH
  levelUnit := 1
  closePairs := {u : (𝔰.BesselIndex → ℂ) × (𝔰.BesselIndex → ℂ) |
    ‖toLp 2 u.1‖ ^ 2 + ‖toLp 2 u.2‖ ^ 2 < 1}
  boxSet := {x : (𝔰.middleGram (1 : ℂ)).G | ‖x.val.val‖ ≤ ρ}
  positions := Set.univ
  topFloorMeasure_mem_and_map_eq := by
                        refine ⟨ae_mem_mconv ?_ ?_ measurableSet_floorGroup,
                          map_orbitPoint_cellLaw_top (by simp [hF.k_eq])⟩
                        · exact (ae_map_iff (by fun_prop) measurableSet_floorGroup).2
                            (.of_forall fun _ ↦ inv_mem cellChart_mem_floorGroup)
                        · exact (ae_map_iff (by fun_prop) measurableSet_floorGroup).2
                            (.of_forall embedH_mem_floorGroup)
  measureH_mem_and_invariant_and_le_one := by
                            refine ⟨?_, fun s hs ↦ ?_, fun _ ↦ prob_le_one⟩
                            · exact (ae_map_iff (by fun_prop) measurableSet_floorGroup).2
                                (.of_forall toBesselH_mem)
                            · obtain ⟨u, rfl⟩ : ∃ u : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
                                s = toBesselH 𝔰 1 u :=
                                exists_eq_toBesselH hs isUnit_one
                              exact map_embedH_mconv_dirac u
  star_levelUnit := by simp
  isOpen_closePairs_and_zero_mem_and_isCompact_closure := by
                                         refine ⟨isOpen_lt (by fun_prop) continuous_const, by simp,
                                           ((isBounded_closedBall (x := 0) (r := 1)).subset fun u
                                             hu ↦ ?_).isCompact_closure⟩
                                         simpa [Prod.norm_def, pi_norm_le_iff_of_nonneg, forall_and]
                                           using
                                           norm_apply_le_one_of_sq_add_sq_lt_one hu
  isCompact_boxSet_and_measurableSet_positions := ⟨isCompact_U_norm_le ρ, MeasurableSet.univ⟩

attribute [local simp ←] ofReal_pow ofReal_mul ofReal_coe_nnreal dotProduct_mulVec
attribute [local simp] inclMatrix star_mulVec Size.vecsOfSize MeasureTheory.volume_pi_closedBall
  pi_norm_le_iff_of_nonneg

open _root_.GRHReadable.New.Fock _root_.GRHReadable.Set _root_.Set _root_.ComplexOrder _root_.ProbabilityTheory _root_.Complex _root_.EuclideanSpace _root_.GRHReadable.New.Floors.Size

/-! ### Lengths and the depth at the complex place -/

end New.Floors

end RealPlaceGauge

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Setup
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

namespace Filling

export Core (numInfPlaces)

attribute [scoped simp] N_prime levelPrime_prime_and_ne

/-! ### Groups, classes and reduction -/

variable (side : FullOrCut)

/-! ### Scales at the infinite places, and constants -/

/-- The number (M^(ϱ(2(ϱ+k)+1))/N^k)^f · vol(Ô)^(−ϱ(ϱ+k)) · |D_E|^(ϱ/4) / Λ, k = |κ|, f the number
of infinite places; for every class c it serves as the covolume of 𝖴_c(M) (`classUnipotent c`) in
𝖴_∞. -/
def unipotentCovolume : ℝ :=
  let d : ℕ := ∑ a ∈ Finset.range 𝔰.ϱ, (a + (𝔰.k + 1) + a)
  (S.M ^ (2 * d + 𝔰.ϱ) / S.N ^ 𝔰.k) ^ numInfPlaces E / volÔ E ^ d * √√|NumberField.discr E| ^ 𝔰.ϱ /
    S.frameScaleProd

/-- The constant `c_S = (π^k / ((k - 1)! N^k))^f · |disc E|^(1/4) · vol(Ô)^k`, where `k = |κ|`,
`f` is the number of infinite places and `vol(Ô) = New.volÔ E`. With the root discriminant
`rd` one has `|disc E| = rd^(2f)` and `vol(Ô) = (2 / rd)^f` (`New.volÔ_eq`), so that
`c_S = ((2π)^k rd^(1/2 - k) / ((k - 1)! N^k))^f`. -/
def siegelConst : ℝ :=
  (π ^ 𝔰.k / (𝔰.k - 1).factorial / S.N ^ 𝔰.k) ^ numInfPlaces E * √√|NumberField.discr E| *
    volÔ E ^ 𝔰.k

/-! ### The maps between the groups, and terms -/

/-- There are finitely many classes. -/
instance instFintypeClasses : Fintype S.Classes :=
  haveI : Finite S.Classes := HasFiniteType.finite_classes
  ofFinite S.Classes

/-! ### Boxes, Bessel kernels, dimensions and second moments -/

/-- The number of classes times the number of index tuples of the Bessel systems: the dimension of
the space of source forms. -/
def sourceDim : ℕ := Fintype.card S.Classes * Fintype.card S.BesselCoord

/-- The real number `sourceDim`² / (`besselDegree` · mass), with the mass `New.mass` of the genus of
the standard lattice of rank dim V. -/
def mainSecondMoment : ℝ := S.sourceDim ^ 2 / (S.besselDegree * mass E 𝔰.r)

/-- The number M^(fϱ(2k + 2ϱ + 1)), with k = |κ| and f the number of infinite places of E: the order
of the reduction of the integral points of 𝖴. -/
abbrev unipotentOrder : ℕ := S.M ^ (numInfPlaces E * (𝔰.ϱ * (2 * 𝔰.k + 2 * 𝔰.ϱ + 1)))

/-- The constant a_* = |R̄₀| · M^(fϱ(2k + 2ϱ + 1)) · (number of classes) · c_S, with R̄₀ the image
in `ResidueGL` of the Bessel subgroup, c_S = `siegelConst`, k = |κ|, f the number of infinite
places. -/
def scaledSiegelConst : ℝ :=
  Nat.card (S.reducedImage besselS) * S.unipotentOrder * Fintype.card S.Classes * S.siegelConst

/-- The real number |R̄₀| · `sourceDim`, where R̄₀ is the image of the Bessel subgroup in
`ResidueGL`. -/
def identitySecondMoment : ℝ := Nat.card (S.reducedImage besselS) * S.sourceDim

/-! ### The standing hypotheses -/

/-- The standing hypotheses: `sourceLevel` is the preimage of K(M), `reduction` is onto, and size
inequalities hold between b, M and ϖ, κ_v, N, the constant `scaledSiegelConst`, the second moments,
the number of Bessel coordinates and an index. -/
class IsAdmissible : Prop where
  /-- The level is the preimage in U(X₀) of the principal congruence subgroup K(M). -/
  sourceLevel_eq : S.sourceLevel = S.principalLevel.comap S.inclHFin
  /-- Reduction at the chosen places maps `latticeStabilizer` onto `ResidueGL`. -/
  reduction_surjective : Function.Surjective S.reduction
  /-- |ϖ| ≤ b at every infinite place. -/
  norm_deltaE_le (v : InfinitePlace E) : ‖Φ v S.deltaE.val‖ ≤ S.b
  /-- 1 ≤ |κ_v| at every infinite place v. -/
  one_le_abs_realM (v : InfinitePlace E) : 1 ≤ |S.realM v|
  /-- |κ_v| ≤ b²³ at every infinite place v. -/
  abs_realM_le (v : InfinitePlace E) : |S.realM v| ≤ S.b ^ 23
  /-- N ≤ b^(60(ϱ + 1)). -/
  N_le : S.N ≤ S.b ^ (60 * 𝔰.n)
  /-- The ratio of `mainSecondMoment` to `identitySecondMoment` is at least b^(11 k f). -/
  mul_identitySecondMoment_le : S.b ^ (11 * (𝔰.k * numInfPlaces E)) * S.identitySecondMoment ≤
    S.mainSecondMoment
  /-- The ratio of `mainSecondMoment` to `identitySecondMoment` is at most (M / b⁶)^(k f). -/
  mainSecondMoment_le : S.mainSecondMoment ≤ (S.M / S.b ^ 6) ^ (𝔰.k * numInfPlaces E) *
    S.identitySecondMoment
  /-- The tensor product of the Bessel systems has at most b^(2 k f) coordinates. -/
  card_besselCoord_le : Fintype.card S.BesselCoord ≤ S.b ^ (2 * 𝔰.k * numInfPlaces E)
  /-- In the stabiliser `stdLevel E κ` of the standard lattice of X₀, the elements that `inclHFin`
  maps into `latticeStabilizer` form a subgroup whose index (0 if infinite) is at least (N^k /
  b)^f. -/
  le_relIndex :
      (S.N ^ 𝔰.k / S.b) ^ numInfPlaces E ≤ (S.latticeStabilizer.comap S.inclHFin).relIndex
        (stdLevel E 𝔰.κ)
  /-- `scaledSiegelConst` is at most (1 + b⁻⁹) times the product of `mainSecondMoment`,
  `besselDegree`, the f-th power of `openCellConst`, vol(Ô)^(−(ϱ+1)) and the square of the quotient
  of `unipotentCovolume` · Λ by the number of Bessel coordinates. -/
  scaledSiegelConst_le :
      S.scaledSiegelConst ≤
        (1 + S.b⁻¹ ^ 9) * S.mainSecondMoment * S.besselDegree * 𝔰.openCellConst ^ numInfPlaces E /
          volÔ E ^ 𝔰.n * (S.unipotentCovolume * S.frameScaleProd / Fintype.card S.BesselCoord) ^ 2

/-! ### Discreteness, cutoffs and amplitudes -/

/-! ### Scales, Gram matrices and the covolume -/

/-! ### The level as a unit, and conditions on reductions and on sets of terms -/

export IsAdmissible (one_le_abs_realM abs_realM_le N_le)

end Filling

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.Box
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The box

Let `S : Filling E 𝔰` be admissible data for a CM field `E` and a shape `𝔰`, with `M = S.M` the
level and `b = S.b`. Consider the tuples of complex numbers, one for each infinite place, modulo
`M 𝓞_E`, and fix a measurable set `D` of representatives, each coordinate of each point of `D`
having modulus at most `b ^ 26`.

An archimedean point `y` is reduced if the entries above the diagonal of its triangular matrix
`S.ratTriangle y` lie in `D`. It is boxed if it is reduced and lies in the cut at every place `v`,
that is, `besselLength (y v) ≤ b ^ (6 n + 2)`, where `n = 𝔰.n = 𝔰.ϱ + 1`.

Notions from other files:
* `frameVector z a`: for `z` in `𝔰.G₁`, the image of the `a`-th frame vector under `z⁻¹`;
  `orthoFrame z` is the result of the Gram–Schmidt process on these vectors.
* `gramSchmidtMatrix z`: the unitriangular matrix of the coefficients of `frameVector z` in
  `orthoFrame z`; `S.ratTriangle` reads it in the rational frame.
* `besselLength z`: the infimum of `‖s * z‖ + 1` over `s` in the Bessel subgroup.
* `frameBox r`: the points at which all frame vectors have length at most `r`.

## Main definitions and results

* `New.Filling.exists_isResidueDomain`: such a set `D` exists.
* `New.Filling.boxedPoints`: the boxed points.
* `New.Filling.mul_mem_boxedPoints_iff`: invariance under the unipotent elements fixing the frame.
* `New.Filling.mem_frameBox_of_mem_boxedPoints`: at a boxed point the frame vectors have length at
  most `b ^ (37 n)`.
-/

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.ENNReal

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
  {D : Set (InfinitePlace E → ℂ)}

/-- Let `S : Filling E 𝔰`, the data of the filling theorem, satisfy the standing hypotheses
`S.IsAdmissible`. For `r ≥ 0` and a tuple `w` over the infinite places, only finitely many `l` in
`S.levelMultiples` make all coordinates of `l + w` have modulus at most `r`. Here `S.levelMultiples`
is the set of tuples `M x`, where `x` is an integer of `E` and `M = S.M` is the level. -/
lemma finite_setOf_levelMultiples_add_le [S.IsAdmissible] {r : ℝ} (hr : 0 ≤ r)
    (w : InfinitePlace E → ℂ) :
    {l : S.levelMultiples | ∀ v : InfinitePlace E, ‖(l.val + w) v‖ ≤ r}.Finite := by
  have h_integer (l : S.levelMultiples) :
      ∃ x : 𝓞 E, (fun v : InfinitePlace E ↦ Φ v (S.M * (x : E))) = l.val :=
    mem_levelMultiples.1 l.property
  choose x hx using h_integer
  let A : Set S.levelMultiples := {l | ∀ v : InfinitePlace E, ‖(l.val + w) v‖ ≤ r}
  let f (l : S.levelMultiples) (_ : Unit) : E := S.M * (x l : E)
  have h_bound : ∀ l ∈ A, ∀ i : Unit,
      IsIntegral ℤ (f l i) ∧ ∀ v : InfinitePlace E, ‖Φ v (f l i)‖ ≤ r + ‖w‖ := by
    refine fun l hl i ↦ ⟨(isIntegral_natCast _).mul (x l).isIntegral_coe, fun v ↦ ?_⟩
    change ‖Φ v (S.M * (x l : E))‖ ≤ r + ‖w‖
    rw [congrFun (hx l) v, ← add_sub_cancel_right (l.val v) (w v)]
    exact norm_sub_le_of_le (hl v) (norm_le_pi_norm w v)
  have h_inj : InjOn f A := by
    intro l _ l' _ h_eq
    have h_mul : S.M * (x l : E) = S.M * (x l' : E) := congrFun h_eq ()
    ext1
    rw [← hx l, ← hx l', h_mul]
  have h_lt_top : (A.encard : ℝ≥0∞) < ⊤ :=
    (encard_le_of_isIntegral_norm_le f (by positivity) h_bound h_inj).trans_lt ofReal_lt_top
  exact encard_lt_top_iff.1 (mod_cast h_lt_top)

variable (S) in
/-- Let `S : Filling E 𝔰`, the data of the filling theorem over `E`, satisfy the standing hypotheses
`S.IsAdmissible`, which bound the data by powers of `b = S.b`. Then there is a set `D` with
`S.IsResidueDomain D`: a measurable set of representatives for the tuples of complex numbers, one
for each infinite place, modulo `M 𝓞_E`. -/
lemma exists_isResidueDomain [S.IsAdmissible] :
    ∃ D : Set (InfinitePlace E → ℂ), S.IsResidueDomain D := by
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have : Countable (𝓞 E) := RingOfIntegers.coe_injective.countable
  have : Countable S.levelMultiples := (countable_range _).to_subtype
  let B : Set (InfinitePlace E → ℂ) :=
    {w : InfinitePlace E → ℂ | ∀ v : InfinitePlace E, ‖w v‖ ≤ S.b ^ 26}
  -- Every tuple is within `M (2 f) ^ 2 |ϖ| ≤ b ^ 26` of a tuple in `S.levelMultiples`, where
  -- `M = S.M` is the level, `ϖ = S.deltaE` and `f = numInfPlaces E`.
  have h_nonempty (w : InfinitePlace E → ℂ) : ∃ l : S.levelMultiples, l.val + w ∈ B := by
    have h_ne : S.deltaE ≠ 0 := mod_cast S.deltaE_ne_zero
    have h_different : S.deltaE ∈ differentIdeal ℤ (𝓞 E) := by simp [S.span_deltaE]
    obtain ⟨a, ha_int, ha_near⟩ : ∃ a : E, 0 - algebraMap E (𝔸f E) a ∈ Ô E ∧
        ∀ v : InfinitePlace E, ‖-w v / S.M - Φ v a‖ ≤ (2 * numInfPlaces E) ^ 2 * ‖Φ v S.deltaE‖ :=
      exists_principal_near_of_mem_differentIdeal h_ne h_different (fun v ↦ -w v / S.M) 0
    rw [zero_sub, neg_mem_iff, algebraMap_mem_Ô] at ha_int
    let l : S.levelMultiples :=
      ⟨fun v ↦ Φ v (S.M * a), mem_levelMultiples.2 ⟨⟨a, ha_int⟩, rfl⟩⟩
    refine ⟨l, fun v ↦ ?_⟩
    have hM_ne : (S.M : ℂ) ≠ 0 := by simp [Nat.Prime.ne_zero]
    have h_places : 2 * (numInfPlaces E : ℝ) ≤ S.b := by linarith [S.numInfPlaces_le_div]
    calc ‖Φ v (S.M * a) + w v‖ = ‖(S.M : ℂ)‖ * ‖-w v / S.M - Φ v a‖ := by
          rw [← norm_mul, ← norm_neg, map_mul, map_natCast]
          congr 1
          field
      _ ≤ S.b ^ 23 * (S.b ^ 2 * S.b) := by
          grw [ha_near, RCLike.norm_natCast, M_le_b_pow, IsAdmissible.norm_deltaE_le, h_places]
      _ = S.b ^ 26 := by ring
  -- Only finitely many integers have bounded conjugates.
  have h_finite (w : InfinitePlace E → ℂ) : {l : S.levelMultiples | l.val + w ∈ B}.Finite :=
    finite_setOf_levelMultiples_add_le (by positivity) w
  have hB : MeasurableSet B := by measurability
  obtain ⟨D, hDB, hD_meas, hD⟩ : ∃ D ⊆ B, MeasurableSet D ∧
      ∀ w : InfinitePlace E → ℂ, ∃! l : S.levelMultiples, l.val + w ∈ D :=
    exists_measurableSet_existsUnique_add_mem S.levelMultiples hB h_nonempty h_finite
  exact ⟨D, { measurableSet := hD_meas, norm_le := fun w v hw ↦ hDB hw v,
              existsUnique_add_mem := hD }⟩

/-- At an infinite place `v` the scale `S.basisScale v` of the normalised basis is
`κ_v ^ (ϱ - a) / √N` at the `a`-th frame vector `𝔰.besselFrame a`. Here `ϱ = 𝔰.ϱ` is the number of
hyperbolic planes, `N = S.N` is the prime of the data, and `κ_v = S.realM v` is the real number
`S.M * Φ v S.deltaE / (2 π i)`. For admissible `S` one has `1 ≤ |κ_v|`, so the scale does not grow
along the frame: for `a ≤ b` the scale at `b` divided by the scale at `a` has modulus at most
one. -/
lemma norm_basisScale_div_le_one [S.IsAdmissible] (v : InfinitePlace E) {a b : Fin (𝔰.ϱ + 1)}
    (hab : a ≤ b) :
    ‖S.basisScale v (𝔰.besselFrame b) / S.basisScale v (𝔰.besselFrame a)‖ ≤ 1 := by
  simp only [basisScale_besselFrame, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have h_pow : |S.realM v| ^ (𝔰.ϱ - (b : ℕ)) ≤ |S.realM v| ^ (𝔰.ϱ - (a : ℕ)) :=
    pow_le_pow_right₀ (IsAdmissible.one_le_abs_realM v) (Nat.sub_le_sub_left hab 𝔰.ϱ)
  refine div_le_one_of_le₀ ?_ (by positivity)
  gcongr

/-- Let `S` be admissible and `D` a measurable set of representatives modulo `S.M 𝓞_E` whose points
have modulus at most `S.b ^ 26` at every place. If `y` is reduced for `D`, that is, the entries
above the diagonal of `S.ratTriangle y` lie in `D`, then all entries of `gramSchmidtMatrix (y v)`
have modulus at most `S.b ^ 26`. -/
lemma IsResidueDomain.norm_gramSchmidtMatrix_le [S.IsAdmissible] (hD : S.IsResidueDomain D)
    {y : InfinitePlace E → 𝔰.G₁} (hy : y ∈ S.reducedPoints D) (v : InfinitePlace E)
    (a b : Fin (𝔰.ϱ + 1)) : ‖gramSchmidtMatrix (y v) a b‖ ≤ S.b ^ 26 := by
  have h_scale : gramSchmidtMatrix (y v) a b = S.ratTriangle y a b v *
      (S.basisScale v (𝔰.besselFrame b) / S.basisScale v (𝔰.besselFrame a)) := by
    rw [ratTriangle, mul_assoc, div_mul_div_cancel₀ (S.basisScale_ne_zero v _),
      div_self (S.basisScale_ne_zero v _), mul_one]
  rw [h_scale]
  obtain hab | rfl | hba : a < b ∨ a = b ∨ b < a := lt_trichotomy a b
  · grw [norm_mul, norm_basisScale_div_le_one v hab.le, mul_one, hD.norm_le _ v (hy a b hab)]
  · simp [ratTriangle_eq_one_apply_of_le y le_rfl, one_le_pow₀ S.one_le_b]
  · simp [ratTriangle_eq_one_apply_of_le y hba.le, hba.ne',
    pow_nonneg (zero_le_one.trans S.one_le_b)]

/-- Let `S` be admissible, let `D` be a measurable set of representatives modulo `S.M 𝓞_E`, the
points of `D` having modulus at most `S.b ^ 26` at every place, and let `y` be reduced for `D`: the
entries of the triangular matrix `S.ratTriangle y` above the diagonal lie in `D`. Then at every
infinite place `v` the point `y v` is in the `frameBox` of radius
`S.b ^ 27 * besselLength (y v)`. -/
lemma IsResidueDomain.mem_frameBox [S.IsAdmissible] (hD : S.IsResidueDomain D)
    {y : InfinitePlace E → 𝔰.G₁} (hy : y ∈ S.reducedPoints D) (v : InfinitePlace E) :
    y v ∈ frameBox (S.b ^ 27 * besselLength (y v)) := by
  -- A frame vector is a sum of `ϱ + 1 ≤ b` orthogonal vectors, each no longer than the Bessel
  -- length, with coefficients of modulus at most `b ^ 26`.
  intro (l : Fin (𝔰.ϱ + 1))
  show ‖frameVector (y v) l‖ ≤ S.b ^ 27 * besselLength (y v)
  have hb_pos : 0 < S.b := zero_lt_one.trans_le S.one_le_b
  have h_besselLength_nonneg : 0 ≤ besselLength (y v) := besselLength_nonneg (y v)
  have h_term (a : Fin (𝔰.ϱ + 1)) :
      ‖gramSchmidtMatrix (y v) a l • orthoFrame (y v) a‖ ≤ S.b ^ 26 * besselLength (y v) := by
    have h_ortho : ‖orthoFrame (y v) a‖ ≤ besselLength (y v) :=
      (norm_orthoFrame_mem_Icc (y v) a le_rfl).right
    grw [norm_smul, hD.norm_gramSchmidtMatrix_le hy, h_ortho]
  calc ‖frameVector (y v) l‖
    _ = ‖∑ a : Fin (𝔰.ϱ + 1), gramSchmidtMatrix (y v) a l • orthoFrame (y v) a‖ := by
      rw [← frameVector_eq_sum_orthoFrame]
    _ ≤ ∑ _ : Fin (𝔰.ϱ + 1), S.b ^ 26 * besselLength (y v) :=
      norm_sum_le_of_le _ fun a _ ↦ h_term a
    _ = ↑(𝔰.ϱ + 1) * (S.b ^ 26 * besselLength (y v)) := by simp
    _ ≤ S.b * (S.b ^ 26 * besselLength (y v)) := by grw [S.succ_le_b]
    _ = S.b ^ 27 * besselLength (y v) := by ring

end New.Filling
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.BesselLevelStructure
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bessel data: level subgroup, Eichler maps and strong approximation for the unipotent group

The file works with filling data `S : New.Filling E 𝔰` and the unitary group `S.G` of the form
`T.splitGram`, where `T` is the middle Gram matrix, at rational points, finite adeles and
archimedean points. The middle space is X₀ ⊕ E z, with X₀ spanned by the basis vectors indexed by
`κ`. Write 𝖴 for the Bessel unipotent group `New.Shape.Form.besselU`. Write H for
`New.Shape.Form.besselH`, the unitary group U(X₀), acting only on the basis vectors indexed by `κ`.
Write `New.Shape.Form.besselS` for the group they generate. Write σ = `New.simpleRootSum` for the
sum of the entries just above the diagonal on the frame. The level is `S.M = p₀ p₁` with
`pᵢ = S.levelPrime i`, and `S.chosenPlaces i` are the chosen places of norm `pᵢ`. K(M) is
`S.principalLevel`. For a class c, h_c = `S.classRep c` is its representative in H. For classes c,
d, `S.translateByClassReps c d γ` is h_c⁻¹ γ h_d, and `S.termsOver c s d` is the set of rational γ
with `S.translateByClassReps c d γ` integral of reduction s.

## Main definitions and results

* `New.Filling.besselFn_adelicToInf_mul_eq_prod_wave_smul`, `New.Filling.besselFn_ratToInf_mul`: how
  the Bessel function `New.Filling.besselFn` transforms under left translation by `𝖴`.
* `New.exists_mem_besselU_eq_eichlerMap`: for a hermitian invertible form, if x is a combination of
  the frame vectors of index below a and v is orthogonal to these vectors, then the Eichler map
  along x and v, with ς = τ h(v, v), lies in the unipotent group `New.Shape.Form.besselU`; the lemma
  also computes its `New.simpleRootSum`.
* `New.besselU_dense`, `New.Filling.exists_besselU_approx`: strong approximation for 𝖴.
* `New.Filling.mem_reducedImage_besselU_iff_exists_termsOver`,
  `New.Filling.prod_wave_eq_star_unipotentChar`: the rational points of 𝖴 that are integral for a
  class map onto the reduction of the integral points of 𝖴(𝔸_f), and on them the character at
  infinity is the conjugate of the finite character at an integral point with the same reduction.
* `New.Filling.exists_besselS_mem_termsOver`: each reduction `s` of an integral element of
  `New.Shape.Form.besselS` is reached from each class c by a rational element of
  `New.Shape.Form.besselS`.

Notions from other files:
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.
* `New.Filling.selfDualChar`: The additive character x ↦ ψ_f(−x/ϖ) of the finite adeles.
* `New.Filling.IsAdmissible`: The standing hypotheses on the data: among them, `sourceLevel` is the
  preimage of K(M), `reduction` is onto, and some size inequalities hold.
* `S.GFin`: The finite adelic points of the unitary group in the lattice basis.
* `New.Filling.unipotentChar`: The value of the additive character `S.selfDualChar` at M⁻¹ σ(u),
  where σ(u) = `New.simpleRootSum u` sums the entries of u at the simple roots.

## Relation to the literature

See `Lib.DiscreteSeries.Bruhat.FloorGroups` for sources.
-/

noncomputable section

/-!
## Bessel groups at rational, finite adelic and archimedean points

* `New.Filling.termsOver.mul`, `New.Filling.termsOver.inv`: the sets `New.Filling.termsOver` compose
  like a groupoid.
* `New.Filling.prod_wave_simpleRootSum_adelicToInf`, `New.Filling.prod_wave_simpleRootSum_ratToInf`:
  the character of `𝖴` at infinity in terms of the finite character.
-/

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.GRHReadable.Circle _root_.Circle _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.Prod _root_.GRHReadable.New.Floors.FloorGroups

variable {E : Type} [Field E] [CMType E]
  {𝔰 : Shape} {S : Filling E 𝔰} {R R' : Type} [CommRing R] [CommRing R']

attribute [local aesop simp] selfDualChar ideleM splitGram middleGram latticeMiddleGram
  besselLatticeBasis BesselIndex.level

/-! ### Change of ring and of basis in the Bessel groups -/

/-- A ring homomorphism carries the Gram matrix in the lattice basis over `R` to the one over
`R'`: `S.latticeMiddle R` is the middle block of this matrix and `splitGram` the whole matrix. -/
lemma map_splitGram_latticeMiddle (f : R →+* R') :
    (S.latticeMiddle R).splitGram.map f = (S.latticeMiddle R').splitGram := by
  aesop (add simp [fromBlocks_map, fromCols_map, fromRows_map])

/-- The rational Gram matrix `S.ratMiddle E` of the middle space is hermitian and invertible. -/
instance instIsHermitianUnitMiddleIndexRatMiddle : Floors.IsHermitianUnit (S.ratMiddle E) where
  conjTranspose_eq := by aesop (add simp fromBlocks_conjTranspose)
  isUnit := by simp [isUnit_iff_isUnit_det, middleGram, Nat.Prime.ne_zero]

/-! ### The unipotent transformation law -/

end New.Filling

/-!
## Unimodularity of the lattice form and Eichler maps in 𝖴

Matrix computations for the form `T.splitGram` of `ϱ` hyperbolic planes and a middle space with Gram
matrix `T`, over a commutative ring with involution.

The basis is `e₁, …, e_ϱ`, a basis of the middle space ending in `z`, and `e*₁, …, e*_ϱ`. The frame
is `f = (e₁, …, e_ϱ, z)`, and `h(x, y)` is `xᴴ J y`.
-/

/-!
## The idele M, the self-dual character and the level subgroup K(M)

The global data `S` are translated into the terms of the abstract local theory over the pair
`Ô E ⊆ 𝔸f E` of integral and all finite adeles.
-/

/-!
## Strong approximation for 𝖴, rational terms of given reduction, and freeness

* `New.Filling.unipotentChar_eq_of_mem_principalLevel`,
  `New.Filling.exists_rat_approx_unipotentChar_eq`: approximation keeps the character
  `S.unipotentChar`.
-/

end
end GRHReadable
end


