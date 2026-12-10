-- Prove2me | Definitions.hex_3e.hex_5d.Def_GRHReadableT098
-- name    : GRHReadableT098
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:31:50.148155+00:00
-- url     : https://prove2.me/theorems/3e5d68fb-df2b-506e-8807-2ecc57d02736
-- title:
--   Definitions bundle GRHReadableT098 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 87 declarations of that development: 22 definitions, 6 inductive types or structures, 3 instances and 56 theorems. The definitions and types are `GRHReadable.New.Filling.IsKernelExtension`, `GRHReadable.New.Filling.IsLatticeOfRank`, `GRHReadable.New.Filling.discriminant`, `GRHReadable.New.Filling.saturatedLattice`, `GRHReadable.New.Filling.sublatticeDiscriminant`, `GRHReadable.New.Filling.sublatticeIndex`, `GRHReadable.New.Filling.submoduleZeta`, `GRHReadable.New.GaloisRep.AvatarCompatAt`, `GRHReadable.New.GaloisRep.IsQuadraticStep`, `GRHReadable.New.GaloisRep.IsStepOfLocalChar`, `GRHReadable.New.GaloisRep.IsTraceLimit`, `GRHReadable.New.GaloisRep.tateTwistHom`, `GRHReadable.New.GaloisRep.twistPairing`, `GRHReadable.New.HasSemiprimeSpan`, `GRHReadable.New.Lift.Chart.IsRadiusFactorization`, `GRHReadable.New.Period.IsCrystallineUpTo`, `GRHReadable.New.Period.IsFiniteGroupRingQuotient`, `GRHReadable.New.Period.applyVec`, `GRHReadable.New.Period.groupRingHom`, `GRHReadable.New.Period.jumpProjector`, `GRHReadable.New.Period.viaGroupRing`, `GRHReadable.New.QZChar.ideleChar`, `GRHReadable.New.QZChar.stepField`, `GRHReadable.New.QZChar.symmetrise`, `GRHReadable.New.Selmer.IsLatticeIn`, `GRHReadable.New.finHeadWeight`, `GRHReadable.New.piMatrixUnit`, `GRHReadable.New.twistByChar`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.ClassField.Grunwald`, `Lib.GLn.SchurModule.Polarisation`, `Lib.GaloisRep.Main.QuadraticStep`, `Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations`, `Lib.PadicHodge.Characters`, `Lib.PadicHodge.Kisin.PeriodMatrixBasis`, `Lib.PadicHodge.Kisin.PeriodMatrixFrame`, `Lib.PadicHodge.Limit.CrystallineLimit`, `Lib.PadicHodge.Limit.TraceLimit`, `Lib.PadicHodge.RadiusLemma`, `Lib.Weil.Unramified.SplitHecke`, `New.Spanning.RemainingTerms.Discriminants`, `New.Spanning.RemainingTerms.SiegelLemma`, `New.Spanning.Unfolding.BesselLevelStructure`.
--
--   **Imports.** It imports the bundles `GRHReadableT076`, `GRHReadableT077`, `GRHReadableT078`, `GRHReadableT081`, `GRHReadableT083` and `GRHReadableT084` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT116`, `GRHReadableT117`, `GRHReadableT118`, `GRHReadableT123`, `GRHReadableT124` and `GRHReadableT125`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_33.hex_a3.Def_GRHReadableT076
import Definitions.hex_fb.hex_1a.Def_GRHReadableT077
import Definitions.hex_8b.hex_4a.Def_GRHReadableT078
import Definitions.hex_9f.hex_cc.Def_GRHReadableT081
import Definitions.hex_35.hex_71.Def_GRHReadableT083
import Definitions.hex_7a.hex_66.Def_GRHReadableT084

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.SplitHecke
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Set end GRHReadable.Set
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

section SplitHecke

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.New.Gf _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.RingHom _root_.RingHom

variable {n A W W' E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E] [IsCMField E]
  [CommRing A] [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module A W']
  {w u : FinPlace E} (π : Representation A (Gf E n) W) {π' : Representation A (Gf E n) W'} {v : W}

variable {π} {σ : A →+* A}

/-! ### The operators on spherical vectors -/

/-- For a uniformiser `ϖ` of `E_w`, `n = i + j` and `v` spherical at the split place `w`: applying
`T_{w̄,i}` and then the scalar matrix `ϖ` embedded at `w` gives `T_{w,j} v`. -/
lemma heckeSplit_dual (hw : w.IsSplit) (i j : ℕ) (hv : v ∈ sphericalAt π w) {ϖ : (LocField w)ˣ}
    (hϖ : Valued.v ϖ.val = WithZero.exp (-1)) (hn : Fintype.card n = i + j) :
    π (ofSplitPlace hw (GeneralLinearGroup.scalar n ϖ)) (heckeSplit π hw.star i v) =
      heckeSplit π hw j v := by
  rw [heckeSplit_star hw i hv]
  exact heckeGL_dual ((mem_sphericalAt_iff hw).mp hv) hϖ hn

/-! ### Joint eigenvectors in a unitary representation -/

end SplitHecke

/-! ## The Hecke polynomial at a split place -/

/-!
## Spherical eigenvectors and adjoints of the Hecke polynomial

Eigenvectors of the `T_{w,i}` and of the Hecke polynomial, equivariant maps and adjoints.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Grunwald
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.New.SUnit end GRHReadable.New.SUnit
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Grunwald's theorem in prime degree and CM steps with prescribed local behaviour

The file studies continuous characters `χ : Γ → ℚ/ℤ` of absolute Galois groups `Γ = Gal(Ω/E)` (`Ω`
the algebraic closure; `New.EmbeddedNumberField E`: a number field with an embedding into `Ω`) of CM
fields `E` that are killed by a prime `p`, and the cyclic extensions of degree `p` they cut out.
Grunwald's theorem in prime degree produces such characters with prescribed local behaviour. If `E`
is stably unramified (here: `New.HasPrimitiveRoot5040 E`, a primitive 5040th root of unity lies in
`E`) and the symmetrised character is nonzero and kills inertia above `p`, the field cut out by the
symmetrised character is a step of degree `p` over `E`. Weil data lift to stably unramified CM
extensions `L` whose CM type restricts to that of `E` and whose relative different is prime to the
places fixed by conjugation. Together these results give a step of prime degree with Weil data and a
prescribed completion at a split place.

## Main definitions and results

* `New.grunwald`: a character of the finite ideles of a totally complex field, killed by `p`, agrees
  with a Galois character killed by `p` at finitely many given places, and on the units at every
  place whose norm is not prime.
* `New.QZChar.symmetrise`, `New.QZChar.abelianLift_symmetrise`: for a CM field, the character
  `g ↦ χ g + χ (gᶜ)`; on the Artin symbol of an idele `a` it is `χ a + χ (star a)`.
* `New.QZChar.stepField`: the fixed field of the kernel of `New.QZChar.symmetrise χ`. Instances show
  that it is CM, that a CM type of `E` extends to it (`New.CMTypeOver`) and that it inherits
  `New.HasPrimitiveRoot5040`.
* `New.isStep_stepField`: it is a step of degree `p` over `E` if `New.HasPrimitiveRoot5040 E` holds,
  `χ` is killed by a prime `p`, and `New.QZChar.symmetrise χ` is not zero and kills inertia above
  `p`.
* `New.nonempty_weilData_of_not_dvd_differentIdeal`: if `L` also satisfies
  `New.HasPrimitiveRoot5040`, then `L` has Weil data; in the construction `j` stays, `υ` is composed
  with the norm, and a new idele absorbs the relative different, which is assumed prime to the
  places fixed by conjugation.
* `New.GaloisRep.exists_isStepOfLocalChar`, `New.GaloisRep.exists_step_of_local_char`: given a split
  place `w` below `A` and a nontrivial tame character `χ` of `E_wˣ` killed by a prime `p`, a step
  `E' / E` of degree `p`, again with Weil data, cut out by the symmetrisation of a Galois character
  `ν` that is trivial at `w` and has symmetrisation `χ` there; the only place of `E'` above `w` is
  split and lies under `A`.

Notions from other files:
* `New.locIdele`: The homomorphism sending x ∈ K_v^× to the finite idele with component x at v and 1
  elsewhere; `New.ideleAt v` takes the component at v.
* `New.CMTypeOver`: a CM type of L that restricts to the given CM type of E; the embedding chosen at
  a place extends the one chosen at the place below.
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.

## Relation to the literature

Known result: Grunwald–Wang theorem in prime exponent. It is proved over a totally complex field,
and the character also agrees with the given one on units at all primes of degree above one. It
yields a CM extension of prime degree with prescribed tame completion at a split place. Source:
Artin–Tate, Class Field Theory (1968), ch. X; S. Wang, Grunwald–Wang theorem, an effective version,
arXiv 1401.0389 (2014).

See also `Lib.Weil.MixedModel.ZeroTerm`.
-/

namespace New

/-!
## Grunwald's theorem in prime degree and the symmetrised character

`New.QZChar Γ` is the group of continuous characters `Γ → ℚ/ℤ`, `New.QZChar.abelianLift χ` the
induced map on `Γ^ab` (written multiplicatively), `New.artinMap` the global Artin map on finite
ideles.
-/

section Grunwald

open _root_.NumberField _root_.QuotientGroup _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.QZChar _root_.Valued _root_.GRHReadable.New.QZ _root_.Algebra _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.New.SUnit _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.Fact

variable {E : Type} [Field E] [NumberField E] [Algebra E Ω]

variable [IsCMField E] (χ : QZChar Gal(Ω/E))

/-- For a character `χ` of the absolute Galois group of a CM field, the character
`g ↦ χ g + χ (gᶜ)`, where `gᶜ` is the conjugate of `g` by complex conjugation (`New.conjGal`). -/
noncomputable abbrev QZChar.symmetrise : ↥(QZChar Gal(Ω/E)) :=
  χ + comap ⟨conjGal, continuous_conjGal⟩ χ

/-- For a `ℚ/ℤ`-valued character `χ` of `Gal(Ω/E)`, the character `exp (2πi χ ∘ Art)` of the
finite ideles of `E`. -/
noncomputable abbrev QZChar.ideleChar : (𝔸f E)ˣ →* ℂˣ :=
  expUnit.comp ((abelianLift χ).comp (artinMap Gal(Ω/E)))

end Grunwald

/-!
## The CM field cut out by the symmetrised character, and when it is a step

`New.HasPrimitiveRoot5040 E`: `E` contains a primitive root of unity of order `5040`.
`New.IsStep E' μ`: among other things `[E' : E]` is prime and `μ (z z̄) = 1` exactly when `z` is a
norm from `E'` times an element of `Eˣ`.
-/

section StepField

open _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Algebra _root_.Ideal.Algebra _root_.NumberField.ComplexEmbedding _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.QZ _root_.FractionalIdeal _root_.RingOfIntegers _root_.NumberField.RingOfIntegers

variable {E : Type} [Field E] [EmbeddedNumberField E]

section

variable [IsCMField E] (χ : QZChar Gal(Ω/E))

/-- The extension of the CM field `E` inside `Ω` cut out by the character `g ↦ χ g + χ (gᶜ)`, that
is, the fixed field of its kernel. -/
noncomputable abbrev QZChar.stepField : IntermediateField E Ω := fixedFieldOf (ker (symmetrise χ))

/-- The field `New.QZChar.stepField χ` is a CM field: the complex conjugation `cmConj` of `Ω` maps
it to itself and restricts on it to complex conjugation under every embedding into `ℂ`. -/
instance instIsCMFieldSubtypeΩMemIntermediateFieldStepField : IsCMField (stepField χ) := by
  refine isCMField_of_forall_exists_conj E fun y ↦ ⟨⟨cmConj y, fun g ↦ ?_⟩, fun φ ↦ ?_⟩
  · -- `cmConj y` is fixed by `g`, since `y` is fixed by `conjGal g`, which is again in the kernel
    have h_conj : conjGal g.val ∈ ker (symmetrise χ) := by
      have hg_ker : χ.val g.val + χ.val (conjGal g.val) = 0 := g.prop
      show χ.val (conjGal g.val) + χ.val (conjGal (conjGal g.val)) = 0
      rwa [conjGal_conjGal, add_comm]
    have h_fix : conjGal g.val • (y : Ω) = y := y.prop ⟨conjGal g.val, h_conj⟩
    -- `conjGal g` acts as `cmConj ∘ g ∘ cmConj`
    have h_conjGal_smul : conjGal g.val • (y : Ω) = cmConj (g.val • cmConj (y : Ω)) := rfl
    show g.val • cmConj (y : Ω) = cmConj (y : Ω)
    rw [← cmConj_cmConj (g.val • cmConj (y : Ω)), ← h_conjGal_smul, h_fix]
  · -- Extend `φ` to `J` on `Ω`. Then `J ∘ cmConj` and the conjugate of `J` agree on `E`, so they
    -- differ by some `g`. As `conjGal g * g = 1`, this `g` lies in the kernel and fixes `y`.
    rw [← lift_comp_algebraMap Ω φ]
    let J : Ω →+* ℂ := lift Ω φ
    have h_agree : (J.comp cmConj).comp (algebraMap E Ω) = (star J).comp (algebraMap E Ω) := by
      ext e
      simpa using map_star_complex (J.comp _) _
    obtain ⟨g, hg⟩ : ∃ g : Gal(Ω/E), ∀ x : Ω, J.comp cmConj (g • x) = star J x :=
      exists_apply_smul_eq_of_comp_algebraMap_eq _ (J.comp cmConj) (star J) h_agree
    -- by `hg` at `cmConj (g • x)` and at `x`, `J` agrees at `(conjGal g * g) • x` and at `x`
    have h_inv : conjGal g * g = 1 := by
      ext x
      have hg_x := hg x
      have hg_conj := hg (cmConj (g • x))
      simp_all [← J.injective.eq_iff, conjGal]
    have hg_ker : g ∈ ker (symmetrise χ) := map_mul_eq_one (toHom χ) (mul_eq_one_symm h_inv)
    have h_fix : g • (y : Ω) = y := y.prop ⟨g, hg_ker⟩
    have h_conj_emb : J.comp cmConj (g • (y : Ω)) = star J (y : Ω) := hg y
    rwa [h_fix] at h_conj_emb

end

open scoped _root_.Classical in
open _root_.NumberField.InfinitePlace in
/-- A CM type of `E` extends to `New.QZChar.stepField χ`: at each infinite place take the embedding
whose restriction to `E` is the embedding chosen at the place below. -/
noncomputable instance instCMTypeOverSubtypeΩMemIntermediateFieldStepField [CMType E] (χ : QZChar Gal(Ω/E)) : CMTypeOver E (stepField χ) where
  -- Of the two embeddings at `u`, take the one that restricts to the chosen embedding below.
  Φ u :=
    let e : stepField χ →+* ℂ := u.embedding
    if e.comp (algebraMap E (stepField χ)) = Φ (u.comap (algebraMap E (stepField χ))) then
      e
    else
      star e
  mk_Φ := by aesop
  eq_chosen_iff := by grind [embedding_mk_eq, Φ_mk_eq_or_star_eq, comap_mk, conjugate_comp,
    star_star]

end StepField

end New

/-!
## Lifting Weil data to CM extensions unramified at non-split places

Weil data (`New.WeilData E`) on a CM field `E` consist of an element `j = -j̄` with positive
imaginary part under the CM type `Φ` and with `(1 - j⁻¹) / 2` integral, a finite idele `α` such that
`j α ᾱ` generates the inverse different, and a splitting character `υ` (`New.SplittingChar`) that is
`-1` at the uniformisers of the places fixed by conjugation.
-/

/-! ## A CM step of prime degree with prescribed completion at a split place -/

section GrunwaldStep

open _root_.GRHReadable.New _root_.NumberField _root_.Valued _root_.GRHReadable.New.QZChar

/-- Let `A` be a place of the algebraic closure `Ω` (a valuation subring), `w` a finite place of
`E`, `χ` a character of `E_wˣ` (`LocField w`) with values in `ℚ/ℤ`, `ν` a Galois character of `E`
with `E' = stepField ν` the fixed field of the kernel of `symmetrise ν`, and `u` a finite place of
`E'`. The predicate says that `E' / E` is a step (`New.IsStep`: CM, Galois of prime degree, an
integer of trace `1`, for `ideleChar ν = exp (2πi ν ∘ Art)`) of degree `p` and `E'` has Weil data,
that `u` is split, lies below `A` and is the only place of `E'` above `w`, and that under the local
Artin map at `w` the character `ν` is trivial and `symmetrise ν` is `χ`. -/
structure New.GaloisRep.IsStepOfLocalChar {E : Type} [Field E] [EmbeddedNumberField E] [CMType E]
    {w : FinPlace E} (A : ClosurePlace) (χ : (LocField w)ˣ →* Multiplicative QZ) (p : ℕ)
    (ν : QZChar Gal(Ω/E)) (u : FinPlace (stepField ν)) : Prop where
  /-- The field `E'` has Weil data. -/
  nonempty_weilData : Nonempty (WeilData (stepField ν))
  /-- The extension `E' / E`, with the idele character of `ν`, is a step. -/
  isStep : IsStep (stepField ν) (ideleChar ν)
  /-- The extension `E' / E` has degree `p`. -/
  finrank_eq : Module.finrank E (stepField ν) = p
  /-- The place `u` is split. -/
  isSplit : u.IsSplit
  /-- The place `u` is the only place of `E'` above `w`. -/
  below_eq_iff (u' : FinPlace (stepField ν)) : u'.below E = w ↔ u' = u
  /-- The place `u` lies below `A`. -/
  isPlaceOver : IsPlaceOver A u
  /-- Under the local Artin map at `w`, the character `ν` is trivial. -/
  abelianLift_artinAt (x : (LocField w)ˣ) : abelianLift ν (artinAt Gal(Ω/E) w x) = 1
  /-- Under the local Artin map at `w`, the character `symmetrise ν` is `χ`. -/
  abelianLift_symmetrise_artinAt (x : (LocField w)ˣ) :
    abelianLift (symmetrise ν) (artinAt Gal(Ω/E) w x) = χ x

end GrunwaldStep
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.Polarisation
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.GL end GRHReadable.New.GL
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Irreducibility under U(n)^Φ, polarisation and averaging of determinant polynomials

The representations `New.conjWeylRep κ e` of the compact group U(n)^Φ are irreducible, and so is the
module `New.nablaFamily` of semi-invariant polynomials.

## Main definitions and results

* `New.span_conjWeylRep_eq_top`, `New.mem_span_rowSubst_unitary`: irreducibility under U(n)^Φ, for
  coordinate vectors and for semi-invariant polynomials.
* `New.exists_pairedDetProd_eq_sum_unitary`: for `card p < card n`, a product of determinants
  `det (η τ k * Y τ)` is a combination of unitary translates of one product of powers of minors,
  with coefficients independent of `Y`.
* `New.exists_forall_eq_mul_map_det_pow`: a linear form `M` that takes the unitary translates of a
  polynomial `q` in square matrices to `t * ∏ τ, det (u τ) ^ c τ` has
  `t = a * M (∏ τ, det (z τ) ^ c τ)`, with `a` depending only on `q` and `c`.

Notions from other files:
* `New.conjWeylRep κ e`: the action of U(n)^Φ on the coordinate vectors `WeylIndex n κ → ℂ` by the
  Schur matrices of the conjugate matrices, times the powers `e` of their determinants;
  `USign (1 : n → ℤˣ)` is the unitary group U(n).
* `New.nablaFamily`: the module of Borel semi-invariant polynomials in rows (τ,a), coloured by τ,
  whose weight has `κ τ h` columns of height `h` at τ, for the heights below |n_τ|.
* `New.rowSubst`: for matrices z_τ, the substitution f ↦ f(zy).
* `New.pairedDetProd`: the element ∏_τ ∏_k det(η_{τk} Y_τ) of a ℂ-algebra S, for n×p matrices Y_τ
  over S and complex p×n matrices η_{τk}.
* `New.Rows.variableMinor`: the minor det(x_{τ,i(a),j(b)}) of the matrix of variables at τ, in rows
  i and columns j.

## Relation to the literature

Irreducibility under U(n) is part of the known theory of the contravariant form on Weyl's lattice.
See `Lib.GLn.SchurModule.SchurNorm`.
-/

noncomputable section

/-!
## Irreducibility and polarisation of products of determinants

Let `card p < card n`. A product of `d τ` maximal minors of each `n × p` matrix of variables lies in
the module `New.nablaFamily` whose diagram at `τ` has `d τ` columns of height `card p`. This module
is irreducible under U(n)^Φ, so the unitary translates of one product of powers of minors span it.
-/

section Polarisation

open _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.Submodule _root_.Fintype _root_.ComplexOrder _root_.GRHReadable.New.GL

namespace New

variable {Φ n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n] {κ : Φ → ℕ → ℕ}

variable {p : Type} [Fintype p] [DecidableEq p] {ι : Φ → Type} [∀ τ : Φ, Fintype (ι τ)]

omit [DecidableEq Φ] [DecidableEq n] in
/-- Let `card p < card n` and let `Y τ` be the `n × p` matrix formed by the first `card p` columns
of the variables at `τ`, numbered by `equivFin p`. The product `pairedDetProd Y η` of the
`det (η τ k * Y τ)` lies in the module `New.nablaFamily` of Borel semi-invariants whose diagram at
`τ` has `card (ι τ)` columns of height `card p`. -/
lemma pairedDetProd_mem_nablaFamily (hp : card p < card n) (η : (τ : Φ) → ι τ → Matrix p n ℂ) :
    pairedDetProd (fun (τ : Φ) (i : n) (k : p) ↦ X (⟨τ, i⟩, (equivFin p k : ℕ))) η ∈
      nablaFamily ℂ (fun _ : Φ ↦ n) fun τ : Φ ↦ Pi.single (card p) (card (ι τ)) := by
  -- By the Cauchy–Binet formula each factor is a combination of maximal minors of `Y τ`.
  let Y (τ : Φ) (i : n) (k : p) : MatrixPoly (Σ _ : Φ, n) ℂ := X (⟨τ, i⟩, (equivFin p k : ℕ))
  have h_factor (τ : Φ) (c : Matrix p n ℂ) :
      (c.map (algebraMap ℂ (MatrixPoly (Σ _ : Φ, n) ℂ)) * of (Y τ)).det ∈
        nabla ℂ (Sigma.fst (β := fun _ : Φ ↦ n))
          (∑ i ∈ Finset.range (card p), Finsupp.single (τ, i) 1) := by
    have h_det : (c.map (algebraMap ℂ (MatrixPoly (Σ _ : Φ, n) ℂ)) * of (Y τ)).det =
        (of fun s t : Fin (card p) ↦ ∑ i : n, c.submatrix (equivFin p).symm id s i •
          X (R := ℂ) ((⟨τ, i⟩ : Σ _ : Φ, n), (t : ℕ))).det := by
      rw [← det_submatrix_equiv_self (equivFin p).symm]
      simp [Y, mul_apply, smul_eq_C_mul, Matrix.submatrix]
    rw [h_det, det_sum_smul_X]
    exact sum_mem fun I _ ↦ smul_mem _ _ (minor_mem_nabla fun _ ↦ rfl)
  have h_weight :
      diagramWeight (rankAt fun _ : Φ ↦ n) (fun τ : Φ ↦ Pi.single (card p) (card (ι τ))) =
        ∑ τ : Φ, ∑ _k : ι τ, ∑ i ∈ Finset.range (card p), Finsupp.single (τ, i) 1 := by
    simp [diagramWeight, Pi.single_apply, hp]
  rw [nablaFamily, h_weight]
  -- Semi-invariants multiply and their weights add.
  exact SetLike.prod_mem_graded _ _ _ fun τ _ ↦
    SetLike.prod_mem_graded _ _ _ fun k _ ↦ h_factor τ (η τ k)

end New

end Polarisation

/-!
## Averaging polynomials in square matrices

A tuple `u` of unitary matrices carries a polynomial `q (z)` to `q (uᵀ z)`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.QuadraticStep
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
namespace GRHReadable.New.decompGroup end GRHReadable.New.decompGroup
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Split places over ℚ(√−d) and quadratic steps with prescribed splitting

Let `K = ℚ(√-d)` (`New.QuadField` d, d ≡ 3 mod 4). For a CM field `E` containing `K`, we study the
places of `E` above split places of `K` prime to `d` (`New.GaloisRep.IsSplitPrimeToDisc`). For
stably unramified `E`, above each such place of `K` one can be chosen so that neither it nor its
conjugate equals one of two given places. We also construct a quadratic step `E'` over any stably
unramified CM field `E` (`New.HasPrimitiveRoot5040`: `E` contains a primitive 5040th root of unity).
The field `E'` contains `ℚ(√-D)` and has prescribed behaviour at the places over a given integer
`n`.

## Main definitions and results

* `New.GaloisRep.IsSplitPrimeToDisc.isSplit_of_below`: such a place differs from its complex
  conjugate.
* `New.GaloisRep.IsSplitPrimeToDisc.exists_place_above_ne`: if E satisfies
  `New.HasPrimitiveRoot5040`, each such place of K has a place of E above it such that neither it
  nor its conjugate equals one of two given places.
* `New.GaloisRep.exists_isQuadraticStep`, `New.GaloisRep.exists_isStep_hasQuadSubfield`: the step
  `E' = stepField χ`, for a character `χ` of `Gal(Ω/E)`, with the idele character of `χ`
  (`New.GaloisRep.IsQuadraticStep`).

Notions from other files:
* `New.GaloisRep.IsSplitPrimeToDisc`: The prime u of ℚ(√−d) contains an element x = (1 + √−d)/2 − b,
  b ∈ ℤ, that is coprime to its conjugate x̄.
* `New.IsStep`: A step `E'/E`: `E` is stably unramified, and `E'` is a CM field Galois over `E` of
  prime degree.
* `New.QZChar`: Continuous characters of a group with values in `New.QZ` = ℚ/ℤ; `QZ.mk r` is the
  class of `r : ℚ`, so `QZ.mk 2⁻¹` is `1 / 2`.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank` for sources.
-/

namespace New.GaloisRep

/-!
## Places above split primes of ℚ(√−d)

`star w` is the complex conjugate of a place `w`, `New.FinPlace.q w` its norm and
`New.FinPlace.below w` the place below it; `w.IsSplit` says that `star w ≠ w`.
-/

section SplitPlaceCount

open _root_.NumberField _root_.Filter _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.IsCyclotomicExtension.Rat _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {d : ℕ} [HasQuadSubfield d E]
  {w : FinPlace E}

/-- A place `w` of `E` above a split place of `ℚ(√−d)` prime to `d`
(`New.GaloisRep.IsSplitPrimeToDisc`) is split: it differs from its complex conjugate. -/
lemma IsSplitPrimeToDisc.isSplit_of_below (hw : IsSplitPrimeToDisc (w.below (QuadField d))) :
    w.IsSplit := by
  grind [below_star, isSplit_and_prime_q]

/-- Let E contain a primitive 5040th root of unity and contain K = ℚ(√−d), let u be a split place of
K prime to d (`New.GaloisRep.IsSplitPrimeToDisc`), and let a, b be places of E. Then some place v of
E lies above u such that neither v nor its conjugate equals a or b. -/
lemma IsSplitPrimeToDisc.exists_place_above_ne [U : HasPrimitiveRoot5040 E]
    {u : FinPlace (QuadField d)} (hu : IsSplitPrimeToDisc u) (a b : FinPlace E) :
    ∃ v : FinPlace E, v.below (QuadField d) = u ∧ v ≠ a ∧ star v ≠ a ∧ v ≠ b ∧ star v ≠ b := by
  classical
  -- Otherwise only `a`, `b` and their conjugates lie over `p = u.q`. If `p ∤ m`, the field of
  -- `m`-th roots of unity then has at most four primes over `p`, unramified of degree the order of
  -- `p` modulo `m`. This is too few for `m = 80` and for `m = 63`, so `p` divides both.
  by_contra h_none
  obtain ⟨ζ, hζ⟩ := U.exists_primitive_root
  obtain ⟨-, hp, h_over⟩ := hu.isSplit_and_prime_q
  have : Fact u.q.Prime := ⟨hp⟩
  have h_four (v : FinPlace E) (hv : ↑u.q ∈ (v.below (QuadField d)).asIdeal) :
      v ∈ ({a, b, star a, star b} : Finset (FinPlace E)) := by
    grind [=_ below_star, star_star, (h_over (v.below _)).mpr hv]
  -- `k` is an exponent of the units modulo `m`, so it bounds the order of `p`.
  have h_dvd (m e : ℕ) (k : ℕ+) [NeZero m] (hm : 5040 = e * m) (hk : 4 * (k : ℕ) < m.totient)
      (h_exp : ∀ x : ZMod m, IsUnit x → x ^ (k : ℕ) = 1) : u.q ∣ m := by
    by_contra h_not
    obtain ⟨K, hK⟩ : ∃ K : IntermediateField ℚ E, IsCyclotomicExtension {m} ℚ K :=
      ⟨_, (hζ.pow (by lia) hm).intermediateField_adjoin_isCyclotomicExtension _⟩
    have h_primes : ((span {(u.q : ℤ)}).primesOver (𝓞 K)).ncard ≤ 4 := by
      have h_sub : (span {(u.q : ℤ)}).primesOver (𝓞 K) ⊆
          ↑(({a, b, star a, star b} : Finset (FinPlace E)).image fun v ↦ (v.below K).asIdeal) := by
        rintro P ⟨hP_prime, ⟨hP_over⟩⟩
        have hP_ne : P ≠ ⊥ := by aesop
        -- `P = v.below K` for some place `v` of `E`
        obtain ⟨v, ⟨⟩⟩ := FinPlace.comap_surjective (algebraMap K E) ⟨P, hP_prime, hP_ne⟩
        exact mem_image_of_mem _ (h_four v (by simpa using hP_over.le))
      grw [ncard_le_ncard h_sub, ncard_coe_finset, card_image_le, card_le_four]
    have h_order : orderOf (u.q : ZMod m) ≤ k :=
      orderOf_le_of_pow_eq_one k.pos (h_exp _ (ZMod.isUnit_prime_of_not_dvd hp h_not))
    -- `φ(m)` is the sum of `e f` over the primes above `p`, with `e = 1` and `f` the order of `p`.
    have h_sum :
        m.totient = ((span {(u.q : ℤ)}).primesOver (𝓞 K)).ncard * orderOf (u.q : ZMod m) := by
      rw [← finrank m K, ← RingOfIntegers.rank,
        ← sum_ramification_inertia_eq_finrank (span {(u.q : ℤ)})]
      simp [ramificationIdx_eq_of_not_dvd _ K _ h_not, inertiaDeg_eq_of_not_dvd _ K _ h_not]
    grw [h_sum, h_order, h_primes] at hk
    exact hk.false
  -- `φ(80) = 32` with exponent `4`, and `φ(63) = 36` with exponent `6`.
  have h80 : u.q ∣ 80 := h_dvd 80 63 4 rfl (by decide +kernel) (by decide +kernel)
  have h63 : u.q ∣ 63 := h_dvd 63 80 6 rfl (by decide +kernel) (by decide +kernel)
  exact hp.not_dvd_one (Nat.dvd_gcd h80 h63)

end SplitPlaceCount

/-!
## Existence of a quadratic step

`New.QZChar.stepField χ` is the field cut out by the character `symmetrise χ : g ↦ χ g + χ gᶜ`,
where `gᶜ` is the conjugate of `g` by complex conjugation `cmConj` on `Ω`, an algebraic closure of ℚ
into which `E` is embedded (`EmbeddedNumberField E`).
-/

section QuadraticStep

open _root_.NumberField _root_.IsDedekindDomain _root_.NumberField.HeightOneSpectrum _root_.IsDedekindDomain.HeightOneSpectrum _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.Nat _root_.Nat _root_.ZMod _root_.GRHReadable.New.decompGroup _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.Cohomology _root_.GRHReadable.New.QuadField _root_.algebraMap

/-- If `c ^ 2` lies in `E`, then every `g ∈ Gal(Ω/E)` sends `c` to `c` or to `-c`. -/
lemma apply_sqrt_eq_or_eq_neg {E : Type*} [Field E] [EmbeddedNumberField E] (g : Gal(Ω/E)) {c : Ω}
    {x : E} (hc : c ^ 2 = algebraMap E Ω x) :
    g c = c ∨ g c = -c :=
  eq_or_eq_neg_of_sq_eq_sq _ _ (by simp [← map_pow, hc])

/-- A place of `ℚ(√-D)` that contains `(D + 1) / 4` is split and prime to `D`. -/
lemma IsSplitPrimeToDisc.of_mem {D : ℕ} [Fact (D % 4 = 3)] {v : FinPlace (QuadField D)}
    (hv_mem : ↑((D + 1) / 4) ∈ v.asIdeal) :
    IsSplitPrimeToDisc v := by
  -- With `betaK = (1 + √-D) / 2`, the prime `v` contains `betaK * (1 - betaK)`, hence `betaK` or
  -- `betaK - 1`. As `star betaK = 1 - betaK`, each adds up with its conjugate to `1` or `-1`, so it
  -- is coprime to it.
  have h_prod : betaK D * (1 - betaK D) ∈ v.asIdeal := by rwa [betaK_mul_one_sub D]
  obtain hc | hc := v.isPrime.mem_or_mem h_prod
  · -- `b = 0`: `x = betaK` lies in `v`, and `x + star x = 1`
    exact ⟨0, by simpa using hc, 1, 1, by simp⟩
  · -- `b = 1`: `x = betaK - 1` lies in `v`, and `x + star x = -1`
    exact ⟨1, by simpa using neg_mem hc, -1, -1, by simp⟩

/-- A `ℚ/ℤ`-valued character `χ` of `Gal(Ω/E)` and a natural number `D` form a quadratic step over
`E` for the integer `n`. Here `symmetrise χ` is `g ↦ χ g + χ gᶜ`, with `gᶜ` the conjugate of `g` by
complex conjugation, and `stepField χ`, the fixed field of its kernel, contains `ℚ(√-D)`. -/
structure IsQuadraticStep (E : Type) [Field E] [EmbeddedNumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] (n : ℕ) (χ : QZChar Gal(Ω/E)) (D : ℕ)
    [HasQuadSubfield D (stepField χ)] : Prop where
  /-- `stepField χ`, with the idele character of `χ`, is a step over `E`. -/
  isStep : IsStep (stepField χ) (ideleChar χ)
  /-- For some `m`, every subgroup that contains the inertia groups at the places prime to `n` of
  norm at most `m` generates `Gal(Ω/E)` together with `ker (symmetrise χ) ⊓ ker χ`. -/
  exists_mul_mem_of_inertiaAbove_subset : ∃ m : ℕ, ∀ H : Subgroup Gal(Ω/E),
    inertiaAbove {x : FinPlace E | ↑n ∉ x.asIdeal ∧ x.q ≤ m} ⊆ H →
    ∀ g : Gal(Ω/E), ∃ h ∈ H, g * h ∈ ker (symmetrise χ) ⊓ ker χ
  /-- The places of `stepField χ` over `n` lie over split places of `QuadField D` prime to `D`. -/
  isSplitPrimeToDisc_below : ∀ u : FinPlace (stepField χ), ↑n ∈ u.asIdeal →
    IsSplitPrimeToDisc (u.below (QuadField D))
  /-- At a place over `n`, the decomposition group fixes `stepField χ`. -/
  decompGroup_le_ker_symmetrise : ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w →
    ↑n ∈ w.asIdeal → decompGroup Gal(Ω/E) A ≤ ker (symmetrise χ)
  /-- At a place over `n`, the inertia group fixes `stepField χ`, and `χ` vanishes on it. -/
  inertiaGroup_le_ker_inf : ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w →
    ↑n ∈ w.asIdeal → inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise χ) ⊓ ker χ
  /-- At a split place over `n`, the same holds for the whole decomposition group. -/
  decompGroup_le_ker_inf_of_isSplit : ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w →
    ↑n ∈ w.asIdeal → w.IsSplit → decompGroup Gal(Ω/E) A ≤ ker (symmetrise χ) ⊓ ker χ

end QuadraticStep

end New.GaloisRep
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instLinearOrderIdealOFlat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupFinMemSubgroupBlockParahoric _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isGalois_fixedFieldOf _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.CoeffRing end GRHReadable.New.CoeffRing
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Semisimple representations: conjugacy, continuity, cancellation and stable lattices

This file studies representations `r : G →* GL n k` over an algebraically closed field `k` of
characteristic zero, with semisimplicity expressed by `New.IsTraceNondeg r`. It proves the
Wedderburn–Artin decomposition for maps with semiprime span and Clifford's theorem for
restriction to a normal subgroup. It then shows that equal traces give conjugate
representations, and that continuity follows from the trace. It treats twists by characters
and the cancellation of characters. For continuous ℓ-adic representations of compact groups it
constructs stable lattices over rings of integers `O`.

## Main definitions and results

* `New.IsTraceNondeg.exists_conj_of_trace_eq`: equal traces give conjugate representations.
* `New.IsTraceNondeg.continuous_of_trace`: continuity from the trace.
* `New.IsTraceNondeg.exists_cancel_chars`: if two representations have the same trace after
  subtracting two families of characters with no common member, this common function is the trace
  of a representation.
* `New.eventually_exists_isLatticeIn`: a continuous representation r of a compact group has a
  lattice over every large enough O.

Notions from other files:
* `New.IsTraceNondeg`: Non-degeneracy of the trace form on the span of r(G): any x in that span with
  tr(x r(g)) = 0 for all g is zero.
* `New.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`, where the
  class `ThePrime ℓ` records that ℓ is the fixed prime.

## Relation to the literature

Known; see `Lib.GaloisRep.Pseudocharacter.Pseudorepresentations` for sources.
-/

noncomputable section

/-!
## Wedderburn–Artin, Clifford's theorem and conjugacy from traces

For a map `ρ : G →* B` into a finite-dimensional algebra, semisimplicity is used in the form
`New.HasSemiprimeSpan k ρ`. The Wedderburn–Artin theorem writes the restriction of `ρ` to a normal
subgroup as an algebra map out of a product `New.PiMatrix` of matrix algebras. Maps out of such a
product are compared through the matrix units `New.piMatrixUnit`.

* `New.exists_rep_of_trace`: a tracial form with natural values at the matrix units is a character.
* `New.IsTraceNondeg.comp`: restriction to a normal subgroup stays semisimple (Clifford).
-/

section SemisimpleReps

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.Fintype _root_.ConjAct _root_.IsArtinianRing _root_.GRHReadable.Set _root_.Set _root_.Algebra _root_.Pi _root_.Units _root_.LinearMap

namespace New

variable {k G H n N B : Type} [Field k] [Group G] [Fintype n] [DecidableEq n] [Fintype N]
  [DecidableEq N] {m : ℕ} {d : Fin m → ℕ}
  {r : G →* GL n k} [∀ i, NeZero (d i)]

/-! ### Products of matrix algebras and idempotents -/

/-- The element of the product of matrix algebras M_{d_i}(k) that is the matrix unit E_ab in
factor i and zero elsewhere; a, b default to 0. -/
abbrev piMatrixUnit (i : Fin m) (a b : Fin (d i) := 0) : PiMatrix k d :=
  Pi.single i (Matrix.single a b 1)

variable {p : Matrix n n k} (f : PiMatrix k d →ₐ[k] Matrix N N k)
  (f' : PiMatrix k d →ₐ[k] Matrix n n k) [Ring B] [Group H] [Algebra k B] [Module.Finite k B]
  (ρ : G →* B)

lemma eq_zero_iff_trace_eq_zero_of_isIdempotentElem [CharZero k] [IsAlgClosed k]
    (hp : IsIdempotentElem p) :
    p = 0 ↔ p.trace = 0 := by
  have h_rank : p.rank = 0 ↔ p = 0 := by
    rw [Matrix.rank, finrank_eq_zero, range_eq_bot, ← toLin'_apply', toLin'.map_eq_zero_iff]
  rw [trace_eq_rank_of_isIdempotentElem hp, Nat.cast_eq_zero, h_rank]

/-- The trace of an idempotent matrix is its rank. In characteristic zero, the matrix is zero
exactly when its trace is zero. -/
lemma trace_of_idempotent [CharZero k] [IsAlgClosed k] (hp : IsIdempotentElem p) :
    p.trace = p.rank ∧ (p = 0 ↔ p.trace = 0) :=
  ⟨trace_eq_rank_of_isIdempotentElem hp, eq_zero_iff_trace_eq_zero_of_isIdempotentElem hp⟩

attribute [local ext] ext_linearMap

omit [Module.Finite k B] in
lemma isIdempotentElem_map_piMatrixUnit (f : PiMatrix k d →ₐ[k] B) (i : Fin m) :
    IsIdempotentElem (f (piMatrixUnit i)) :=
  IsIdempotentElem.map (by simp [IsIdempotentElem, ← Pi.single_mul]) f

omit [∀ i, NeZero (d i)] in
/-- Let `k` be algebraically closed of characteristic zero. If `r = f' ∘ s`, where the image of
`s` spans a finite product of matrix algebras and `f'` is an algebra map to `M_n(k)`, then the
trace form on the span of `r(G)` is non-degenerate. -/
lemma IsTraceNondeg.of_span_piMatrix [CharZero k] [IsAlgClosed k]
    {s : G → PiMatrix k d} (s_span : span k (Set.range s) = ⊤) (hr : ∀ g : G, f' (s g) = r g) :
    IsTraceNondeg r := by
  -- Write `x = f' a`. The left ideal spanned by `a` is spanned by an idempotent `c * a`. Its image
  -- has trace zero, so it is zero (characteristic zero), and `a` is a multiple of `c * a`.
  intro x hx h_trace
  obtain ⟨a, rfl⟩ : ∃ a : PiMatrix k d, f' a = x :=
    mem_span.1 hx f'.range.toSubmodule (range_subset_iff.2 fun g ↦ ⟨s g, hr g⟩)
  obtain ⟨c, idem, b, hb⟩ :
      ∃ c : PiMatrix k d, IsIdempotentElem (c * a) ∧ ∃ b : PiMatrix k d, b * (c * a) = a := by
    simpa [le_antisymm_iff, mem_span_singleton] using
      IsSemisimpleRing.ideal_eq_span_idempotent (PiMatrix k d ∙ a)
  -- The trace of `f' (y * a)` is linear in `y` and vanishes on the spanning family `s`.
  have trace_zero (y : PiMatrix k d) : (f' (y * a)).trace = 0 := by
    have h_lin : traceLinearMap n k k ∘ₗ f'.toLinearMap ∘ₗ .mulRight k a = 0 :=
      LinearMap.ext_on_range s_span fun g ↦ by simp [hr, Matrix.trace_mul_comm _ (f' a), h_trace]
    simpa using LinearMap.congr_fun h_lin y
  have idem_zero : f' (c * a) = 0 :=
    (eq_zero_iff_trace_eq_zero_of_isIdempotentElem (idem.map f')).2 (trace_zero c)
  rw [← hb, map_mul, idem_zero, mul_zero]

/-- Let `k` be an algebraically closed field of characteristic zero, and let `s : G →* PiMatrix k d`
be a homomorphism into the product ∏_i M_{d_i}(k) of matrix algebras whose image spans the product.
Let `τ` be a `k`-linear form on the product with `τ (x * y) = τ (y * x)`, taking a natural number
value on `piMatrixUnit i` (the matrix unit E_00 in factor `i`, zero elsewhere) for each `i`, and
with `τ 1 = card n`. Then there is a representation `r : G →* GL n k` with trace `τ ∘ s` whose trace
form is non-degenerate on the span of the `r g`, meaning any `x` in that span with
`tr (x * r g) = 0` for all `g` is zero. -/
lemma exists_rep_of_trace [CharZero k] [IsAlgClosed k]
    {s : G →* PiMatrix k d} (h_span : span k (Set.range s) = ⊤)
    (τ : PiMatrix k d →ₗ[k] k) (h_comm : ∀ x y : PiMatrix k d, τ (x * y) = τ (y * x))
    (h_nat : ∀ i : Fin m, ∃ c : ℕ, τ (piMatrixUnit i) = c) (h_one : τ 1 = Fintype.card n) :
    ∃ r : G →* GL n k, IsTraceNondeg r ∧ ∀ g : G, (r g).val.trace = τ (s g) := by
  choose c hc using h_nat
  -- A tracial form is a combination of the traces of the blocks, with coefficients `c i`.
  have τ_unit (i : Fin m) (a b : Fin (d i)) :
      τ (piMatrixUnit i a b) = if a = b then (c i : k) else 0 := by
    have h_swap : τ (piMatrixUnit i a * piMatrixUnit i 0 b) =
        τ (piMatrixUnit i 0 b * piMatrixUnit i a) := h_comm _ _
    split_ifs with hab
    · simpa [hab, hc, ← single_mul_left] using h_swap
    · simpa [Ne.symm hab, ← single_mul_left] using h_swap
  have τ_eq (z : PiMatrix k d) : τ z = ∑ i : Fin m, c i * (z i).trace := by
    have τ_lsum : τ = lsum k _ k fun i : Fin m ↦ c i • traceLinearMap (Fin (d i)) k k := by
      ext i a b
      have trace_unit : (Matrix.single a b (1 : k)).trace = if a = b then 1 else 0 := by
        split_ifs with hab <;> simp [hab]
      simpa [-lsum_apply, lsum_piSingle, trace_unit] using τ_unit i a b
    simp [τ_lsum]
  -- Repeat the block `i` along the diagonal `c i` times; the total size is `τ 1 = card n`.
  let ι : Type := Σ p : Σ i : Fin m, Fin (c i), Fin (d p.1)
  let blocks : PiMatrix k d →ₐ[k] Matrix ι ι k :=
    blockDiagonalAlgHom.comp (.pi fun p ↦ evalAlgHom k _ p.1)
  have trace_blocks (z : PiMatrix k d) : (blocks z).trace = τ z := by
    simp +instances [blocks, ι, trace_blockDiagonal', τ_eq, sum_sigma]
  have h_card : card ι = card n := by
    refine Nat.cast_injective (R := k) ?_
    rw [← h_one, ← trace_blocks, map_one, Matrix.trace_one]
  let φ : PiMatrix k d →ₐ[k] Matrix n n k :=
    (reindexAlgEquiv k k (equivOfCardEq h_card)).toAlgHom.comp blocks
  refine ⟨.toHomUnits (.comp φ s), .of_span_piMatrix φ h_span (by simp), fun g ↦ ?_⟩
  simp [φ, -coe_reindexAlgEquiv, trace_blocks]

/-! ### Intertwiners between algebra maps -/

variable [IsAlgClosed k]

variable (k) in
/-- The span of ρ(G) in B is semiprime: any x in it with x ρ(g) x = 0 for all g is zero. -/
def HasSemiprimeSpan : Prop := ∀ x ∈ span k (Set.range ρ), (∀ g : G, x * ρ g * x = 0) → x = 0

/-! ### The Wedderburn decomposition and its consequences -/

/-- The Wedderburn–Artin theorem for the span of `ρ ∘ f`. Let `ρ : G →* B` have semiprime span and
let `f : H →* G` have normal range. Then `ρ ∘ f = F ∘ s`, where the image of `s` spans a product of
matrix algebras and the algebra map `F` kills no block of that product. -/
lemma exists_wedderburn [CharZero k] (f : H →* G) (h_semiprime : HasSemiprimeSpan k ρ)
    (h_normal : f.range.Normal) :
    ∃ (b : ℕ) (d : Fin b → ℕ) (_ : ∀ i : Fin b, NeZero (d i))
      (s : H →* PiMatrix k d) (F : PiMatrix k d →ₐ[k] B),
      (∀ i : Fin b, F (piMatrixUnit i) ≠ 0) ∧
      span k (Set.range s) = ⊤ ∧
      ∀ g : H, F (s g) = ρ (f g) := by
  -- The span `A` of `ρ (f H)` is an algebra stable under conjugation by `ρ G`. Its radical is zero,
  -- so by the Wedderburn–Artin theorem it is a product of matrix algebras.
  let A : Subalgebra k B := adjoin k (range (ρ.comp f))
  have A_span : A.toSubmodule = span k (range (ρ.comp f)) := by
    rw [adjoin_eq_span, MonoidHom.mclosure_range, MonoidHom.coe_mrange]
  have A_artinian : IsArtinianRing A := of_finite k A
  let conj (g : G) : B →ₐ[k] B := MulSemiringAction.toAlgHom k B (toConjAct (ρ.toHomUnits g))
  have conj_apply (g y : G) : conj g (ρ y) = ρ (g * y * g⁻¹) := by
    simp [conj, units_smul_def, ← map_inv]
  have conj_mem (g : G) : A ≤ A.comap (conj g) := by
    refine adjoin_le ?_
    rintro - ⟨y, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : H, f z = g * f y * g⁻¹ := h_normal.conj_mem (f y) ⟨y, rfl⟩ g
    exact subset_adjoin ⟨z, by simp [conj_apply, hz]⟩
  let conjA (g : G) : A →+* A := .restrict (conj g) A A (conj_mem g)
  have conjA_surj (g : G) : RingHomSurjective (conjA g⁻¹) :=
    ⟨fun y ↦ ⟨conjA g y, Subtype.ext (show conj g⁻¹ (conj g y.val) = y.val by simp [conj])⟩⟩
  have radical_zero : Ring.jacobson A = ⊥ := by
    -- Otherwise the radical contains a minimal left ideal `I`, which it kills (Nakayama).
    refine (eq_bot_or_exists_atom_le (Ring.jacobson A)).resolve_right fun ⟨I, atom, I_le⟩ ↦ ?_
    have kills : Ring.jacobson A • I = ⊥ :=
      atom.lt_iff.1 (FG.of_finite.jacobson_smul_lt atom.ne_bot)
    refine atom.ne_bot (eq_bot_iff.2 fun x hx ↦ Subtype.ext ?_)
    have x_mem : x.val ∈ span k (range ρ) :=
      span_mono (range_comp_subset_range f ρ) (A_span.le x.property)
    refine h_semiprime x x_mem fun g ↦ ?_
    -- The conjugate `(ρ g)⁻¹ * x * ρ g` lies in the radical, so it kills `x`: `x * ρ g * x = 0`.
    have conj_rad : conjA g⁻¹ x ∈ Ring.jacobson A := Ring.le_comap_jacobson (conjA g⁻¹) (I_le hx)
    have conj_mul : conjA g⁻¹ x * x = 0 := kills.le (smul_mem_smul conj_rad hx)
    simpa [conjA, conj, units_smul_def, mul_assoc, Subtype.ext_iff] using conj_mul
  have A_semisimple : IsSemisimpleRing A := isSemisimpleRing_iff_jacobson.2 radical_zero
  obtain ⟨b, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k A
  -- the same isomorphism, for the instances of `PiMatrix k d`
  replace e : A ≃ₐ[k] PiMatrix k d := by convert! e
  let ρA : H →* A := (ρ.comp f).codRestrict A fun y ↦ subset_adjoin ⟨y, rfl⟩
  have ρA_span : span k (range ρA) = ⊤ :=
    (span_range_subtype_eq_top_iff A.toSubmodule _).2 A_span.symm
  refine ⟨b, d, hd, .comp e ρA, A.val.comp e.symm, ?_, ?_, by simp [ρA]⟩
  · simp [← ext_iff, Matrix.single]
  · have e_surj : Function.Surjective e.toLinearMap := e.surjective
    simpa [Set.range_comp, ← span_image, range_eq_top.2 e_surj] using
      congrArg (Submodule.map e.toLinearMap) ρA_span

/-- If the trace form of `r : G →* GL n k` is non-degenerate on the span of `r(G)`, then this span
is semiprime: any `x` in it with `x * r g * x = 0` for all `g` is zero. This is the hypothesis of
`New.exists_wedderburn`. -/
lemma IsTraceNondeg.hasSemiprimeSpan (h : IsTraceNondeg r) :
    HasSemiprimeSpan k ((coeHom (Matrix n n k)).comp r) := by
  -- If `x * r g * x = 0`, then `x * r g` has square zero, so its trace is zero.
  refine fun x hx h_zero ↦ h x hx fun g ↦ ?_
  have h_sandwich : x * (r g).val * x = 0 := h_zero g
  have h_nilpotent : IsNilpotent (x * (r g).val) :=
    ⟨2, by rw [sq, ← mul_assoc, h_sandwich, zero_mul]⟩
  exact (Matrix.isNilpotent_trace_of_isNilpotent h_nilpotent).eq_zero

/-! ### Continuity -/

omit [IsAlgClosed k] in
/-- Let k be a field with a ring topology. Let r be a representation of a topological group into
GL_n(k) whose trace form is non-degenerate on the span of its image. If the trace of r is
continuous, then r is continuous. -/
lemma IsTraceNondeg.continuous_of_trace [TopologicalSpace k] [IsTopologicalRing k]
    [TopologicalSpace G] [IsTopologicalGroup G] (h : IsTraceNondeg r)
    (h_trace : Continuous fun g : G ↦ (r g).val.trace) :
    Continuous r := by
  -- On the span `S` of `r G` the trace form is non-degenerate, so each matrix entry is a linear
  -- combination of the functionals `L g : x ↦ trace (x * r g)`. These are continuous along `r`.
  refine .of_coeHom_comp (continuous_matrix fun i j ↦ ?_)
  let S : Submodule k (Matrix n n k) := span k (range fun g : G ↦ (r g).val)
  let L (g : G) : S →ₗ[k] k := (traceLinearMap n k k ∘ₗ .mulRight k (r g).val).domRestrict S
  have ker_le : ⨅ g : G, ker (L g) ≤ ker ((entryLinearMap k k i j).domRestrict S) := by
    intro x hx
    simp [show x.val = 0 from h x x.property (by simpa [L] using hx)]
  have entry_mem : (entryLinearMap k k i j).domRestrict S ∈ span k (range L) :=
    FiniteDimensional.mem_span_of_iInf_ker_le_ker ker_le
  -- The functionals `φ` for which `g ↦ φ (r g)` is continuous form a subspace.
  let along : (S →ₗ[k] k) →ₗ[k] G → k := .pi fun g ↦ .applyₗ ⟨r g, subset_span ⟨g, rfl⟩⟩
  have L_cont (g : G) : Continuous (along (L g)) := by
    -- along `r`, the functional `L g` is `x ↦ trace (r (x * g))`
    refine (h_trace.comp (continuous_mul_const g)).congr fun x ↦ ?_
    simp [along, L]
  exact mem_span.1 entry_mem ((continuousSubmodule ..).comap along) (range_subset_iff.2 L_cont)

end New

end SemisimpleReps

/-!
## Twists by characters and cancellation of characters

* `New.twistByChar`, `New.IsTraceNondeg.twist`: the twist by a character, which keeps nondegeneracy.

The proof of `New.IsTraceNondeg.exists_cancel_chars` decomposes both sides at once through a product
of matrix algebras (`New.exists_wedderburn`). It then shows that the common virtual character has
multiplicities in `ℕ`.
-/

section CharacterCancellation

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.Pi _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.Pi.Function

variable {k G m n t : Type} [Field k] [Group G] [Fintype m] [DecidableEq m] [Fintype n] [Fintype t]
  (μ : G →* kˣ) (R : G →* GL m k)

/-- For a character μ of G and a matrix representation R over k, the representation g ↦
μ(g)R(g). -/
noncomputable abbrev New.twistByChar : G →* GL m k :=
  MonoidHom.mk' (fun g ↦ μ g • R g) (by aesop (add simp smul_mul_smul))

/-- Twisting by a character `μ` keeps the trace form non-degenerate on the span of the image. -/
lemma New.IsTraceNondeg.twist {R : G →* GL m k} (h : IsTraceNondeg R) (μ : G →* kˣ) :
    IsTraceNondeg (twistByChar μ R) := by
  -- Scaling each `R g` by the unit `μ g` changes neither the span nor which traces vanish.
  intro x hx h_trace
  have twist_apply (g : G) : (twistByChar μ R g).val = (μ g).val • (R g).val := rfl
  have span_le_span : span k (Set.range fun g : G ↦ (twistByChar μ R g).val) ≤
      span k (Set.range fun g : G ↦ (R g).val) :=
    span_le.2 (Set.range_subset_iff.2 fun g ↦ smul_mem _ (μ g).val (subset_span ⟨g, rfl⟩))
  refine h x (span_le_span hx) fun g ↦ ?_
  simpa [twist_apply, smul_eq_zero_iff_eq] using h_trace g

/-- Cancellation of characters over an algebraically closed field of characteristic `0`. Let `r 0`,
`r 1` of dimension `card n + card t` have nondegenerate trace form, and let no character `ψ 0 i`
equal a `ψ 1 j`. If `tr (r i) - ∑ j, ψ i j` is the same function `T` for `i = 0, 1`, then `T` is
the trace of some `s` of dimension `card n` with nondegenerate trace form. -/
lemma New.IsTraceNondeg.exists_cancel_chars [DecidableEq n] [CharZero k] [IsAlgClosed k]
    (h_card : card m = card n + card t) {r : Fin 2 → G →* GL m k}
    (h_nondeg : ∀ i : Fin 2, IsTraceNondeg (r i))
    {ψ : Fin 2 → t → G →* kˣ} (h_ne : ∀ i j : t, ψ 0 i ≠ ψ 1 j) {T : G → k}
    (h_trace : ∀ (i : Fin 2) (g : G), (r i g).val.trace = T g + ∑ j : t, (ψ i j g).val) :
    ∃ s : G →* GL n k, IsTraceNondeg s ∧ ∀ g : G, T g = (s g).val.trace := by
  -- Decompose `ρ = (r i, ψ i)_i` through a product of matrix algebras. The virtual character
  -- `τ = tr (r i) - ∑ ψ i j` is `T` for both `i`; it is the trace of a representation as soon as it
  -- takes natural values on the primitive idempotents `piMatrixUnit c`.
  let ρ : G →* Fin 2 → Matrix m m k × (t → k) :=
    { toFun := fun g i ↦ ((r i g : Matrix m m k), fun j ↦ (ψ i j g : k))
      map_one' := by aesop
      map_mul' := by aesop }
  -- The span of `ρ` has no `x ≠ 0` with all `x * ρ g * x = 0`: test each component.
  have hsemi : HasSemiprimeSpan k ρ := by
    intro x hx h_zero
    funext i
    -- the matrix component of `x i` lies in the span of `r i G`
    have hspan : (x i).fst ∈ span k (Set.range ((Units.coeHom (Matrix m m k)).comp (r i))) := by
      refine span_mono ?_ (apply_mem_span_image_of_mem_span (LinearMap.fst k _ _ ∘ₗ .proj i) hx)
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, rfl⟩
    have h_mat : (x i).fst = 0 := (h_nondeg i).hasSemiprimeSpan (x i).fst hspan fun g ↦ by
      simpa [ρ] using congrArg (fun y ↦ (y i).fst) (h_zero g)
    -- at `g = 1` the character components give `(x i).snd j ^ 2 = 0`
    have h_chars : (x i).snd = 0 :=
      funext fun j ↦ by simpa [ρ] using congrArg (fun y ↦ (y i).snd j) (h_zero 1)
    exact Prod.ext h_mat h_chars
  -- Wedderburn: `ρ = F ∘ s`, where `s G` spans a product `PiMatrix k d` of matrix algebras and `F`
  -- is an algebra map on it.
  obtain ⟨b, d, hd, s, F, -, hs, hF⟩ : ∃ (b : ℕ) (d : Fin b → ℕ) (_ : ∀ i : Fin b, NeZero (d i))
      (s : G →* PiMatrix k d) (F : PiMatrix k d →ₐ[k] Fin 2 → Matrix m m k × (t → k)),
      (∀ i : Fin b, F (piMatrixUnit i) ≠ 0) ∧ span k (Set.range s) = ⊤ ∧
      ∀ g : G, F (s g) = ρ g :=
    exists_wedderburn ρ (.id G) hsemi ⟨by simp⟩
  replace hF (g : G) (i : Fin 2) :
      F (s g) i = ((r i g : Matrix m m k), fun j ↦ (ψ i j g : k)) := congrFun (hF g) i
  let τ (i : Fin 2) : PiMatrix k d →ₗ[k] k :=
    (traceLinearMap m k k).coprod (-∑ j, .proj j) ∘ₗ .proj i ∘ₗ F.toLinearMap
  have hτ (i : Fin 2) (x : PiMatrix k d) : τ i x = (F x i).fst.trace - ∑ j, (F x i).snd j := by
    simp [τ, sub_eq_add_neg]
  have hτ_eq (i : Fin 2) : τ 0 = τ i :=
    LinearMap.ext_on_range hs fun g ↦ by simp [hτ, hF, h_trace]
  have hcomm (x y : PiMatrix k d) : τ 0 (x * y) = τ 0 (y * x) := by
    simp [hτ, trace_mul_comm (F x 0).fst, mul_comm ((F x 0).snd _)]
  have hnat (c : Fin b) : ∃ N : ℕ, τ 0 (piMatrixUnit c) = N := by
    by_contra hc
    -- If the characters `ψ i` did not see `piMatrixUnit c`, then `τ i (piMatrixUnit c)` would be
    -- the trace of an idempotent, a natural number.
    have hsee (i : Fin 2) : ∃ j : t, (F (piMatrixUnit c) i).snd j ≠ 0 := by
      refine ne_iff.mp fun hzero : (F (piMatrixUnit c) i).snd = 0 ↦ hc ?_
      have h_idem : IsIdempotentElem (F (piMatrixUnit c) i).fst :=
        ((isIdempotentElem_map_piMatrixUnit F c).map (evalAlgHom k _ i)).map (AlgHom.fst k _ _)
      simp [hτ_eq i, hτ, hzero, trace_of_idempotent h_idem]
    choose j hj using hsee
    -- Since `piMatrixUnit c * s g * piMatrixUnit c = s g c 0 0 • piMatrixUnit c`, both `ψ i (j i)`
    -- equal `g ↦ s g c 0 0`.
    have hcorner (g : G) : piMatrixUnit c * (s g - s g c 0 0 • 1) * piMatrixUnit c = 0 := by
      simp [← single_mul_left]
    have hψ (g : G) (i : Fin 2) : (ψ i (j i) g : k) = s g c 0 0 := by
      simpa [hF, hj i, sub_eq_zero] using congrArg (fun y ↦ (F y i).snd (j i)) (hcorner g)
    exact h_ne (j 0) (j 1) (MonoidHom.ext fun g ↦ Units.ext (by simp [hψ]))
  -- A trace form with natural values on the `piMatrixUnit c` is the character of a representation.
  have h_one : τ 0 1 = card n := by simp [hτ, h_card]
  obtain ⟨σ, hσ, htr⟩ := exists_rep_of_trace hs (τ 0) hcomm hnat h_one
  exact ⟨σ, hσ, fun g ↦ by simp [htr, hτ, hF, h_trace]⟩

end CharacterCancellation

/-!
## Stable lattices for ℓ-adic representations of compact groups

* `New.Selmer.IsLatticeIn`: a representation u with values in matrices over O is conjugate to a
  given ℓ-adic representation r.

Auerbach's lemma (`New.exists_auerbach`) gives a basis in which all entries have norm at most 1.
Baire's theorem and compactness put them in one finite extension.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Filter _root_.GRHReadable.Set _root_.Set _root_.Prod _root_.IntermediateField _root_.InfiniteGalois _root_.Units _root_.GRHReadable.New.CoeffRing

variable {ℓ : ℕ} [ThePrime ℓ]
  {n : Type} [Fintype n] [DecidableEq n] {G : Type} [Group G] {O : CoeffRing ℓ}

/-- The `O`-valued representation `u` is a lattice in `r`: there is one `P` in `GL n ℚ̄_ℓ` with
`P⁻¹ * r g * P = u g` for all `g` in `G`, where `u g` is read in `ℚ̄_ℓ` through the inclusion
`O.val.val` of `O` into `ℚ̄_ℓ`. -/
def Selmer.IsLatticeIn (r : G →* GL n (PadicAlgCl ℓ)) (u : G →* Matrix n n O) : Prop :=
  ∃ P : GL n (PadicAlgCl ℓ), ∀ g : G, ↑(P⁻¹ * r g * P) = (u g).map O.val.val

variable {r : G →* GL n (PadicAlgCl ℓ)} {u : G →* Matrix n n O}

/-- A continuous representation `r : G →* GL n ℚ̄_ℓ` of a compact group `G` has a lattice over
every large enough coefficient ring: for all `O` in `CoeffRing ℓ` that contain some fixed one,
there is a representation `u` with entries in `O` that is a lattice in `r`
(`Selmer.IsLatticeIn r u`, that is, `u` is conjugate to `r` in `GL n ℚ̄_ℓ`). -/
lemma eventually_exists_isLatticeIn [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (hr : Continuous r) :
    ∀ᶠ O : CoeffRing ℓ in atTop, ∃ u : G →* Matrix n n O, Selmer.IsLatticeIn r u := by
  -- Auerbach's lemma conjugates `r` to `s` with entries of norm at most 1. By Baire's theorem the
  -- entries lie in fixed rings `O _` on a nonempty open set; finitely many translates cover `G`.
  -- The family of linear forms `v ↦ (r g v) i`, for `⟨i, g⟩` in the compact space `Σ _ : n, G`.
  let forms (x : Σ _ : n, G) : Module.Dual (PadicAlgCl ℓ) (n → PadicAlgCl ℓ) :=
    .proj x.fst ∘ₗ (r x.snd).val.toLin'
  have h_sep (v : n → PadicAlgCl ℓ) (hv : ∀ x : Σ _ : n, G, forms x v = 0) : v = 0 :=
    funext fun i ↦ by simpa [forms] using hv ⟨i, 1⟩
  have h_forms_cont (v : n → PadicAlgCl ℓ) :
      Continuous fun x : Σ _ : n, G ↦ RingHom.id (PadicAlgCl ℓ) (forms x v) := by
    refine continuous_sigma fun i ↦ ?_
    change Continuous fun g : G ↦ ∑ j : n, (r g).val i j * v j
    fun_prop
  obtain ⟨c, z, hz, h_norm⟩ : ∃ (c : n → Σ _ : n, G)
      (z : Module.Basis n (PadicAlgCl ℓ) (n → PadicAlgCl ℓ)),
      (∀ k : n, z.coord k = forms (c k)) ∧
      ∀ (x : Σ _ : n, G) (k : n), ‖RingHom.id (PadicAlgCl ℓ) (forms x (z k))‖ ≤ 1 :=
    exists_auerbach (Pi.basisFun (PadicAlgCl ℓ) n) forms h_sep (.id _) h_forms_cont
  -- The rows of `P` are the forms chosen by `c`, the columns of `P⁻¹` are the vectors `z k`. An
  -- entry of `s g = P * r g * P⁻¹` is the value of a form of the family at some `z k`.
  have h_mul_eq_one : (of fun k ↦ (r (c k).snd).val (c k).fst) * (of z)ᵀ = 1 :=
    -- the entry `(k, j)` is the form `forms (c k)` at `z j`, the `k`-th coordinate of `z j`
    (ext fun k j ↦ (LinearMap.congr_fun (hz k) (z j)).symm).trans z.toMatrix_self
  let P : GL n (PadicAlgCl ℓ) := mkOfMulEqOne _ _ h_mul_eq_one
  let s : G →* GL n (PadicAlgCl ℓ) := (MulAut.conj P).toMonoidHom.comp r
  have hs_norm (g : G) (p : n × n) : ‖s g p.fst p.snd‖ ≤ 1 := by
    -- the entry is the value of the form `forms ⟨(c p.fst).fst, (c p.fst).snd * g⟩` at `z p.snd`
    simpa [forms] using! h_norm ⟨(c p.fst).fst, (c p.fst).snd * g⟩ p.snd
  have hs_cont (p : n × n) : Continuous fun g : G ↦ s g p.fst p.snd := by
    suffices Continuous fun g : G ↦ (P.val * (r g).val * (P⁻¹).val) p.fst p.snd by
      simpa [s] using this
    fun_prop
  -- The values of an entry lie in the closure of a countable set `D p`, hence in the field that
  -- `D p` generates, as what fixes `D p` fixes its closure; finitely many generators suffice.
  choose D hD_count hD_dense using fun p : n × n ↦ (isCompact_range (hs_cont p)).isSeparable
  have h_gen (g : G) (p : n × n) : ∃ S : Finset (PadicAlgCl ℓ),
      ↑S ⊆ D p ∧ s g p.fst p.snd ∈ adjoin ℚ_[ℓ] (S : Set (PadicAlgCl ℓ)) := by
    refine exists_finset_of_mem_adjoin ((fixedField_fixingSubgroup _).le fun σ ↦ ?_)
    -- `σ` fixes `D p`, hence its closure, which contains `s g p.fst p.snd`
    exact EqOn.closure (fun x hx ↦ σ.prop ⟨x, subset_adjoin ℚ_[ℓ] _ hx⟩) (by fun_prop) continuous_id
      (hD_dense p ⟨g, rfl⟩)
  have h_coeff (S : Finset (PadicAlgCl ℓ)) : ∃ O : CoeffRing ℓ,
      ∀ x ∈ adjoin ℚ_[ℓ] (S : Set (PadicAlgCl ℓ)), ‖x‖ ≤ 1 → x ∈ O.val :=
    CoeffRing.exists_mem_of_mem_adjoin S
  choose O hO using h_coeff
  -- Baire: `G` is the union of countably many closed sets `Z m`, one for each choice `m` of finite
  -- subsets of the `D p`.
  let I (p : n × n) : Set (Finset (PadicAlgCl ℓ)) := {S : Finset (PadicAlgCl ℓ) | ↑S ⊆ D p}
  have h_count (p : n × n) : Countable (I p) := by
    simpa using (countable_ofPred_finite_subset (hD_count p)).preimage Finset.coe_injective
  let Z (m : ∀ p, I p) : Set G := ⋂ p : n × n, {g | s g p.fst p.snd ∈ (O (m p)).val}
  have hZ_closed (m : ∀ p, I p) : IsClosed (Z m) := isClosed_iInter fun p ↦
    -- `O (m p)` is compact, hence closed; `Z m` is an intersection of preimages of it
    .preimage (hs_cont p) <| by
      simpa using (isCompact_range (X := O (m p)) continuous_subtype_val).isClosed
  have hZ_cover : ⋃ m, Z m = univ := by
    refine eq_univ_of_forall fun g ↦ ?_
    choose m hm hg using h_gen g
    exact mem_iUnion.mpr ⟨fun p ↦ ⟨m p, hm p⟩, mem_iInter.mpr fun p ↦ hO _ _ (hg p) (hs_norm g p)⟩
  obtain ⟨m, hm⟩ := nonempty_interior_of_iUnion_of_closed hZ_closed hZ_cover
  obtain ⟨t, ht⟩ : ∃ t : Finset G, ∀ x, ∃ g ∈ t, g * x ∈ Z m := by
    simpa [subset_def] using compact_covered_by_mul_left_translates isCompact_univ hm
  -- Take `O'` above the `O (m p)` and containing the entries of `s g⁻¹`, `g ∈ t`;
  -- then `s x = s g⁻¹ * s (g * x)` has its entries in `O'`.
  filter_upwards [eventually_all.mpr fun p ↦ mem_atTop (O (m p)),
    t.eventually_all.mpr fun g _ ↦
      eventually_all.mpr fun p ↦ CoeffRing.eventually_mem (hs_norm g⁻¹ p)] with O' h_le h_inv
  have h_mem (x : G) (i j : n) : s x i j ∈ O'.val := by
    obtain ⟨g, hg, hgx⟩ := ht x
    simpa using O'.val.matrix.mul_mem (fun i j ↦ h_inv g hg (i, j))
      (fun i j ↦ h_le _ (mem_iInter.mp hgx (i, j))) i j
  -- The entries of `s` as a representation with values in matrices over `O'`.
  let u : G →* Matrix n n O' :=
    { toFun := fun x ↦ of fun i j ↦ ⟨s x i j, h_mem x i j⟩
      map_one' := by simp [← ext_iff, Subtype.ext_iff, one_apply, apply_ite]
      map_mul' x y := by simp [← ext_iff, Subtype.ext_iff, mul_apply] }
  -- `(P⁻¹)⁻¹ * r g * P⁻¹ = s g`, whose entries are those of `u g`
  exact ⟨u, P⁻¹, fun g ↦ by ext i j; simp [u, s]⟩

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Characters
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.GaloisRep.PadicPlaceEmbedding end GRHReadable.New.GaloisRep.PadicPlaceEmbedding
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.IsCrystalline end GRHReadable.New.Period.IsCrystalline
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# p-adic avatars of Hecke characters and local conditions for twists and characters

The file constructs the `p`-adic avatar of an algebraic Hecke character of a totally complex field
`K`. This is a continuous character of the absolute Galois group `Γ`, defined after fixing
`ι : ℂ ≃ ℚ̄_p`. The file then studies local conditions on a Galois representation `r` at a place `A`
of `Ω`: finite type, good, Hodge–Tate jumps, and polynomials killing an element.

## Main definitions and results

* `New.AlgHeckeChar.avatar`: the continuous character of `Γ` obtained from an algebraic Hecke
  character `(θ, n)` by correcting `ι ∘ θ` at the places above `p`. It is multiplicative in
  `(θ, n)`.
* `New.GaloisRep.localConditions_twist`: how the local conditions `New.GaloisRep.IsFiniteTypeAt`
  (finite type), `New.GaloisRep.IsGoodAt` (unramified, or crystalline above `ℓ`),
  `New.GaloisRep.JumpsRelAt` (Hodge–Tate jumps) and `New.GaloisRep.PolyKillsAt` (a polynomial kills
  an element) behave when a representation is multiplied by a character. It collects the four
  lemmas `IsFiniteTypeAt.twist`, `IsGoodAt.twist`, `JumpsRelAt.twist` and `PolyKillsAt.twist`.
* `New.Period.isPotentiallyCrystalline_of_unramified_char`: take a continuous `p`-adic character `ν`
  of an open subgroup of `G_p`, trivial on inertia near `1`. An algebra on which `ν` acts by scalars
  is potentially crystalline (`IsPotentiallyCrystalline.of_unramified_char`) with the jumps of the
  trivial action (`jump_eq_jump_one_of_unramified_char`). Weil elements act on its Weil–Deligne
  representation through `ν` (`isKilledBy_X_sub_C_of_unramified_char`).
* `New.GaloisRep.localConditions_char_of_finite_image_inertia`: the conditions for a character with
  finite image on inertia, collected from `IsFiniteTypeAt.scalar_of_finite_image_inertia`,
  `hasJumpsAt_zero_of_finite_image_inertia` and `polyKillsAt_X_sub_C_of_finite_image_inertia`.
* `New.GaloisRep.AvatarCompatAt`: local-global compatibility for the ℓ-adic avatar
  `New.AlgHeckeChar.avatar` of an algebraic Hecke character θ of a totally complex field E;
  `New.GaloisRep.AvatarCompatAt.isSphericalAbove_of_unramified` is its consequence where θ is
  unramified.
* `New.GaloisRep.avatarCompatAt_of_type_eq_zero`: it holds at a place w of E if the infinity type
  vanishes at the embeddings over w.

Notions from other files:
* `New.AlgHeckeChar`: The type of algebraic Hecke characters of K: pairs (θ, n) of a character of
  the finite ideles and its infinity type, as in `New.algHeckeChars`.
* `New.Period.IsPotentiallyCrystalline`: the elements of `Bmax ⊗ T` fixed by all `g` near `1`
  (`New.Period.Dpcris`) span `Bmax ⊗ T` over `Bmax`.
* `New.GaloisRep.HasJumpsAt`: For each local datum at `A` with embedding `e`, each `g` in
  `Gal(ℚ̄_ℓ/ℚ_ℓ)` and the embedding `γ` of `ℚ̄_ℓ` in `ℂ_ℓ` given by `g`, the Hodge–Tate jumps of
  `r` at `γ`, with multiplicity, are `J` at the embedding `ι_ℓ⁻¹ ∘ g⁻¹ ∘ e` of `E` in `ℂ`.
* `New.Period.IsKilledBy`: `T` is potentially crystalline and the polynomial `P` kills
  `New.Period.linearFrob ρ s k`, the `Bmax`-linear extension of `φ ^ k s ⊗ ρ s` from `Dpcris`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.

## Relation to the literature

Known result: Characters with finite image on inertia are potentially crystalline of weight 0. Only
the potentially unramified case of the theorem on locally algebraic characters is covered, together
with the jumps and the action of Weil elements. The period is a solution of Lang's equation for GL_1
in A_inf with coefficients, and no Lubin–Tate theory is used. Source: B. Conrad, Lifting global
representations with local properties (preprint 2011), Appendix B; J.-P. Serre, Abelian l-adic
representations (1968), III, Appendix.

See also `Lib.ClassField.Avatar.LocalGlobalCompatibility` and
`Lib.PadicHodge.Crystalline.Regularity`.
-/

/-!
## p-adic avatars of algebraic Hecke characters

Let `K` be a totally complex number field with absolute Galois group `Γ`, and fix `ι : ℂ ≃ ℚ̄_p`. An
algebraic Hecke character (`New.AlgHeckeChar`) is a pair `(θ, n)`: a character of the finite ideles
with open kernel (`θ.character` in the code) and integers `n σ` (`θ.infinityType σ`), with
`θ x = ∏ σ, σ x ^ (-n σ)` on `Kˣ`. Correcting `ι ∘ θ` at the places above `p` gives a character that
is trivial on `Kˣ`, so it comes from `Γ` by `New.exists_comp_artinMap`.
-/

/-!
## Local conditions at a place and closure properties of killing polynomials

The local conditions on a representation `r` of `Gal(Ω/E)` at a place `A` of `Ω` used here are:
* `New.GaloisRep.IsFiniteTypeAt`: trivial on inertia near `1` away from `ℓ`, potentially
  crystalline above `ℓ`;
* `New.GaloisRep.IsGoodAt`: unramified away from `ℓ`, crystalline above `ℓ`;
* `New.GaloisRep.PolyKillsAt`: a polynomial kills `r s` away from `ℓ` and, above `ℓ`, kills
  `linearFrob` of each Weil pair `(s, k)`, its action on the Weil–Deligne representation.
-/

namespace New.GaloisRep

open _root_.Polynomial _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.IsCrystalline _root_.GRHReadable.New.GaloisRep.PadicPlaceEmbedding

variable {ℓ : ℕ} {E m : Type} {A : ClosurePlace} [ThePrime ℓ] [Field E] [EmbeddedNumberField E]
  [Fintype m] [DecidableEq m] {r : GalRep ℓ E m}

/-- At a place `A`, `r` is good (unramified away from `ℓ`, crystalline above `ℓ`) exactly when it is
of finite type (trivial on inertia near `1` away from `ℓ`, potentially crystalline above `ℓ`) and
`X - 1` kills every element of inertia.

A case of the Weil–Deligne criterion for unramified, resp. crystalline, representations (Fontaine;
Brinon–Conrad). Here finite type replaces vanishing monodromy, and `X - 1` killing each inertial
element replaces trivial inertia action. -/
lemma isGoodAt_iff : IsGoodAt r A ↔
    IsFiniteTypeAt r A ∧ ∀ s ∈ inertiaGroup Gal(Ω/E) A, PolyKillsAt r A s (X - 1) := by
  refine ⟨fun ⟨h_unr, h_crys⟩ ↦ ?_, fun ⟨h_fin, h_kill⟩ ↦ ?_⟩
  · refine ⟨⟨fun hℓ ↦ .of_forall (h_unr hℓ), h_crys.isPotentiallyCrystalline⟩, fun s hs ↦ ?_⟩
    refine ⟨fun hℓ ↦ by simp [h_unr hℓ s hs], fun {L} hsD k hk ↦
      ⟨h_crys.isPotentiallyCrystalline, ?_⟩⟩
    -- An element of inertia has degree `0`, where `linearFrob` is the identity on a crystalline
    -- `r`.
    have h_pow : ℓ ^ 0 = ℓ ^ k := hk.eq_pow_of_isFrob (isWeilPair_zero_iff.2 hs)
    obtain rfl : 0 = k := (ℓ.pow_right_inj Fact.out).1 h_pow
    have h_frob : linearFrob (decompRep r A) ⟨s, hsD⟩ 0 = 1 := h_crys.linearFrob_eq_one hk
    simp [h_frob]
  · refine ⟨fun hℓ s hs ↦ ?_, h_fin.2.isCrystalline_of_inertia_fixes fun s hs ↦ ?_⟩
    · have h_eval : aeval (r s).val (X - 1 : (PadicAlgCl ℓ)[X]) = 0 := (h_kill s hs).1 hℓ
      exact Units.ext (by simpa [sub_eq_zero] using h_eval)
    · -- Descent: a potentially crystalline `r` with `linearFrob = 1` on inertia is crystalline.
      obtain ⟨-, h_eval⟩ : IsKilledBy (decompRep r A) s 0 (X - 1) :=
        (h_kill _ (isWeilPair_zero_iff.1 hs)).2 hs
      simpa [sub_eq_zero] using h_eval

end New.GaloisRep

/-! ## Local conditions of the twist of a representation by a character -/

section LocalTwist

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Polynomial _root_.GRHReadable.New.Period _root_.Multiset

namespace New.GaloisRep

variable {ℓ : ℕ} [ThePrime ℓ] {E m : Type} [Field E] [Algebra E Ω] [Fintype m] [DecidableEq m]
  {r r' : GalRep ℓ E m} {A : ClosurePlace} {μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ}

variable (ℓ m) in
/-- The pairing `(u, x) ↦ u 0 • x` of a vector with one entry and a vector indexed by `m`. -/
noncomputable def twistPairing :
    (Fin 1 → PadicAlgCl ℓ) →ₗ[ℤ_[ℓ]] (m → PadicAlgCl ℓ) →ₗ[ℤ_[ℓ]] m → PadicAlgCl ℓ :=
  (Algebra.lsmul ℤ_[ℓ] ℤ_[ℓ] (m → PadicAlgCl ℓ)).toLinearMap ∘ₗ LinearMap.proj 0

/-- The twist `r' = μ • r` is the tensor product of `μ` and `r`: the pairing `twistPairing` is
equivariant for the decomposition group at `A`. Here `decompRep r A` is `r` restricted to that
group, acting by matrices on vectors `m → ℚ̄_ℓ`. -/
lemma twistPairing_decompRep (h_twist : ∀ g : Gal(Ω/E), (r' g).val = (μ g).val • (r g).val)
    (g : decompGroup Gal(Ω/E) A) (u : Fin 1 → PadicAlgCl ℓ) (x : m → PadicAlgCl ℓ) :
    twistPairing ℓ m (decompRep ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A g u)
      (decompRep r A g x) = decompRep r' A g (twistPairing ℓ m u x) := by
  simp [h_twist, twistPairing, mul_comm]

/-- Admissibility along a filter `F` passes from `r` and the character `μ`, both restricted to the
decomposition group at `A`, to the twist `r' = μ • r`. Admissible means crystalline for `F = ⊤` and
potentially crystalline for `F = nearOne`, the pull-back along `toGp` (given by `OverGp`) of the
neighbourhoods of `1` in `Gal(ℚ̄_ℓ/ℚ_ℓ)`. -/
lemma isAdmissible_twist [OverGp (decompGroup Gal(Ω/E) A) ℓ]
    {F : Filter (decompGroup Gal(Ω/E) A)} (hr : IsAdmissible (decompRep r A) F)
    (h_twist : ∀ g : Gal(Ω/E), (r' g).val = (μ g).val • (r g).val)
    (hμ : IsAdmissible (decompRep ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A) F) :
    IsAdmissible (decompRep r' A) F :=
  -- The pairing is equivariant and onto.
  hμ.of_bilinear (twistPairing ℓ m) (twistPairing_decompRep h_twist) hr
    fun x ↦ ⟨1 ⊗ₜ x, by simp [twistPairing]⟩

/-- Where `r` and the character `μ` are trivial, so is the twist `r' = μ • r`. -/
lemma twist_apply_eq_one (h_twist : ∀ g : Gal(Ω/E), (r' g).val = (μ g).val • (r g).val)
    {s : Gal(Ω/E)} (hr : r s = 1) (hμ : (GeneralLinearGroup.scalar (Fin 1)).comp μ s = 1) :
    r' s = 1 := by
  have hμ_one : (μ s).val = 1 := by simpa [GeneralLinearGroup.ext_iff] using hμ
  exact Units.ext (by rw [h_twist, hr, hμ_one, one_smul])

/-- If `r` and the character `μ`, read as a representation by `1 × 1` matrices, are of finite type
at `A` (trivial on inertia near `1` away from `ℓ`, potentially crystalline above `ℓ`), so is the
twist `r' = μ • r`. -/
lemma IsFiniteTypeAt.twist (hr : IsFiniteTypeAt r A)
    (h_twist : ∀ g : Gal(Ω/E), (r' g).val = (μ g).val • (r g).val)
    (hμ : IsFiniteTypeAt ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A) : IsFiniteTypeAt r' A := by
  refine ⟨fun hℓ ↦ ?_, isAdmissible_twist hr.2 h_twist hμ.2⟩
  filter_upwards [hr.1 hℓ, hμ.1 hℓ] with s hr_one hμ_one hs
  exact twist_apply_eq_one h_twist (hr_one hs) (hμ_one hs)

/-- If `r` and the character `μ` are unramified at `A` (crystalline above `ℓ`), so is the twist
`r' = μ • r`. -/
lemma IsGoodAt.twist (hr : IsGoodAt r A)
    (h_twist : ∀ g : Gal(Ω/E), (r' g).val = (μ g).val • (r g).val)
    (hμ : IsGoodAt ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A) : IsGoodAt r' A :=
  ⟨fun hℓ s hs ↦ twist_apply_eq_one h_twist (hr.1 hℓ s hs) (hμ.1 hℓ s hs),
    isAdmissible_twist hr.2 h_twist hμ.2⟩

end New.GaloisRep

end LocalTwist

/-!
## Potential crystallinity of p-adic characters unramified near 1

Let `Γ` be a topological group and `toGp`, from the instance `𝒥 : OverGp Γ p`, the given
homomorphism from `Γ` to `G_p`. If `toGp` is an open embedding, a continuous `p`-adic character `ν`
of `Γ` that is trivial on inertia near `1` is potentially crystalline. The monoid
`New.Period.FrobGal = ℕ × G_p` acts on `New.Period.Ainf`, the pair `(k, s)` as `φ ^ k s`.
`New.Period.IsWeilPair s k` says that `s` acts on the residue field as `x ↦ x ^ (1 / p ^ k)`.

* `New.Period.exists_unramified_period`: a case of Lang's theorem, a unit `y` of `A_inf ⊗ T`, for a
  finite free `ℤ_p`-algebra `T` and `a ∈ T`, with `φ ^ k s y = y` and `s y = a ^ k y` for every Weil
  pair `(s, k)`, when `1 - a` is nilpotent modulo `p`.
-/

namespace New.Period

open _root_.Polynomial _root_.Filter _root_.GRHReadable.Function _root_.Function _root_.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.Module _root_.Multiplicative _root_.GRHReadable.Ideal _root_.Ideal _root_.Topology _root_.IsScalarTower _root_.GRHReadable.Subgroup _root_.Subgroup _root_.LinearMap _root_.IsAdicComplete _root_.GRHReadable.New.Selmer _root_.PadicComplex

variable {p : ℕ} [ThePrime p] {Γ T : Type*} [Group Γ] [CommRing T]
  [Algebra ℤ_[p] T] [𝒥 : OverGp Γ p] {ν : Γ →* (PadicAlgCl p)ˣ}

attribute [local instance] SMulCommClass.symm

/-- The monoid `FrobGal = ℕ × G_p` acts on `A_inf ⊗ T` by its action on `A_inf`. -/
noncomputable instance instMulSemiringActionFrobGalTensorProductPadicIntAinf : MulSemiringAction FrobGal (Ainf ⊗[ℤ_[p]] T) :=
  ⟨by simp [one_def, smul_tmul'], fun m ↦
    (map (MulSemiringAction.toAlgHom ℤ_[p] _ m) (.id _ T)).map_mul⟩

/-- The operator `φ - 1` of `A_inf`, tensored with `T`, is `φ - 1` on `A_inf ⊗ T`. -/
lemma rTensor_frobenius_sub_id_apply (z : Ainf ⊗[ℤ_[p]] T) :
    (DistribSMul.toLinearMap ℤ_[p] Ainf ((ofAdd 1, 1) : FrobGal) - .id).rTensor T z =
      ((ofAdd 1, 1) : FrobGal) • z - z := by aesop

/-- The map `φ - 1` is onto on `A_inf ⊗ T`, with `φ` the Frobenius of `A_inf`. -/
lemma exists_frobenius_smul_sub_eq (v : Ainf ⊗[ℤ_[p]] T) :
    ∃ x : Ainf ⊗[ℤ_[p]] T, ((ofAdd 1, 1) : FrobGal) • x - x = v := by
  -- On `A_inf` itself this is `exists_frobEnd_sub_xi_pow_mul_eq`; tensor with `T`.
  let d : Ainf →ₗ[ℤ_[p]] Ainf := DistribSMul.toLinearMap ℤ_[p] Ainf ((ofAdd 1, 1) : FrobGal) - .id
  have d_surj : Surjective d := fun c : Ainf ↦ by
    change ∃ x : Ainf, frobEnd x - x = c
    simpa only [pow_zero, one_mul] using c.exists_frobEnd_sub_xi_pow_mul_eq 0
  simpa only [d, rTensor_frobenius_sub_id_apply] using d.rTensor_surjective T d_surj v

/-- For a flat `ℤ_p`-algebra `T`, an element of `A_inf ⊗ T` fixed by the Frobenius lies in `T`. -/
lemma exists_one_tmul_eq_of_frobenius_smul_eq [Flat ℤ_[p] T] {z : Ainf ⊗[ℤ_[p]] T}
    (hz : ((ofAdd 1, 1) : FrobGal) • z = z) : ∃ o : T, 1 ⊗ₜ o = z := by
  -- The kernel of `φ - 1` on `A_inf` is `ℤ_p`, and tensoring with `T` keeps exactness.
  let d : Ainf →ₗ[ℤ_[p]] Ainf := DistribSMul.toLinearMap ℤ_[p] Ainf ((ofAdd 1, 1) : FrobGal) - .id
  have hz_ker : d.rTensor T z = 0 := by rw [rTensor_frobenius_sub_id_apply, hz, sub_self]
  have h_exact : Exact (Algebra.linearMap ℤ_[p] Ainf) d := fun c : Ainf ↦ by
    refine ⟨fun hc ↦ exists_algebraMap_eq_of_frobenius_eq c ?_, by aesop⟩
    have hc_fixed : frobEnd c = c := sub_eq_zero.1 hc
    simpa [frobEnd_eq_frobenius] using hc_fixed
  simpa [(TensorProduct.lid ℤ_[p] T).symm.surjective.exists, hz_ker] using
    Flat.rTensor_exact T h_exact z

/-- For a Weil pair `(s, k)`, the action of `φ ^ k s` on `A_inf ⊗ T` disappears after reducing the
Witt coordinates of `A_inf` to the residue field by `toWittResidue`. -/
lemma map_toWittResidue_smul_of_isWeilPair {s : Gp p} {k : ℕ} (hs : IsWeilPair s k)
    (z : Ainf ⊗[ℤ_[p]] T) :
    map toWittResidue (.id ℤ_[p] T) (((ofAdd k, s) : FrobGal) • z) =
      map toWittResidue (.id ℤ_[p] T) z := by
  induction z with
  | tmul c o => simp [toWittResidue_smul_of_isFrob hs, smul_tmul']
  | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]

/-- If `1 - a` is nilpotent modulo `p`, then `A_inf ⊗ T` has a unit `y` with `(1 ⊗ a) φ y = y`. -/
lemma exists_isUnit_mul_frobenius_smul_eq [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] (a : T)
    (h_nilp : ∃ e : ℕ, ↑p ∣ (1 - a) ^ e) :
    ∃ y : Ainf ⊗[ℤ_[p]] T, IsUnit y ∧ 1 ⊗ₜ a * ((ofAdd 1, 1) : FrobGal) • y = y := by
  -- With `α = 1 ⊗ a`, solve `α φ x - x = 1` by successive approximation and put
  -- `y = (1 - α) x + 1`.
  obtain ⟨e, b, hb⟩ := h_nilp
  let φ : FrobGal := (ofAdd 1, 1)
  let α : Ainf ⊗[ℤ_[p]] T := 1 ⊗ₜ a
  have α_fixed (m : FrobGal) : m • α = α := by simp [α, smul_tmul']
  -- `α φ - 1` is onto modulo every power of `1 - α`, hence modulo `p`, hence onto.
  have approx (k : ℕ) (v : Ainf ⊗[ℤ_[p]] T) :
      ∃ n w : Ainf ⊗[ℤ_[p]] T, v = α * φ • n - n + (1 - α) ^ k * w := by
    induction k with
    | zero => exact ⟨0, v, by simp⟩
    | succ k ih =>
      obtain ⟨n, w, hv⟩ := ih
      obtain ⟨x, rfl⟩ := exists_frobenius_smul_sub_eq w
      refine ⟨n + (1 - α) ^ k * x, φ • x, ?_⟩
      simp only [hv, smul_add, smul_mul', smul_pow', smul_sub, smul_one, α_fixed]
      ring
  have h_pow : (1 - α) ^ e = (p : Ainf) • (1 ⊗ₜ b) := by
    simp [α, one_def, hb, ← nsmul_eq_mul, ← tmul_sub, smul_tmul']
  have complete : IsAdicComplete (span {(p : Ainf)}) (Ainf ⊗[ℤ_[p]] T) := isAdicComplete_of_free _
  obtain ⟨x, hx⟩ : ∃ x : Ainf ⊗[ℤ_[p]] T, α * φ • x - x = 1 := by
    let f : Ainf ⊗[ℤ_[p]] T →+ Ainf ⊗[ℤ_[p]] T :=
      α • (frobEnd (A := Ainf ⊗[ℤ_[p]] T)).toAddMonoidHom - .id _
    refine mem_range_of_approx f (map_natCast_smul f Ainf Ainf p) id (fun v ↦ ?_) 1
    obtain ⟨n, w, hv⟩ := approx e v
    exact ⟨n, 1 ⊗ₜ b * w, by rwa [h_pow, smul_mul_assoc] at hv⟩
  refine ⟨(1 - α) * x + 1, ?_, ?_⟩
  · -- `(1 - α) ^ e` lies in `(p)`, so `1 - α` lies in the Jacobson radical
    refine mem_jacobson_bot.1 (isRadical_jacobson _ ⟨e, ?_⟩) x
    apply ((map_algebraMap_iff ..).2 complete).le_jacobson_bot
    simp [h_pow, Algebra.smul_def, mem_span_singleton, Ideal.map_span]
  · rw [smul_add, smul_mul', smul_sub, smul_one, α_fixed]
    linear_combination (1 - α) * hx

/-- A case of Lang's theorem for `GL₁`. Let `T` be a finite free `ℤ_p`-algebra and `a ∈ T` with
`1 - a` nilpotent modulo `p`. Then `A_inf ⊗ T` has a unit `y` whose line `T y` is kept by `φ` and
`G_p`, with `φ ^ k s • y = y` and `s • y = a ^ k y` for every Weil pair `(s, k)`, that is, whenever
`s` acts on the residue field as `x ↦ x ^ (1 / p ^ k)`.

A rank-one form of the fact that unramified representations have a basis of invariants over
`W(F̄_p)[1/p]` (see Caruso), for a value `a` unipotent modulo `p` and with the period taken in
`A_inf ⊗ T`. -/
lemma exists_unramified_period [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] (a : T)
    (h_nilp : ∃ e : ℕ, ↑p ∣ (1 - a) ^ e) :
    ∃ y : Ainf ⊗[ℤ_[p]] T,
      IsUnit y ∧
      -- (a) the line of `y` is stable
      (∀ m : FrobGal, ∃ o : T, m • y = 1 ⊗ₜ o * y) ∧
      -- (b) the action of a Weil element `s` of degree `k`, with and without Frobenius
      ∀ (s : Gp p) (k : ℕ), IsWeilPair s k →
        ((ofAdd k, s) : FrobGal) • y = y ∧ s • y = 1 ⊗ₜ a ^ k * y := by
  -- Take `y` with `α φ y = y`, where `α = 1 ⊗ a`. For any `m` the quotient `m • y / y` is fixed
  -- by `φ`, so it lies in `T`; for a Weil pair it is `1`, as one sees after reducing Witt
  -- coordinates.
  let φ : FrobGal := (ofAdd 1, 1)
  let α : Ainf ⊗[ℤ_[p]] T := 1 ⊗ₜ a
  obtain ⟨y, hy, y_eq⟩ : ∃ y : Ainf ⊗[ℤ_[p]] T, IsUnit y ∧ α * φ • y = y :=
    exists_isUnit_mul_frobenius_smul_eq a h_nilp
  have α_fixed (m : FrobGal) : m • α = α := by simp [α, smul_tmul']
  -- every `m` fixes `α` and commutes with `φ`, so `m • y` solves the same equation; iterate it
  have smul_y_eq (k : ℕ) (m : FrobGal) : α ^ k * (φ ^ k * m) • y = m • y := by
    induction k with
    | zero => simp
    | succ k ih =>
      have φ_comm : φ ^ (k + 1) * m = φ ^ k * m * φ := by
        simp [φ, pow_succ, Prod.mul_def, mul_right_comm]
      calc _ = α ^ k * (φ ^ k * m) • (α * φ • y) := by
            rw [φ_comm, mul_smul (φ ^ k * m), smul_mul', α_fixed, pow_succ, mul_assoc]
        _ = m • y := by rw [y_eq, ih]
  have stable (m : FrobGal) : ∃ o : T, m • y = 1 ⊗ₜ o * y := by
    obtain ⟨z, hz⟩ : y ∣ m • y := hy.dvd
    have z_fixed : φ • z = z := by
      simpa [mul_smul, hz, y_eq, hy.mul_right_inj, ← mul_assoc] using smul_y_eq 1 m
    obtain ⟨o, ho⟩ := exists_one_tmul_eq_of_frobenius_smul_eq z_fixed
    exact ⟨o, by rw [hz, ho, mul_comm]⟩
  refine ⟨y, hy, stable, fun s k hs ↦ ?_⟩
  -- `φ ^ k s` acts trivially on the Witt vectors of the residue field of `O^♭`,
  -- so its factor `o` is `1`
  have weil_fix : ((ofAdd k, s) : FrobGal) • y = y := by
    obtain ⟨o, ho⟩ := stable (ofAdd k, s)
    have h_one : (1 : WittVector p (IsLocalRing.ResidueField OFlat)) ⊗ₜ[ℤ_[p]] o = 1 := by
      simpa [ho, (hy.map _).mul_eq_right] using map_toWittResidue_smul_of_isWeilPair hs y
    obtain rfl : o = 1 := includeRight_injective (FaithfulSMul.algebraMap_injective ..) h_one
    simpa [← one_def] using ho
  refine ⟨weil_fix, ?_⟩
  -- `φ ^ k * (1, s) = (ofAdd k, s)` fixes `y`, so `s • y = α ^ k * y`
  have h_mul : φ ^ k * ((1, s) : FrobGal) = (ofAdd k, s) := by simp [φ, ← ofAdd_nsmul]
  show ((1, s) : FrobGal) • y = _
  rw [← smul_y_eq k (1, s), h_mul, weil_fix]

/-- If `‖1 - b‖ < 1` and `f ≠ 0`, then `b ∈ ℚ̄_p` has an `f`-th root `a` with `‖1 - a‖ < 1`. -/
lemma exists_root_near_one {b : PadicAlgCl p} {f : ℕ} (hf : f ≠ 0) (hb : ‖1 - b‖ < 1) :
    ∃ a : PadicAlgCl p, a ^ f = b ∧ ‖1 - a‖ < 1 := by
  -- otherwise all roots of `X ^ f - b` are at distance at least `1` from `1`, so `1 ≤ ‖1 - b‖`
  by_contra! h_far
  have h_roots (w : PadicAlgCl p) (hw : w ∈ (X ^ f - C b).roots) :
      1 ≤ ‖1 - algebraMap (PadicAlgCl p) (PadicAlgCl p) w‖ :=
    h_far w (by simpa [sub_eq_zero] using (mem_roots'.1 hw).2)
  exact hb.not_ge (by
    simpa [monic_X_pow_sub_C, hf] using pow_le_norm_aeval _ 1 zero_le_one h_roots)

/-- If `toGp` is an open embedding, a continuous character `ν` that is trivial on inertia near `1`
is, on the preimage of some open subgroup of `G_p`, trivial on inertia (the `g` for which
`(toGp g, 0)` is a Weil pair) and at distance less than `1` from `1`. -/
lemma exists_openSubgroup_trivial_on_inertia_and_norm_sub_lt_one [TopologicalSpace Γ]
    (h_emb : IsOpenEmbedding 𝒥.toGp) (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1, IsWeilPair (toGp g) 0 → ν g = 1) :
    ∃ U : OpenSubgroup (Gp p), ∀ g : Γ, toGp g ∈ U →
      (IsWeilPair (toGp g) 0 → ν g = 1) ∧ ‖1 - (ν g).val‖ < 1 := by
  have h_close : ∀ᶠ g : Γ in 𝓝 1, ‖1 - (ν g).val‖ < 1 := by
    simpa [dist_eq_norm'] using Metric.continuous_iff'.mp (Units.continuous_val.comp hν) 1 1 one_pos
  have h_near : ∀ᶠ g : Γ in nearOne Γ, (IsWeilPair (toGp g) 0 → ν g = 1) ∧ ‖1 - (ν g).val‖ < 1 :=
    (nearOne_eq_nhds_one h_emb).le (hν_inertia.and h_close)
  obtain ⟨U, hU⟩ := NonarchimedeanGroup.is_nonarchimedean _ (mem_comap'.mp h_near)
  exact ⟨U, fun g hg ↦ hU hg rfl⟩

/-- Let `toGp` be an open embedding and `U` an open subgroup of `G_p`. The preimage of `U` contains
an arithmetic Frobenius `φ` for some `p ^ f` with `f ≠ 0`, and the `φ ^ k * i` with `i` in inertia
are dense in it: a closed set that contains them contains the whole preimage. -/
lemma exists_isFrob_and_dense [TopologicalSpace Γ]
    (h_emb : IsOpenEmbedding 𝒥.toGp) (U : OpenSubgroup (Gp p)) :
    ∃ (f : ℕ) (φ : Γ), f ≠ 0 ∧ toGp φ ∈ U ∧ IsFrob (intQpBar p) (p ^ f) (toGp φ) ∧
      ∀ S : Set Γ, IsClosed S →
        (∀ (k : ℕ) (i : Γ), toGp i ∈ U → toGp i ∈ inertiaGroup (Gp p) (intQpBar p) →
          φ ^ k * i ∈ S) →
        ∀ g : Γ, toGp g ∈ U → g ∈ S := by
  -- `V` is the absolute Galois group of a finite extension of `ℚ_p`, of residue degree `f`
  let V : OpenSubgroup (Gp p) := U ⊓ ⟨𝒥.toGp.range, h_emb.isOpen_range⟩
  obtain ⟨h_local, ⟨e, f, ⟨hef, hq, -⟩, -⟩, -⟩ := IsLocalGalois.of_finite V
  obtain ⟨⟨⟨_, hφU, φ, rfl⟩, hφ⟩, h_dense, -⟩ := h_local.frobenius_spec
  refine ⟨f, φ, right_ne_zero_of_mul (hef.trans_ne index_ne_zero_of_finite), hφU,
    by rwa [hq, residueCard_padic] at hφ, fun S hS h_mem g hg ↦ ?_⟩
  -- `toGp g` lies in `V`, hence in the closure of the products, which lie in the image of `S`
  have h_closure : toGp g ∈ _root_.closure (𝒥.toGp '' S) := by
    refine map_mem_closure (f := Subtype.val) (by fun_prop) (h_dense hφ ⟨toGp g, hg, g, rfl⟩) ?_
    rintro _ ⟨⟨k, ⟨_, hiU, i, rfl⟩, hi⟩, rfl⟩
    exact ⟨φ ^ k * i, h_mem k i hiU hi, by simp⟩
  exact h_emb.isClosed_iff'.mp hS g h_closure

/-- For a unit `z` of `Bmax ⊗ T`, the elements `(1 ⊗ x) * z` span `Bmax ⊗ T` over `Bmax`. -/
lemma span_range_one_tmul_mul_eq_top {z : Bmax ⊗[ℤ_[p]] T} (hz : IsUnit z) :
    Submodule.span Bmax (Set.range fun x : T ↦ 1 ⊗ₜ x * z) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun w ↦ ?_
  obtain ⟨v, rfl⟩ : ∃ v : Bmax ⊗[ℤ_[p]] T, v * z = w := hz.unit.mulRight_bijective.2 w
  induction v with
  | tmul b x =>
    simpa [← smul_mul_assoc, smul_tmul'] using
      Submodule.smul_mem _ b (Submodule.subset_span ⟨x, rfl⟩ :
        1 ⊗ₜ x * z ∈ Submodule.span Bmax (Set.range fun x : T ↦ 1 ⊗ₜ x * z))
  | add v₁ v₂ h₁ h₂ => simpa [add_mul] using add_mem h₁ h₂

end New.Period

/-!
## Local conditions for characters and for avatars with vanishing type

The local conditions `New.GaloisRep.IsFiniteTypeAt`, `New.GaloisRep.IsGoodAt`,
`New.GaloisRep.HasJumpsAt` and `New.GaloisRep.PolyKillsAt` for characters, at a valuation subring A
of Ω over a place w of E.
-/

namespace New.GaloisRep

open _root_.NumberField _root_.Matrix.GeneralLinearGroup _root_.Polynomial _root_.GRHReadable.New.Period _root_.QuotientGroup _root_.GRHReadable.New.AlgHeckeChar

section FiniteInertiaImage

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E]
  {A : ClosurePlace} {μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ} {m : Type} [Fintype m] [DecidableEq m]

/-- A continuous character with finite image on the inertia group of A is trivial on the elements
of inertia near 1. -/
lemma eventually_eq_one_of_finite_image_inertia (hμ : Continuous μ)
    (hfin : (μ '' inertiaGroup Gal(Ω/E) A).Finite) :
    ∀ᶠ s : Gal(Ω/E) in nhds 1, s ∈ inertiaGroup Gal(Ω/E) A → μ s = 1 := by
  -- The set of values `≠ 1` on inertia is finite, hence closed, and its preimage misses `1`.
  have h_closed : IsClosed (μ ⁻¹' {z ∈ μ '' inertiaGroup Gal(Ω/E) A | z ≠ 1}) :=
    (hfin.sep fun z ↦ z ≠ 1).isClosed.preimage hμ
  filter_upwards [h_closed.compl_mem_nhds (by simp)] with s hs hs_inertia
  by_contra h_ne
  exact hs ⟨Set.mem_image_of_mem μ hs_inertia, h_ne⟩

/-- The map of a chart L at A from the decomposition group to Gal(ℚ̄_ℓ/ℚ_ℓ) is an open embedding. -/
lemma isOpenEmbedding_toGp (L : PadicPlaceEmbedding E A ℓ) :
    Topology.IsOpenEmbedding L.toGp := by
  obtain ⟨-, h_open, -⟩ := L.inducesPlace
  exact h_open

/-- The form of `eventually_eq_one_of_finite_image_inertia` along a chart L at A: the character is
trivial at the s near 1 in the decomposition group for which (`L.toGp s`, 0) is a Weil pair. -/
lemma eventually_eq_one_of_isWeilPair_zero [L : PadicPlaceEmbedding E A ℓ]
    (hμ : Continuous μ) (hfin : (μ '' inertiaGroup Gal(Ω/E) A).Finite) :
    ∀ᶠ s : decompGroup Gal(Ω/E) A in nhds 1,
      IsWeilPair (L.toGp s) 0 → μ.domRestrict (decompGroup Gal(Ω/E) A) s = 1 :=
  (continuousAt_subtype_val.eventually (eventually_eq_one_of_finite_image_inertia hμ hfin)).mono
    fun _ hs h_pair ↦ hs (L.isWeilPair_zero_iff.1 h_pair)

end FiniteInertiaImage

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [EmbeddedNumberField E]
  {A : ClosurePlace} {w : FinPlace E} {μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ}
  {m : Type} [Fintype m] [DecidableEq m]

variable [IsTotallyComplex E] (θ : AlgHeckeChar E)

/-! ### Avatars of algebraic Hecke characters -/

variable (w) in
/-- Local-global compatibility at w for the avatar r of θ, whose infinity type is n. At every A over
w: (a) r is of finite type at A; (b) its jump at τ is −n(τ) for the τ that come from charts at A;
(c) for m = 0 or 1 and every s whose inverse is a Frobenius for the power q^m, q the norm of w,
there is x in E_w^× of order m with local Artin symbol the class of s, and X − ι(θ(x)) kills s. -/
def AvatarCompatAt : Prop :=
  ∀ ⦃A : ValuationSubring Ω⦄, IsPlaceOver A w →
    let r : GalRep ℓ E (Fin 1) := (scalar (Fin 1)).comp θ.avatar
    -- (a) finite type, (b) the jump at `τ` is minus the exponent of `θ`
    IsFiniteTypeAt r A ∧
    HasJumpsAt r A (fun τ : E →+* ℂ ↦ {-θ.infinityType τ}) ∧
    -- (c) `s` is in inertia (`m = 0`) or a geometric Frobenius (`m = 1`)
    ∀ s : Gal(Ω/E), ∀ m ≤ (1 : ℕ), ∀ h : IsFrob A (w.q ^ m) s⁻¹,
      ∃ x : (w.adicCompletion E)ˣ,
        Valued.v x.val = .exp (-m) ∧
        localArtin Gal(Ω/E) A w x = (⟨s, inv_mem h.1⟩ : decompGroup Gal(Ω/E) A) ∧
        PolyKillsAt r A s (X - C (ιℓ (θ.character (locIdele w x))))

/-- Suppose local-global compatibility `AvatarCompatAt` holds at w for θ, with infinity type n, and
θ is unramified at w. Then at every place A of Ω over w, the avatar r of θ (a) is good (unramified
if ℓ is a unit at A, crystalline above ℓ). (b) Its Hodge–Tate jump multiplicities at the embeddings
τ coming from charts at A equal those of the single weight −n(τ), which is the role of the relation
`Eq` against the sets {−n(τ)}. (c) X − ι(θ(ϖ_w)) kills every geometric Frobenius at A, ϖ_w being the
chosen uniformiser (`heckeCoeff`). -/
lemma AvatarCompatAt.isSphericalAbove_of_unramified {θ : AlgHeckeChar E} (h_av : AvatarCompatAt w θ)
    (h_unr : New.CharUnramifiedAt θ.character w) :
    IsSphericalAbove ((scalar (Fin 1)).comp (avatar θ)) Eq (fun τ : E →+* ℂ ↦ {-θ.infinityType τ}) w
      (X - C (ιℓ (heckeCoeff θ.character ∅ w))) := by
  intro A hA
  obtain ⟨h_fin, h_jump, h_kill⟩ := h_av hA
  -- `isGoodAt_iff`: good means of finite type with inertia killed by `X - 1`.
  refine ⟨isGoodAt_iff.2 ⟨h_fin, fun s hs ↦ ?_⟩, h_jump, fun s hs ↦ ?_⟩
  · -- Inertia comes from local units, on which `θ` is trivial.
    obtain ⟨x, hx, -, hs_poly⟩ := h_kill s 0 zero_le_one (inv_mem hs)
    simpa [h_unr.apply_locIdele_eq_zpow x, hx] using hs_poly
  · -- A Frobenius element comes from a uniformiser.
    obtain ⟨x, hx, -, hs_poly⟩ := h_kill s 1 le_rfl (by simpa using hs)
    simpa [h_unr.apply_locIdele_eq_zpow x, hx, heckeCoeff] using hs_poly

end New.GaloisRep
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.PeriodMatrixBasis
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Ainf end GRHReadable.New.Period.Ainf
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Period matrices over a chart: lattice bases and existence for crystalline lattices

This file studies period matrices over a chart `c` (`New.Lift.Chart`). `A_inf ⊂ B⁺ = A_max[1/p]` are
the period rings `New.Period.Ainf`, `New.Period.BPlus`, and `amaxImage` is the image of `A_max` in
`B⁺`. A chart gives a subring `S` of `A_inf` with elements `z` and `E`. Here `E` is `ξ` times a
unit, and `ξ` generates the kernel of `θ`. `S_B` denotes `New.Lift.Chart.bicommutant`. Write
`μ = [ε] - 1` (`New.Period.mu`) and `τ = [ε^{1/p}] - 1` (`New.Period.tau`). Then `E τ` is `μ` times
a unit.

## Main definitions and results

* `New.Lift.Chart.IsPeriodMatrix`: period matrices `U` over `B⁺` of height `h`.
* `New.Lift.Chart.IsPeriodMatrix.exists_basis`: a basis `Q`, `Z` for `U`
  (`New.Lift.Chart.IsPeriodBasis`): the `x` over `A_inf` with `E ^ h x ∈ U S_B ^ d` are the `S`-span
  of the columns of a nonsingular matrix `Q`.
* `New.Lift.Chart.IsChartOf.exists_mem_bicommutant_of_fixed`: elements of `New.Period.Bmax` fixed by
  `Γ` come from `c.bicommutant`, an `S`-subalgebra of `New.Period.BPlus` in which `p` is invertible
  (defined as a commutant, `New.Lift.Chart.bicommutant`).
* `New.Lift.Chart.IsChartOf.exists_isPeriodMatrixOf`: if the Hodge–Tate jumps lie in `[-a, b]`, an
  invariant basis `M` gives the period matrix `(E τ) ^ a M` of height `a + b`
  (`New.Lift.Chart.IsPeriodMatrix`).

Notions from other files:
* `New.Period.mu`, `New.Period.tau`, `New.Period.xi`: The elements μ = [ε] − 1, τ = [ε^{1/p}] − 1
  and ξ = ∑_{i<p} [ε^{1/p}]^i of A_inf, with ξτ = μ; brackets denote Teichmüller lifts, and ε = (1,
  ζ_p, ζ_{p²}, …) is `New.Period.epsTilt`.
* `New.Lift.Chart.z`, `New.Lift.Chart.E`: For a chart, the images in S of X and of the series X^e
  A + p, A a unit of Λ[[X]]. Here Λ = `New.Lift.WittFq` = W(F_{p^f}).
* `New.Period.jump`: The multiplicity of an integer as a Hodge–Tate jump of ρ at an embedding.
* `New.Lift.Chart.IsChartOf`: The field of the chart contains the field fixed by the image of j:
  Γ → G_p: every g in G_p that fixes Λ pointwise and fixes θ(z) lies in the image of j.
* `New.Lift.Chart.extendToBPlus`: a chosen `S`-linear extension to `B⁺` of an `S`-linear map
  `A_inf → A_inf`; it maps `amaxImage` into itself.
* `New.Period.frobEnd`: the Frobenius endomorphism `φ` of the period rings.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

/-!
## Lifting the exponent and bases for period matrices

Denominators are bounded uniformly: first in `A_max`, then in `A_inf` by
`New.Period.exists_Ainf_eq_of_contraction`.
-/

section PeriodMatrixBasis

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.Ainf _root_.GRHReadable.New.Period.BPlus _root_.Fintype _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Function _root_.Function _root_.Algebra _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Period.Amax _root_.Fact _root_.GRHReadable.Ideal _root_.Ideal

variable {p : ℕ} [ThePrime p] {d : Type}
  (c : Chart) [Fintype d] [DecidableEq d]
  (U : Matrix d d BPlus) (h : ℕ) (v : Ainfˣ)

/-! ### Lifting the exponent -/

namespace Chart

/-- For every `a`, the element `[ε] ^ p ^ a - 1 = φ^a μ` of `A_inf` is associated to the product
of `τ = [ε^{1/p}] - 1` and the `φ^b E = c.frobE b` for `b ≤ a`. Here `[ε]` is the Teichmüller lift
of `epsTilt`. -/
lemma associated_teichmuller_pow_p_pow_sub_one (a : ℕ) :
    Associated (WittVector.teichmuller p epsTilt ^ p ^ a - 1)
      (tau * ∏ b ∈ Finset.range (a + 1), (c.frobE b).val) := by
  -- `φ^b μ` is `φ^b τ · φ^b E` up to a unit, since `E τ` and `μ` are associated, and
  -- `φ^(b + 1) τ = φ^b μ`.
  have h_step (b : ℕ) : Associated (frobEnd^[b] mu) (frobEnd^[b] tau * (c.frobE b).val) := by
    have h_map := c.associated_E_mul_tau_mu.map (frobEnd ^ b : Ainf →+* Ainf)
    rw [map_mul, RingHom.coe_pow] at h_map
    rw [frobE, c.coe_phi_pow, mul_comm]
    exact h_map.symm
  rw [← map_pow, ← iterate_frobEnd_mu]
  induction a with
  | zero => simpa using h_step 0
  | succ a ih =>
    refine (h_step (a + 1)).trans ?_
    rw [Finset.prod_range_succ, ← mul_assoc, Function.iterate_succ_apply, frobEnd_tau]
    exact ih.mul_right _

/-- For a chart `c`, take `S` to be its ring inside `A_inf` and `φ` the Frobenius of `S`. The chart
is a Λ-algebra map Λ[[X]] → A_inf sending a series X^e A + p to `E`, which is ξ times a unit. Then
for `n ≠ 0`, the element `[ε] ^ n - 1` of `A_inf` is associated to the product of
`τ = [ε^{1/p}] - 1` with the `φ^a(E) = c.frobE a` for `a ≤ v_p(n)`, where `[ε]` is the Teichmüller
lift of `epsTilt`, ε = (1, ζ_p, ζ_{p²}, …) ∈ O^♭. -/
lemma associated_teichmuller_pow_sub_one {n : ℕ} (hn : n ≠ 0) :
    Associated (WittVector.teichmuller p epsTilt ^ n - 1)
      (tau * ∏ a ∈ Finset.range (padicValNat p n + 1), (c.frobE a).val) := by
  -- Write `n = m p ^ v` with `p ∤ m` and `x = [ε] ^ p ^ v`. Then `x ^ m - 1` is `x - 1` times the
  -- unit `1 + x + ⋯ + x ^ (m - 1)`.
  refine Associated.trans ?_ (c.associated_teichmuller_pow_p_pow_sub_one (padicValNat p n))
  set x : Ainf := WittVector.teichmuller p epsTilt ^ p ^ padicValNat p n with hx
  have h_theta : theta (x - 1) = 0 := by simp [hx, theta_teichmuller, untilt_epsTilt]
  have h_unit : IsUnit (∑ i ∈ .range (n.divMaxPow p), x ^ i) :=
    isUnit_geom_sum (fun h_unit ↦ (h_unit.map theta).ne_zero h_theta)
      (Nat.not_dvd_divMaxPow (out : p.Prime).one_lt hn)
  have h_pow : WittVector.teichmuller p epsTilt ^ n = x ^ n.divMaxPow p := by
    rw [hx, ← pow_mul, mul_comm, Nat.divMaxPow_mul_pow_padicValNat]
  rw [h_pow, ← mul_geom_sum]
  exact associated_mul_unit_left _ _ h_unit

/-- For `n ≠ 0`, the element `[ε] ^ n - 1` divides `τ E (p ^ v_p(n) + β z)` in `A_inf` for some
`β`. -/
lemma exists_tau_mul_E_eq_mul_epsTilt_pow_sub_one {n : ℕ} (hn : n ≠ 0) :
    ∃ α β : Ainf,
      tau * c.E * (p ^ padicValNat p n + β * c.z) = α * (.teichmuller p epsTilt ^ n - 1) := by
  -- `[ε] ^ n - 1` is `τ E` times the product of the `φ^a E`, `1 ≤ a ≤ v_p(n)`, up to a unit, and
  -- each `φ^a E` is `p` modulo `z`.
  obtain ⟨α, hα⟩ : WittVector.teichmuller p epsTilt ^ n - 1 ∣
      tau * ∏ a ∈ Finset.range (padicValNat p n + 1), (c.frobE a).val :=
    (c.associated_teichmuller_pow_sub_one hn).dvd
  have h_factor (a : ℕ) :
      Ideal.Quotient.mk (span {c.z.val}) (c.frobE a).val = Ideal.Quotient.mk (span {c.z.val}) p :=
    mk_span_eq_iff_dvd_sub.mpr (c.dvd_iff_coe_dvd.mp (c.z_dvd_frobE_sub_p a))
  obtain ⟨β, hβ⟩ : c.z.val ∣
      ∏ a ∈ Finset.range (padicValNat p n), (c.frobE (a + 1)).val - p ^ padicValNat p n := by
    rw [← mk_span_eq_iff_dvd_sub, map_prod, map_pow]
    simp only [h_factor, Finset.prod_const, Finset.card_range]
  rw [Finset.prod_range_succ', show (c.frobE 0).val = c.E by simp [frobE]] at hα
  exact ⟨α, β, by linear_combination hα - tau * c.E * hβ⟩

end Chart

end New.Lift

end PeriodMatrixBasis

/-!
## Period matrices of crystalline lattices with bounded jumps

`ρ` is a representation of `Γ` on a free `ℤ_p`-module with basis `e` (matrices
`New.Period.repMatrix ρ e g`), `𝒥.toGp` maps `Γ` onto an open subgroup of `Gal(ℚ̄_p/ℚ_p)`, and `c`
is a chart for it (`hc : IsChartOf c 𝒥.toGp`). Here `Bmax = BPlus [1/μ]`, `BdRPlus ⊂ BdR` with
`t = tUnit`, `hodgeMatrix P k = P diag (t ^ k i)`, `hodgeFil s` is the filtration `t ^ s BdRPlus`,
and the prime `p` is fixed by the instance `[ThePrime p]`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.PeriodMatrixFrame
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
namespace GRHReadable.New.Period.Witt end GRHReadable.New.Period.Witt
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The frame theorem for a period matrix, with Frobenius and Galois action on the frame

The frame theorem `New.Lift.Chart.IsPeriodMatrix.exists_frame` for a period matrix `U`
(`New.Lift.Chart.IsPeriodMatrix`) over a chart with ring `S ⊂ A_inf`: the basis `Q`, `Z` of
`New.Lift.Chart.IsPeriodMatrix.exists_basis` is completed by partial inverses of `Q` and `Z`, a
Frobenius matrix `B` over `S`, and the Galois action on `Z`. The key point is `p ∤ det Q`; it rests
on

* `New.Lift.Chart.exists_det_ne_zero`: a nonzero determinant from a separating set of rows;
* `New.exists_mulVec_eq_zero_and_forall_comp_eq`: Artin's minimal support argument over a valuation
  ring, applied to the reduction of `Q` modulo `p` over the tilt `O^♭`.

Here `π` is `WittVector.constantCoeff`, the reduction `A_inf → O^♭` modulo `p`, `ainfToBPlus` is the
map `A_inf → B⁺`, and `(n, g)` in `New.Period.FrobGal` acts as `φ ^ n g`.

Notions from other files:
* `New.Lift.Chart.E`: The image in S of the series X^e A + p; it equals ξ times a unit of A_inf.
* `New.Lift.Chart.bicommutant`: The S-subalgebra S_B of those y in B⁺ whose multiplication commutes
  with every S-linear endomorphism of B⁺ that maps `New.Period.amaxImage` into itself.
* `New.Period.tau`: The element τ = [ε^{1/p}] − 1 of A_inf, where the brackets denote the
  Teichmüller lift.
* `New.Lift.Chart.S`: For a chart, the Λ-subalgebra S of A_inf that is the image of the chart's map
  Λ[[X]] → A_inf.
* `New.Lift.Chart`: A chart: a Λ-algebra map Λ[[X]] → A_inf, Λ = W(F_{p^f}), sending X to a non-unit
  Teichmüller lift z = [u] and a series X^e A + p, A a unit, to ξ times a unit.

## Relation to the literature

Known result: Kisin lattice (Breuil–Kisin module) of a crystalline lattice. Only existence is proved
here, of a frame over A_inf with a Frobenius matrix over S, which spans the crystalline periods up
to powers of E. Finite height is not stated, and there is no equivalence of categories. The proof
works directly by linear retractions onto the Breuil–Kisin ring, without slope theory or étale
φ-modules. Source: M. Kisin, Crystalline representations and F-crystals, Progr. Math. 253 (2006),
459–496; Bhatt–Morrow–Scholze, Integral p-adic Hodge theory, Publ. IHÉS 128 (2018), 4.26–4.34;
Cais–Liu, On F-crystalline representations, Doc. Math. 21 (2016).
-/

namespace New.Lift.Chart

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.BPlus _root_.Algebra _root_.GRHReadable.Matrix _root_.Matrix _root_.MulSemiringAction _root_.GRHReadable.Function _root_.Function _root_.Witt _root_.GRHReadable.New.Period.Witt _root_.GRHReadable.RingHom _root_.RingHom _root_.Algebra.RingHom _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.PreTilt
open _root_.WittVector renaming constantCoeff → π

variable {p : ℕ} [ThePrime p] {d : Type _} {c : Chart} [Fintype d] [DecidableEq d]

/-- The frame theorem. Let `U` be a period matrix of height `h` with Frobenius factor `v`; among
other things, `U` over `B⁺` divides `(E τ) ^ h` with τ = [ε^{1/p}] − 1, and `φ U = v U F` with `F`
over `S_B` = `c.bicommutant`. There are `Q`, `L` over `A_inf`, `Z`, `Z'` over `B⁺` and `B` over `S`
such that: (a) `Q L = τ ^ h`; (b) `Z` has entries in `S_B`; (c) `U Z = E ^ h Q`; (d) `Z' Z = E ^ h`;
(e) `φ Q = v Q B`; (f) if `g` satisfies `c.FixesThetaZ` (fixes Λ and θ(z)), then `g(Z) = Z G` for
some `G` over `A_inf`. Scalars stand for scalar matrices.

This proves the case of Kisin's theorem on the φ-module of a crystalline lattice over the
Breuil–Kisin ring that is used: it is stated for matrices, starts from a given period matrix over
`B⁺`, and says nothing on finite height. -/
lemma IsPeriodMatrix.exists_frame {U : Matrix d d BPlus} {h : ℕ} {v : Ainfˣ}
    (hU : c.IsPeriodMatrix U h v) :
    ∃ (Q L : Matrix d d Ainf) (Z Z' : Matrix d d BPlus) (B : Matrix d d c.S),
      Q * L = tau ^ h • 1 ∧
      (∀ (i : d) (j : d), Z i j ∈ c.bicommutant) ∧
      U * Z = c.E.val ^ h • Q.map ainfToBPlus ∧
      Z' * Z = c.E.val ^ h • 1 ∧
      Q.map frobEnd = v • (Q * B.map (↑)) ∧
      ∀ g : Gp p, c.FixesThetaZ g → ∃ G : Matrix d d Ainf,
        g • Z = Z * Matrix.map G ainfToBPlus := by
  -- Take the basis `Q`, `Z` of `exists_basis`. Frobenius gives `B`; the key point is `p ∤ det Q`,
  -- after which every solution of `U Y = E ^ h X` has `X` in the span of `Q` over `Ainf`.
  -- `hspan`: if `U y = E ^ h x` with `y` over `S_B`, then `x ∈ Q S ^ d`.
  -- `hdvd`: if `U y = E ^ h x`, `p ∤ δ` and `δ` divides the row `l Q`, then `δ ∣ l ⬝ᵥ x`.
  obtain ⟨Q, Z, hQ₀, hZ, hUZ, hspan, hdvd⟩ := hU.exists_basis
  obtain ⟨U', hUU'⟩ := hU.exists_mul_eq_smul_one
  -- `hφU : φ U = v U F` with `F` over `S_B`
  obtain ⟨F, -, hF, -, hφU⟩ := hU.exists_frob
  -- `φ E` and `p` have inverses `u`, `q` in `S_B`.
  obtain ⟨u, hu, huE⟩ := c.exists_bicommutant_mul_phi_E_eq_one
  obtain ⟨q, hq, hqp⟩ := c.exists_bicommutant_mul_p_eq_one
  -- `hφ : Q B = v⁻¹ φ(Q)` with `B` over `S`
  obtain ⟨B, hφ⟩ := exists_mul_map_eq_frobenius_smul hZ hUZ hspan hF hφU hu huE
  have h_smul_Q : ((.ofAdd 1, 1) : FrobGal) • Q = Q.map frobEnd := rfl
  have hB : Q.map frobEnd = v • (Q * B.map (↑)) := by simp [hφ, ← h_smul_Q]
  have hB₀ : π B.det.val ≠ 0 := constantCoeff_det_ne_zero hQ₀ hB
  have hp : ¬↑p ∣ Q.det :=
    not_dvd_det_of_frobenius
      (constantCoeff_eq_zero_of_p_dvd_mulVec hQ₀ hUZ hspan hZ hq hqp) hφ hB₀
      (hU.exists_eq_mul_smul_of_forall_smul_eq hZ hUZ)
  -- Every solution of `U Y = E ^ h X` has `X = Q L` over `Ainf`, by `hdvd` and `p ∤ det Q`.
  have hQ {X : Matrix d d Ainf} {Y : Matrix d d BPlus}
      (hY : U * Y = c.E.val ^ h • X.map ainfToBPlus) : ∃ L : Matrix d d Ainf, Q * L = X :=
    exists_mul_eq_of_mul_eq_smul hQ₀ hdvd hp hY
  have hUU'_eq : U * U' = c.E.val ^ h • (tau ^ h • (1 : Matrix d d Ainf)).map ainfToBPlus := by
    simp [-map_pow, *, map_smul', smul_smul, ← mul_pow]
  obtain ⟨L, hL⟩ := hQ hUU'_eq
  obtain ⟨Y, rfl⟩ : Q.map ainfToBPlus ∣ U := map_dvd_of_forall_mul_eq_smul_map hUU' hQ
  -- Cancel `Q` in `Q Y Z = E ^ h Q`, as `det Q ≠ 0`.
  have h_det_eq : (Q.map ainfToBPlus).det = ainfToBPlus Q.det := (ainfToBPlus.map_det Q).symm
  have h_regular : IsLeftRegular (Q.map ainfToBPlus).det := by
    rw [h_det_eq]
    exact mul_right_injective₀ (by simpa using hQ₀)
  have h_QYZ : Q.map ainfToBPlus * (Y * Z) = Q.map ainfToBPlus * (c.E.val ^ h • 1) := by
    simp [hUZ, ← mul_assoc]
  have hYZ : Y * Z = c.E.val ^ h • 1 := (isRegular_of_isLeftRegular_det h_regular).left h_QYZ
  refine ⟨Q, L, Z, Y, B, hL, hZ, hUZ, hYZ, hB, fun g hg ↦ ?_⟩
  obtain ⟨ρ, hact⟩ := hU.exists_mul_smul_eq_of_fixesThetaZ hUZ hg
  obtain ⟨G, hG⟩ := hQ hact
  -- Now `U g(Z) = E ^ h Q G = U Z G`; cancel `U`.
  have h_UgZ :
      Q.map ainfToBPlus * Y * g • Z = Q.map ainfToBPlus * Y * (Z * G.map ainfToBPlus) := by
    rw [hact, ← hG, Matrix.map_mul, ← smul_mul_assoc, ← hUZ,
      Matrix.mul_assoc (Q.map ainfToBPlus * Y) Z (G.map ainfToBPlus)]
  exact ⟨G, isLeftRegular_iff_mulVec_injective.mpr hU.mulVec_injective h_UgZ⟩

end New.Lift.Chart
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.RadiusLemma
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The radius lemma: after Frobenius a frame is a constant basis times a unit over A

The radius lemma for a chart (`New.Lift.Chart`): a subring S of A_inf, the image of Λ⟦X⟧, where
Λ = W(𝔽_{p^𝔣}) are the constants; the image z of X is a Teichmüller lift, and E = z^e·(unit) + p is
an associate of ξ. Further A = `New.Period.Amax`, B⁺ = A[1/p] = `New.Period.BPlus`, φ is the
Frobenius, and t is a Galois element with `c.FixesThetaZ t`.

* `New.Lift.Chart.exists_E_pow_mul_eq_tau_pow_mul_iff`: A_inf[1/τ] ∩ S_B[1/E] = S.
* `New.Lift.Chart.tau_mul_z_dvd_smul_sub`: τz divides ty − y in B⁺ for every y in S_B.
* `New.Lift.Chart.radius_lemma`: if tz = [ε]z, Z has entries in S_B with Z'·Z = E^h and tZ = Z·G for
  some G over A_inf, and 3e ≤ p^l, then φ^l(Z) = φ^l(E)^b·C·V with C constant and V invertible over
  A (`New.Lift.Chart.IsRadiusFactorization`).

Notions from other files:
* `New.Period.tau`, `New.Period.mu`, `New.Period.xi`: the elements τ = [ε^{1/p}] − 1, μ = [ε] − 1
  and ξ of A_inf, with ξτ = μ; `New.Period.theta` is Fontaine's map θ : A_inf → O_C.
* `New.Lift.Chart.ainfToBPlus`: the structure ring homomorphism from A_inf to B⁺.
* `New.Lift.Chart.bicommutant`: the S-subalgebra S_B of the y in B⁺ whose multiplication commutes
  with every S-linear endomorphism of B⁺ that preserves the image of A. It contains p⁻¹ and is the
  p-adic closure of S[E/p] with p inverted (`New.Lift.Chart.adjoinEDivPClosure_eq_bicommutant`).
* `New.Lift.Chart.FixesThetaZ`: `c.FixesThetaZ t` says that t fixes the constants Λ and θ(z).

## Relation to the literature

Known result: Dwork's trick, giving an integral crystalline comparison with a uniform denominator.
Here `radius_lemma` gives φ^l(Z) = φ^l(E)^b·C·V, with C fixed by every g that fixes Λ and V
invertible over A_max. Whenever e·A ≤ p^l·δ, the y with Vy natural modulo E^A span at least
p^{4δ}S^d.
Source: M. Kisin, Crystalline representations and F-crystals, Progr. Math. 253 (2006), Lemma 1.2.6;
M. Kisin, Potentially semi-stable deformation rings, JAMS 21 (2008), Lemma 2.2; B. Bhatt,
P. Scholze, Prismatic F-crystals and crystalline Galois representations (2023), proof of Thm 5.6.

See also `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

namespace New.Lift.Chart

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.BPlus _root_.GRHReadable.Matrix _root_.Matrix _root_.Algebra _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.WittVector _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.Function _root_.Function _root_.NeZero _root_.GRHReadable.RingHom _root_.RingHom _root_.Algebra.RingHom _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

variable {p : ℕ} [ThePrime p] {c : Chart} {d : Type} [Fintype d] [DecidableEq d] {t : Gp p}

/-! ### The action of t and the radius lemma -/

/-- `p` divides `xi`, hence `E` and `z ^ e`, in `Amax`; so `p ^ n` divides `z ^ N` there for
`e * n ≤ N`. -/
lemma exists_z_pow_eq {n N : ℕ} (h_le : c.e * n ≤ N) :
    ∃ y : Amax, ainfToBPlus c.z ^ N = p ^ n * algebraMap Amax BPlus y := by
  -- `xi = p * Amax.xiDivP` in `Amax`, and `xi` divides the image of `z ^ e * (unit) + p`.
  have h_p_dvd_xi : (p : Amax) ∣ algebraMap Ainf Amax xi := ⟨Amax.xiDivP, p_mul_X.symm⟩
  have p_dvd : (p : Amax) ∣ algebraMap Ainf Amax c.z ^ c.e := by
    simpa [(c.unitSeries.isUnit.map _).map, ← coe_z_eq_seriesMap_X] using
      h_p_dvd_xi.trans (map_dvd (algebraMap Ainf Amax) c.associated_xi.dvd')
  obtain ⟨y, hy⟩ : (p : Amax) ^ n ∣ algebraMap Ainf Amax c.z ^ N := by grw [p_dvd, ← pow_mul, h_le]
  exact ⟨y, by simpa [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap Amax BPlus) hy⟩

/-- One step of the radius lemma. Let `c` be a chart with z = `c.z`, S = `c.S` and
S_B = `c.bicommutant`, and let t ∈ G_p fix Λ and θ(z) (`c.FixesThetaZ t`) with t•z = [ε]z. Let Y
over B⁺ and G over A_inf satisfy t•Y = YG with τ·z dividing every entry of G − 1
(τ = [ε^{1/p}] − 1), fix a row index i, q, n ∈ ℕ and a row W over S_B, and suppose q•Y_i − z^{n+1}·W
is the image of a row over A_inf. Then each entry p^{v+1}·W_j lies in S + z·S_B, where v is the
p-adic valuation of n + 1. -/
lemma exists_ainfToBPlus_eq_p_pow_mul_sub_z_mul (ht_fixes : c.FixesThetaZ t)
    (ht_z : t • c.z.val = teichmuller p epsTilt * c.z.val)
    {G : Matrix d d Ainf} {Y : Matrix d d BPlus} (hY : t • Y = Y * G.map ainfToBPlus)
    (hG : ∀ i j : d, tau * c.z ∣ (G - 1) i j) {i : d} {n q : ℕ} {A : d → Ainf} {W : d → BPlus}
    (hW : ∀ j : d, W j ∈ c.bicommutant)
    (hA : ∀ j : d, ainfToBPlus (A j) = q • Y i j - ainfToBPlus c.z ^ (n + 1) * W j) (j : d) :
    ∃ s : c.S, ∃ W' ∈ c.bicommutant,
      ainfToBPlus s = p ^ (padicValNat p (n + 1) + 1) * W j - ainfToBPlus c.z * W' := by
  set v : ℕ := padicValNat p (n + 1)
  -- Lifting the exponent for `[ε]`.
  obtain ⟨α, β, hα⟩ :
      ∃ α β : Ainf, tau * c.E * (p ^ v + β * c.z) = α * (teichmuller p epsTilt ^ (n + 1) - 1) :=
    c.exists_tau_mul_E_eq_mul_epsTilt_pow_sub_one n.succ_ne_zero
  obtain ⟨r, hr⟩ : c.z ∣ c.E - p := c.z_dvd_E_sub_p
  -- Both `G - 1` and `t • W - W` are divisible by `tau * z`.
  obtain ⟨D, hD⟩ : ainfToBPlus (tau * c.z) ∣
      ∑ l : d, W l * ainfToBPlus ((G - 1) l j) - ainfToBPlus (mu + 1) ^ (n + 1) * (t • W j - W j) :=
    (univ.dvd_sum fun l _ ↦ (map_dvd ainfToBPlus (hG l j)).mul_left (W l)).sub
      ((tau_mul_z_dvd_smul_sub ht_fixes (hW j)).mul_left _)
  -- In `A * G - t • A` the terms in `Y` cancel. What is left is `z ^ (n + 1)` times
  -- `([ε] ^ (n + 1) - 1) * W j - tau * z * D`; multiply by `α`, use `hα` and `E = p + z * r`.
  let W'' : BPlus := ainfToBPlus α * D - ainfToBPlus (p ^ v • r + β * c.E) * W j
  have h_lte : ainfToBPlus (tau * c.E * (p ^ v + β * c.z) - p ^ v • tau * (c.E - p : c.S)) =
      ainfToBPlus (α * (teichmuller p epsTilt ^ (n + 1) - 1) - p ^ v • tau * (c.z * r : c.S)) := by
    rw [hα, hr]
  have hY_ij : q • (t • Y) i j = q • (Y * G.map ainfToBPlus) i j := by rw [hY]
  have h_expand : ainfToBPlus (α * (∑ l : d, A l * G l j - t • A j)) =
      ainfToBPlus (tau * c.z ^ (n + 1)) * (p ^ (v + 1) * W j - ainfToBPlus c.z * W'') := by
    linear_combination (norm :=
      (simp [W'', ← smul_algebraMap_eq_algebraMap_smul t (A _), smul_sub, hA, ht_z, mu, mul_sub,
         mul_assoc, mul_apply, ← mul_sum, sub_mul, Matrix.one_apply, sub_eq_zero]
       ring) )
      -ainfToBPlus c.z ^ (n + 1) *
          (ainfToBPlus α * hD + W j * h_lte) -
        ainfToBPlus α * hY_ij
  -- Divide by `tau * z ^ (n + 1)` in `Ainf` and apply the `S_B`-linear projection onto `S_B`.
  have h_dvd : ainfToBPlus (tau * c.z ^ (n + 1)) ∣
      ainfToBPlus (c.E ^ 0 * (α * (∑ l : d, A l * G l j - t • A j))) := by
    rw [pow_zero, one_mul]
    exact ⟨_, h_expand⟩
  obtain ⟨x, hx⟩ : tau * c.z ^ (n + 1) ∣ α * (∑ l : d, A l * G l j - t • A j) :=
    tau_mul_z_pow_dvd_of_dvd_E_pow_mul h_dvd
  have h_quotient : ainfToBPlus x = p ^ (v + 1) * W j - ainfToBPlus c.z * W'' := by
    simpa [hx, ne_zero_of_map c.theta_z_ne_zero] using h_expand
  refine ⟨c.adicBasis.coord c.oneIndex x, _, c.extendedCoord_mem_bicommutant c.oneIndex W'', ?_⟩
  have h_proj : c.extendedCoord c.oneIndex (ainfToBPlus x) =
      c.extendedCoord c.oneIndex (p ^ (v + 1) * W j - ainfToBPlus c.z * W'') := by
    rw [h_quotient]
  simpa [extendToBPlus_ainfToBPlus, map_p_pow_mul, hW, extendedCoord_oneIndex_eq_self,
    extendToBPlus_mul] using h_proj

/-- Let `c` be a chart with z = `c.z`, S = `c.S` and S_B = `c.bicommutant`, and let t ∈ G_p fix Λ
and θ(z) (`c.FixesThetaZ t`) with t•z = [ε]z. Let `ev` : S⟦X⟧ → B⁺ be an S-algebra map with
z^{p^l} = p²·ev(X) and z ∣ ev(X). Let Y, W be matrices over B⁺ and G a matrix over A_inf with
t•Y = YG, with τ·z dividing every entry of G − 1 (τ = [ε^{1/p}] − 1), W over S_B and Y = 1 + z·W.
Then every entry p²·φ^l(W_ij), with φ = `frobEnd`, equals ev(f) for some f ∈ S⟦X⟧. -/
lemma exists_ev_eq_frobEnd_pow (ht_fixes : c.FixesThetaZ t)
    (ht_z : t • c.z.val = teichmuller p epsTilt * c.z.val) {l : ℕ}
    {ev : c.S⟦X⟧ →ₐ[c.S] BPlus} (hX : ainfToBPlus c.z ^ p ^ l = p ^ 2 * ev X)
    (hz : ainfToBPlus c.z ∣ ev X) {G : Matrix d d Ainf} {Y W : Matrix d d BPlus}
    (hY : t • Y = Y * G.map ainfToBPlus) (hG : ∀ i j : d, tau * c.z ∣ (G - 1) i j)
    (hW : ∀ i j : d, W i j ∈ c.bicommutant) (hYW : Y = 1 + ainfToBPlus c.z • W) (i j : d) :
    ∃ f : c.S⟦X⟧, ev f = p ^ 2 * (frobEnd ^ l) (W i j) := by
  -- Successive approximation in powers of `ev X`, for which `BPlus` is separated as `z ∣ ev X`.
  have h_hausdorff : IsHausdorff (span {ev X}) BPlus := by
    refine ⟨fun x hx ↦ c.eq_zero_of_z_pow_dvd fun n ↦ ?_⟩
    grw [hz, smodEq_span_pow_iff_dvd.mp (hx n), sub_zero]
  -- The family: `p ^ (n - v_p n! + 2) * φ ^ l (W' j)` for the rows `W'` over `S_B` such that
  -- `q • Y i - z ^ (n + 1) * W'` is a row over `Ainf`; row `i` of `W` is one, with `n = 0`.
  let Row : Type :=
    {x : ℕ × (d → BPlus) //
      (∀ j : d, x.snd j ∈ c.bicommutant) ∧
      ∃ q : ℕ, ∃ A : d → Ainf, ∀ j : d,
        ainfToBPlus (A j) = q • Y i j - ainfToBPlus c.z ^ (x.fst + 1) * x.snd j}
  let g (x : Row) : BPlus :=
    p ^ (x.val.fst - padicValNat p x.val.fst ! + 2) * (frobEnd ^ l) (x.val.snd j)
  have h_start :
      ∀ k : d, ainfToBPlus (row 1 i k) = 1 • Y i k - ainfToBPlus c.z ^ (0 + 1) * W i k := by
    simp [hYW, one_apply, apply_ite, -algebraMap_smul]
  have h_ev_smul :
      ∀ F : c.S⟦X⟧, ev.toAddMonoidHom ((X : c.S⟦X⟧) • F) = ev X • ev.toAddMonoidHom F := by
    simp
  suffices step : ∀ x : Row, ∃ (f : c.S⟦X⟧) (x' : Row), g x = ev f + ev X * g x' by
    simpa [g] using mem_range_of_approx (π := (X : c.S⟦X⟧)) (π' := ev X) ev.toAddMonoidHom
      h_ev_smul g step ⟨(0, W i), hW i, 1, row 1 i, h_start⟩
  -- Each member is a value of `ev` plus `ev X` times a member with `n + 1` in place of `n`.
  rintro ⟨⟨n, W_row⟩, hW_row, q, A, hA⟩
  choose s W' hW' hs using exists_ainfToBPlus_eq_p_pow_mul_sub_z_mul ht_fixes ht_z hY hG hW_row hA
  set v : ℕ := padicValNat p (n + 1)
  let a : ℕ := n + 1 - padicValNat p (n + 1)!
  -- The exponents match because `v_p (n + 1)! = v + v_p n! ≤ n + 1`.
  have h_exp : n - padicValNat p n ! + 2 = a + v + 1 := sub_padicValNat_factorial_add_two_eq n
  refine ⟨C (p ^ a * (c.φ ^ l) (s j)), ⟨(n + 1, W'), hW', p ^ (v + 1) * q,
    p ^ (v + 1) • A + fun j ↦ c.z.val ^ (n + 1) * s j, fun j ↦ ?_⟩, ?_⟩
  · -- The new row is `p ^ (v + 1) • A + z ^ (n + 1) * s`, and `p ^ (v + 1) * W_row - s = z * W'`.
    suffices h_ring :
        (p : BPlus) ^ (v + 1) * ((q : BPlus) * Y i j - ainfToBPlus c.z ^ (n + 1) * W_row j) +
            ainfToBPlus c.z ^ (n + 1) * ((p : BPlus) ^ (v + 1) * W_row j - ainfToBPlus c.z * W' j) =
          (p : BPlus) ^ (v + 1) * q * Y i j - ainfToBPlus c.z ^ (n + 1 + 1) * W' j by
      simpa [hA, hs] using h_ring
    ring
  · -- Apply `φ ^ l` to `hs j`; the factor `p ^ 2` turns `ev X` into `φ ^ l z`.
    suffices h_ring :
        (p : BPlus) ^ (a + v + 1) * (frobEnd ^ l) (W_row j) =
          (p : BPlus) ^ a *
              ((p : BPlus) ^ (v + 1) * (frobEnd ^ l) (W_row j) -
                (p : BPlus) ^ 2 * ev X * (frobEnd ^ l) (W' j)) +
            ev X * ((p : BPlus) ^ (n + 1 - padicValNat p (n + 1)! + 2) * (frobEnd ^ l) (W' j)) by
      simpa [g, h_exp, ← frobEnd_pow_ainfToBPlus, hX, hs, C_eq_algebraMap,
        Subalgebra.algebraMap_def, -RingHom.coe_pow] using h_ring
    ring

/-- For `3 * e ≤ p ^ l` there is an `S`-algebra map `ev₀ : S⟦X⟧ → Amax` with
`z ^ (p ^ l) = p ^ 2 * ev₀ X` in `BPlus`: it evaluates at `X = p * T`, where
`z ^ (p ^ l) = p ^ 3 * T` with `T` in the `p`-adically complete ring `Amax`. -/
lemma exists_algHom_z_pow_eq_p_pow_two_mul {l : ℕ} (hl : 3 * c.e ≤ p ^ l) :
    ∃ ev₀ : c.S⟦X⟧ →ₐ[c.S] Amax,
      ainfToBPlus c.z ^ p ^ l = p ^ 2 * algebraMap Amax BPlus (ev₀ X) := by
  obtain ⟨T, hT⟩ := exists_z_pow_eq ((mul_comm c.e 3).trans_le hl)
  obtain ⟨ev₀, h₀⟩ : ∃ ev₀ : c.S⟦X⟧ →ₐ[c.S] Amax, ev₀ X = p * T :=
    exists_algHom_X_eq c.S (mem_span_singleton.mpr (dvd_mul_right (p : Amax) T))
  exact ⟨ev₀, by simp [h₀, hT, pow_succ, mul_assoc]⟩

/-- The conclusion of the radius lemma for a matrix `Z` over `BPlus`, exponents `l` and `b`, a
matrix `V` invertible over `Amax` and a matrix `C` over `BPlus`. -/
structure IsRadiusFactorization (c : Chart) (Z : Matrix d d BPlus) (l b : ℕ)
    (V : (Matrix d d Amax)ˣ) (C : Matrix d d BPlus) : Prop where
  /-- Every `g` in `G_p` that fixes the constants Λ fixes `C`. -/
  smul_C_eq : ∀ g : Gp p, FixesLambda c.f g → g • C = C
  /-- After `l` Frobenius steps, `Z` is `φ ^ l (E) ^ b` times `C * V`. -/
  map_frobEnd_eq :
    Z.map frobEnd^[l] = (c.frobE l).val ^ b • (C * V.val.map (algebraMap Amax BPlus))
  /-- For `e * A ≤ p ^ l * δ`, the `y` with `V y` natural modulo `E ^ A` span at least
  `p ^ (4 * δ) • S ^ d`. -/
  pow_smul_mem_span (A δ : ℕ) (h_le : c.e * A ≤ p ^ l * δ) (x : d → c.S) :
    p ^ (4 * δ) • x ∈
      Submodule.span c.S (natCongruentSet c (V.val.map (algebraMap Amax BPlus)) A)

end New.Lift.Chart
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Limit.CrystallineLimit
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period.nsmulRange end GRHReadable.New.Period.nsmulRange
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Uniform period bounds and limits of crystalline lattices with bounded jumps

Let `A = New.Period.Amax` and `B = New.Period.Bmax`, with tensor products over `ℤ_p`. A continuous,
trace-nondegenerate `p`-adic limit of continuous crystalline representations with jumps in `[0, h]`
is crystalline. The limit is formulated through representations of the group ring `ℤ_p[G]`,
restricted along a multiplicative map from a local Galois group.

## Main definitions and results

* `New.Period.IsCrystallineUpTo`: crystalline with all Hodge–Tate jumps (`New.Period.jump`) in [0,
  h].
* `New.Period.PadicRep`: a matrix representation of Γ over Q̄_p, bundled with its index set.
* `New.Lift.uniform_period_bound`: one element `a` of the period ring `A = New.Period.Amax` bounds
  the denominators of the periods of all crystalline `ℤ_p`-lattices with Hodge–Tate jumps in
  `[0, h]` (`New.Period.IsCrystallineUpTo`). The element `a` is chosen for the given `Γ`, with its
  `OverGp Γ p` instance (the map `toGp` to `G_p`), and for the given `h`.
* `New.Period.exists_finite_groupRing_quotient`: the image of `ℤ_p[G]` in finitely many continuous
  representations is a finite free `ℤ_p`-algebra with the properties
  `New.Period.IsFiniteGroupRingQuotient`.
* `New.Period.isCrystalline_of_trace_limit`: the limit theorem.

Notions from other files:
* `New.Period.IsCrystalline`: T is crystalline: the elements of B⊗T fixed by all of Γ span B⊗T over
  B.
* `New.Period.Amax`: Colmez's period ring A_max, the p-adic completion of A_inf[X]/(pX − ξ).
* `New.Period.Bmax`: The period ring B = B^+[1/μ] (Colmez's B_max, used in place of Fontaine's
  B_cris), over which crystalline representations are defined; B^+ = A[1/p] is `New.Period.BPlus`.
* `New.IsTraceNondeg`: for a representation r, any x in the span of r(G) with tr(x r(g)) = 0 for all
  g is zero.
* `OverGp Γ p`: a group Γ with a homomorphism `toGp` to G_p = Gal(Q̄_p/Q_p) whose image is open.
* `New.Period.fixedPeriods ρ B F`: the elements of B ⊗ T fixed by `toGp g ⊗ ρ g` for F-almost all g.
* `New.Lift.Chart` c with `c.IsChartOf j`: a chart W(F_q)⟦X⟧ → A_inf with coefficients `WittFq c.f`,
  sending X to z; `IsChartOf j` says that every g in G_p that fixes `WittFq c.f` pointwise and fixes
  θ(z) lies in j(Γ).
* `New.Lift.AdicBasis I A`: for an ideal I of a ring Λ and a Λ-module A, a topological basis of A
  for the I-adic topology, with coordinate forms.

## Relation to the literature

Known; see `Lib.PadicHodge.Limit.TraceLimit` and `Lib.PadicHodge.RadiusLemma` for sources.
-/

/-! ## Crystalline modules with Hodge–Tate jumps in [0, h] -/

namespace New.Period

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Module

variable {p : ℕ} [ThePrime p]
  {Γ T R : Type} [Group Γ] [OverGp Γ p] [AddCommGroup T] [Module ℤ_[p] T] [CommRing R] [Module R T]
  [Algebra ℤ_[p] R] [IsScalarTower ℤ_[p] R T]

/-- For `T` flat over `ℤ_p`, the map `A ⊗ T → B ⊗ T` (`periodTensorMap`) induced by the inclusion
of `A = Amax` in `B = Bmax` and the identity of `T` is injective. -/
lemma periodTensorMap_injective [Flat ℤ_[p] T] :
    Function.Injective (periodTensorMap Amax Bmax (LinearMap.id : T →ₗ[ℤ_[p]] T)) :=
  Flat.rTensor_preserves_injective_linearMap (Algebra.algHom ℤ_[p] Amax Bmax).toLinearMap
    (injective_BPlus_Bmax.comp injective_Amax_BPlus)

/-- The representation is crystalline and all its Hodge–Tate jumps, at every γ: R → C_p, lie in
[0, h]. -/
def IsCrystallineUpTo (h : ℕ) (ρ : Representation R Γ T) : Prop :=
  IsCrystalline ρ ∧ ∀ (γ : R →ₐ[ℤ_[p]] ℂ_[p]) (k : ℤ), jump ρ γ k ≠ 0 → 0 ≤ k ∧ k ≤ h

/-- For a Z_p-linear map u from T to square matrices over Q̄_p and a vector v, the Z_p-linear
map sending x to u(x)v. -/
noncomputable abbrev applyVec {m : Type*} [Fintype m] (u : T →ₗ[ℤ_[p]] Matrix m m (PadicAlgCl p))
    (v : m → PadicAlgCl p) : T →ₗ[ℤ_[p]] m → PadicAlgCl p :=
  (Matrix.mulVecBilin ℤ_[p] ℤ_[p]).flip v ∘ₗ u

end New.Period

/-! ## The uniform period bound -/

/-!
## Limits of crystalline representations in group-ring form

A continuous, trace-nondegenerate `p`-adic limit of continuous crystalline representations with
jumps in `[0, h]` is crystalline.

Representations of a compact group `G` are extended to the group ring (`New.Period.groupRingHom`)
and restricted along a multiplicative map `w : Δ →* ℤ_p[G]` from a local Galois group
(`New.Period.viaGroupRing`).
-/

section CrystallineLimit

namespace New.Period

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Matrix _root_.Matrix _root_.MonoidAlgebra _root_.Submodule _root_.MonoidAlgebra.Submodule _root_.GRHReadable.Finset _root_.Finset _root_.LinearMap _root_.Algebra _root_.TensorProduct.Algebra _root_.Module _root_.Matrix.Module _root_.GRHReadable.New.Lift _root_.GRHReadable.New.Period.nsmulRange _root_.NeZero _root_.ContinuousMap _root_.GRHReadable.Set _root_.Set _root_.Metric _root_.IsLocalRing _root_.Module.IsLocalRing _root_.PadicInt _root_.WittVector

variable {p : ℕ} [ThePrime p]
  {G Δ κ I : Type} [Group G] [Group Δ] [OverGp Δ p] [TopologicalSpace G] [CompactSpace G]
  {ι : I → Type} [∀ η, Finite (ι η)]
  (w : Δ →* ℤ_[p][G]) (σ : PadicRep G p) {R : PadicRep G p}

/-- For a matrix representation σ: G→GL_m(Q̄_p), the Z_p-algebra homomorphism from the group
ring Z_p[G] to m×m matrices over Q̄_p extending σ. -/
noncomputable abbrev groupRingHom : ℤ_[p][G] →ₐ[ℤ_[p]] Matrix σ.Index σ.Index (PadicAlgCl p) :=
  MonoidAlgebra.lift ℤ_[p] (Matrix σ.Index σ.Index (PadicAlgCl p)) G
    ((Units.coeHom (Matrix σ.Index σ.Index (PadicAlgCl p))).comp σ.rep)

/-- For a multiplicative map w: Δ→Z_p[G] and a matrix representation σ of G over Q̄_p, the matrix
representation of Δ sending g to σ(w(g)), σ extended linearly. -/
noncomputable abbrev viaGroupRing : Representation (PadicAlgCl p) Δ (σ.Index → PadicAlgCl p) :=
  matrixRep ((groupRingHom σ).toMonoidHom.comp w).toHomUnits

variable (Δ) in
/-- `q : ℤ_p[G] → T` and the maps `u s` from `T` to matrices over `Q̄_p` indexed by `(τ s).Index`
present `T` as a finite free quotient of the group ring `ℤ_p[G]` through which the representations
`τ s` factor; along any multiplicative map `w : Δ → ℤ_p[G]`, `T` is crystalline with jumps in
`[0, h]` if all `τ s`, read along `w`, are. -/
structure IsFiniteGroupRingQuotient (τ : κ → PadicRep G p) (T : AlgCat ℤ_[p])
    (q : ℤ_[p][G] →ₐ[ℤ_[p]] T)
    (u : ∀ s : κ, T →ₐ[ℤ_[p]] Matrix (τ s).Index (τ s).Index (PadicAlgCl p)) : Prop where
  /-- `T` is free as a `ℤ_p`-module. -/
  free : Free ℤ_[p] T
  /-- `T` is finitely generated as a `ℤ_p`-module. -/
  finite : Module.Finite ℤ_[p] T
  /-- `T` is a quotient of the group ring. -/
  surjective : (⇑q).Surjective
  /-- The extension of `τ s` to the group ring (`groupRingHom`) is `u s ∘ q`. -/
  factors : ∀ (s : κ) (y : ℤ_[p][G]), u s (q y) = groupRingHom (τ s) y
  /-- The kernel of `q` is the common kernel of these extensions. -/
  apply_eq_zero_iff : ∀ y : ℤ_[p][G], q y = 0 ↔ ∀ s : κ, groupRingHom (τ s) y = 0
  /-- If every `τ s`, read along `w`, is crystalline with jumps in `[0, h]`, so is `Δ` acting on `T`
  by left multiplication with `q (w g)`. -/
  isCrystallineUpTo : ∀ {h : ℕ} {w : Δ →* ℤ_[p][G]},
    (∀ s : κ, IsCrystallineUpTo h (viaGroupRing w (τ s))) →
      IsCrystallineUpTo h (actionRep ℤ_[p] T (q.toMonoidHom.comp w))

/-- A finite free module over `Amax` is `p`-adically separated and complete: the bundle of
`eq_zero_of_forall_mem_nsmulRange` and `exists_forall_sub_mem_nsmulRange_of_sub_mem`. -/
lemma separated_and_complete_of_free (M : Type) [AddCommGroup M] [Module Amax M] [Free Amax M]
    [Module.Finite Amax M] :
    (∀ x : M, (∀ k : ℕ, x ∈ nsmulRange (p ^ k) M) → x = 0) ∧
    ∀ s : ℕ → M, (∀ {k m : ℕ}, k ≤ m → s k - s m ∈ nsmulRange (p ^ k) M) →
      ∃ x : M, ∀ k : ℕ, s k - x ∈ nsmulRange (p ^ k) M := by
  simpa only [isAdicComplete_iff, isHausdorff_iff, isPrecomplete_iff, SModEq.sub_mem, sub_zero,
    mem_span_pow_smul_top_iff] using isAdicComplete_of_free (S := Amax) (M := M) (.span {↑p})

/-- In a finite free `Amax`-module, an element that lies in `p ^ k M` for every `k` is zero. -/
lemma eq_zero_of_forall_mem_nsmulRange {M : Type} [AddCommGroup M] [Module Amax M] [Free Amax M]
    [Module.Finite Amax M] {x : M} (hx : ∀ k : ℕ, x ∈ nsmulRange (p ^ k) M) : x = 0 :=
  (separated_and_complete_of_free M).left x hx

/-- In a finite free `Amax`-module, a sequence `s` with `s k - s m ∈ p ^ k M` for `k ≤ m` has a
limit `x`: `s k - x ∈ p ^ k M` for every `k`. -/
lemma exists_forall_sub_mem_nsmulRange_of_sub_mem {M : Type} [AddCommGroup M] [Module Amax M]
    [Free Amax M] [Module.Finite Amax M] {s : ℕ → M}
    (hs : ∀ {k m : ℕ}, k ≤ m → s k - s m ∈ nsmulRange (p ^ k) M) :
    ∃ x : M, ∀ k : ℕ, s k - x ∈ nsmulRange (p ^ k) M :=
  (separated_and_complete_of_free M).right s hs

end New.Period

end CrystallineLimit
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Limit.TraceLimit
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
namespace GRHReadable.New.Period.hodgeTateMaps end GRHReadable.New.Period.hodgeTateMaps
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hodge–Tate jumps with bounded denominators and local conditions at limits of traces

The multiplicities of Hodge–Tate jumps can be read from traces with uniformly bounded denominators,
which lets jumps pass to `p`-adic limits of representations. These bounded denominators are used to
prove `New.GaloisRep.local_clauses_of_trace_limit`.

## Overview of this theory

One period ring `B = New.Period.Bmax` defines crystalline and potentially crystalline
representations `T` of a group `Γ` mapping to `G_p = Gal(ℚ̄_p/ℚ_p)`, such as `G_K` with `K/ℚ_p`
finite. This ring is Colmez's `B_max`, not Fontaine's `B_cris`, and their comparison is not
formalised. `B` also gives a linear Frobenius and the crystalline cocycles `Z_f(T)`. The Hodge–Tate
jumps of `T` form a multiset of integers, defined via `ℂ_p ⊗ T`.

* `New.Period.ax_mem_closure_fixedField`, `New.Period.tate_eq_zero_of_cyclotomicGp_twist`: for a
  subgroup `J` of `G_p`, `ℂ_p^J` lies in the closure of `ℚ̄_p^J`. An element of `ℂ_p(i)`, `i ≠ 0`,
  fixed by an open subgroup is `0`.
* `New.Period.IsAdmissible.of_jointly_injective`: being crystalline, or potentially crystalline,
  passes to subrepresentations of finite direct sums.
* `New.Period.crysCocycles.finrank_eq`: let `T` be a potentially crystalline `ℤ_p`-lattice with
  jumps `J`. Then `Z_f(T)` is finitely generated of rank `rk T + n · #(negative jumps)`, where `n`
  is the index of the image of `Γ` in `G_p`.
* `New.GaloisRep.local_clauses_of_trace_limit`: let `r` be a continuous Galois representation with
  non-degenerate trace form. Let its trace be a uniform limit of linear combinations of traces of
  continuous representations unramified or crystalline at a place `A`. Require finitely many
  approximations, or the same jumps for all terms. Then `r` is unramified or crystalline at `A`. Its
  jumps follow if their multiplicities are compatible with the limit. A polynomial killing an
  element `s` at `A` passes to `r`, given bounded degrees and convergence weighted by each
  coefficient.

The development proves only the parts of the standard theory that it uses: of the Ax–Sen–Tate
theorem only Ax's weaker form, and of Tate's theorem only the statement on `H⁰`. The notions below
take the place of Fontaine's admissible representations, of the Weil–Deligne representation and of
the Bloch–Kato rank formula. For local–global compatibility of automorphic Galois representations,
only the passage to limits is proved, with `r` given. Crystalline means that the invariants span
`B ⊗ T`.

In place of the Weil–Deligne representation stands `New.Period.linearFrob`. For `s ∈ Γ` and `m ∈ ℕ`,
it is a chosen `B`-linear endomorphism of `B ⊗ T`. It agrees with `φ^m s ⊗ s` on `D_pcris(T)` when
one exists, where `φ` is the Frobenius of `B`. In place of `H¹_f` stands the rank of `Z_f(T)`.

Organisation of `Lib.PadicHodge`. (1) `PeriodRings`: Ax's theorem, `A_inf`, Fontaine's map `θ`,
`B`, the period `t` of `ℤ_p(1)`, `B_dR`. (2) `TateSen`: Tate's theorem, invariants of `B_dR`.
(3) `Crystalline`: `Basic` (definitions, twists), `HodgeTateJumps`, `Regularity` (regularity of
`B`, using `Kisin`). (4) `BlochKato`: the rank, by the fundamental exact sequence; duality is in
`Lib.ClassField.LocalDuality.CrystallineDuality`. (5) `Limit`: the trace-limit theorem.

## Main definitions and results

* `New.Period.exists_uniform_trace_sum_eq_jump`: the multiplicity of one jump is `t` times a sum of
  traces with coefficients of norm at most `1`, where `t` is the same for every crystalline lattice
  with jumps in `[0, n]` and depends only on `Γ`, `n` and the jump.

Notions from other files:
* `New.GaloisRep.HasJumpsAt`: For each local datum at `A` with embedding `e` and each `g` in
  `Gal(ℚ̄_ℓ/ℚ_ℓ)`, the Hodge–Tate jumps of `r` at `g`, with multiplicity, are `J` at the embedding
  `ι_ℓ⁻¹ ∘ g⁻¹ ∘ e` of `E` in `ℂ`.
* `New.Period.IsKilledBy`: the form of `PolyKillsAt` above ℓ. For a Weil pair (s, k), with s acting
  on residues as x ↦ x^(1/ℓ^k), it says that the representation T is potentially crystalline. It
  also says that P kills the operator β = `linearFrob` on `Bmax ℓ` ⊗ T, which acts as φ^k s on the
  elements fixed by all g near 1.
* `New.Period.IsPotentiallyCrystalline`: the elements of B⊗T fixed by all g with j(g) near 1 span
  B⊗T over B.

## Relation to the literature

Known result: Limits of crystalline representations with bounded weights are crystalline. Here the
hypothesis is a uniform limit of traces with unbounded coefficients and ranks, and crystallinity is
Liu's theorem applied to the image of the group ring. The file also proves limit formulas for the
multiplicities of jumps and for killing polynomials. Source: T. Liu, Torsion p-adic Galois
representations and a conjecture of Fontaine, Ann. Sci. ENS 40 (2007) 633–674; L. Berger, Limites de
représentations cristallines, Compositio Math. 140 (2004) 1473–1498; for the passage from traces to
the image of the group ring, P. Wake, C. Wang-Erickson, Deformation conditions for
pseudorepresentations, Forum Math. Sigma 7 (2019).
-/

/-!
## Bounded denominators of Hodge–Tate projectors for jumps in [0, n]

Here the instance `𝒥 : OverGp Γ p` gives a map from `Γ` to the absolute Galois group of `ℚ_p`.
`New.Period.IsCrystallineUpTo n ρ` says that `ρ` is crystalline with all jumps in `[0, n]`.
`New.Period.jump` is the multiplicity of a jump.
-/

section HodgeTateProjectors

open _root_.Module _root_.GRHReadable.Matrix _root_.Matrix _root_.IsScalarTower _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Function _root_.Function _root_.Algebra _root_.IsScalarTower.Algebra _root_.Submodule.Quotient _root_.GRHReadable.New.Period.BdRPlus _root_.algebraMap

/-- The diagonal matrix with entry `1` at the indices `i` with `k i = w` and `0` elsewhere: the
projector onto the coordinates of Hodge–Tate weight `w`. -/
def New.Period.jumpProjector {α A : Type*} [DecidableEq α] [Ring A] (w : ℤ) (k : α → ℤ) :
    Matrix α α A :=
  diagonal fun i ↦ if w = k i then 1 else 0

end HodgeTateProjectors

/-!
## Goodness, jumps and killing polynomials at limits of traces

The conditions are `New.GaloisRep.IsGoodAt` (unramified off ℓ, crystalline above ℓ),
`New.GaloisRep.JumpsRelAt` (a relation on the multiplicities of the Hodge–Tate jumps) and
`New.GaloisRep.PolyKillsAt` (a polynomial kills a given element). Off ℓ these are linear relations
in the group ring, which pass to the limit because the trace form is non-degenerate
(`New.IsTraceNondeg`). Above ℓ one first bounds all jumps, so that the periods have bounded
denominators, and then reduces to such relations.
-/

section LocalLimit

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Polynomial _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Module _root_.Matrix.Module _root_.Metric _root_.IsUltrametricDist _root_.Submodule _root_.MonoidAlgebra.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.hodgeTateMaps _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Function _root_.Function _root_.LinearMap _root_.GRHReadable.New.Period.Amax _root_.Filter

/-- If the combinations of the traces of the `ρ η x` with coefficients `a η x` tend uniformly on `G`
to `b` times the trace of `r`, they do so uniformly on the group ring `ℤ_ℓ[G]`: for each `ε > 0`,
eventually along `F` the error is at most `ε` at every `y`. Representations act on the group ring
by `groupRingHom`, their linear extension; `⟨r⟩` is `r` as a `PadicRep`. -/
lemma New.GaloisRep.eventually_trace_sub_sum_mem_closedBall {ℓ : ℕ} [ThePrime ℓ] {G m I : Type}
    [Group G] [Fintype m] [DecidableEq m] {r : G →* GL m (PadicAlgCl ℓ)} {ι : I → Type}
    [∀ η : I, Fintype (ι η)] {F : Filter I} {a : (η : I) → ι η → PadicAlgCl ℓ}
    {ρ : (η : I) → ι η → PadicRep G ℓ} {b : PadicAlgCl ℓ}
    (h_conv : TendstoUniformly
      (fun (η : I) (g : G) ↦ ∑ x : ι η, a η x * ((ρ η x).rep g).val.trace)
      (fun g : G ↦ b * (r g).val.trace) F)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η : I in F, ∀ y : ℤ_[ℓ][G],
      b * (groupRingHom ⟨r⟩ y).trace - ∑ x : ι η, a η x * (groupRingHom (ρ η x) y).trace ∈
        closedBall 0 ε := by
  -- The coefficients of y have norm at most 1, and the norm is ultrametric. (`using!`: the
  -- coefficients act through their coercion to `ℚ̄_ℓ`, which plain `using` does not match.)
  filter_upwards [tendstoUniformly_iff.mp h_conv ε hε] with η hη y
  simpa [lift_apply, Finsupp.sum, mul_sum, univ.sum_comm, smul_sub, smul_sum] using!
    norm_sum_le_of_forall_le_of_nonneg hε.le fun g _ ↦ (norm_smul ..).trans_le
      ((mul_le_of_le_one_left (by simp) (y.coeff g).prop).trans (mem_ball_iff_norm.mp (hη g)).le)

/-- Linear relations pass to the limit. Let `r` have non-degenerate trace form, `F` be a proper
filter, `S` a finite set of indices `l`, and let the traces of the `ρ η x` weighted by `a * c l`
tend uniformly to `b l` times the trace of `r`. If the group ring elements `y θ l` satisfy the
relation with coefficients `c l θ x` in each `ρ θ x`, and their combination with coefficients `b l`
has a value `M` in `r` that does not depend on `θ`, then `M = 0`. -/
lemma New.GaloisRep.matrix_eq_zero_of_relation_of_limit {ℓ : ℕ} [ThePrime ℓ] {G m I : Type}
    [Group G] [Fintype m] [DecidableEq m] {r : G →* GL m (PadicAlgCl ℓ)} {ι : I → Type}
    [∀ η : I, Fintype (ι η)] (F : Filter I) [NeBot F] (hr_nondeg : IsTraceNondeg r)
    (a : (η : I) → ι η → PadicAlgCl ℓ) (ρ : (η : I) → ι η → PadicRep G ℓ) (S : Finset ℕ)
    {b : ℕ → PadicAlgCl ℓ} {c : ℕ → (η : I) → ι η → PadicAlgCl ℓ}
    (h_conv : ∀ l : ℕ, TendstoUniformly
      (fun (η : I) (g : G) ↦ ∑ x : ι η, (a * c l) η x * ((ρ η x).rep g).val.trace)
      (fun g : G ↦ b l * (r g).val.trace) F)
    (y : I → ℕ → ℤ_[ℓ][G])
    (hy_rel : ∀ (θ : I) (x : ι θ), ∑ l ∈ S, c l θ x • groupRingHom (ρ θ x) (y θ l) = 0)
    {M : Matrix m m (PadicAlgCl ℓ)}
    (hM_eq : ∀ θ : I, (∑ l ∈ S, b l • groupRingHom ⟨r⟩ (y θ l) : Matrix m m (PadicAlgCl ℓ)) = M) :
    M = 0 := by
  obtain ⟨t₀⟩ : Nonempty I := F.nonempty_of_neBot
  refine hr_nondeg _ ?_ fun g ↦ ?_
  · simp (maxDischargeDepth := 9) [← hM_eq t₀, lift_apply, Finsupp.sum, sum_mem, smul_of_tower_mem,
      mem_span_of_mem]
  -- The trace of M r g is a sum of errors that tend to 0.
  let err (θ : I) (l : ℕ) : PadicAlgCl ℓ := b l * (groupRingHom ⟨r⟩ (y θ l * .single g 1)).trace -
    ∑ x, (a * c l) θ x * (groupRingHom (ρ θ x) (y θ l * .single g 1)).trace
  have h_lim : Tendsto (fun θ ↦ ∑ l ∈ S, err θ l) F (nhds (∑ l ∈ S, 0)) :=
    tendsto_finsetSum S fun l _ ↦ nhds_basis_closedBall.tendsto_right_iff.mpr fun ε hε ↦
      (eventually_trace_sub_sum_mem_closedBall (h_conv l) hε).mono fun θ h ↦ h _
  have h_const (θ : I) : ∑ l ∈ S, err θ l = (M * r g).trace := by
    -- Each `ρ θ x` satisfies the relation, so the sum of its error terms vanishes.
    have h_rel : ∑ x : ι θ, a θ x *
        ((∑ l ∈ S, c l θ x • groupRingHom (ρ θ x) (y θ l)) * ((ρ θ x).rep g).val).trace = 0 := by
      simp [hy_rel]
    simpa [err, ← hM_eq θ, sum_mul, mul_sum, mul_assoc, S.sum_comm] using h_rel
  exact (tendsto_const_nhds_iff.mp (h_lim.congr h_const)).trans sum_const_zero

namespace New.GaloisRep

variable {ℓ : ℕ} [ThePrime ℓ] {E m I : Type} [Field E] [EmbeddedNumberField E] [Fintype m]
  [DecidableEq m] {ι : I → Type} [∀ η : I, Fintype (ι η)]

section Chart

/-- The map `g ↦ χ(g) ^ (-d) · [g]` from the decomposition group at `A` to the group ring, where `χ`
is the cyclotomic character. A representation read along it is its Tate twist by `χ ^ (-d)`. -/
noncomputable def tateTwistHom (A : ClosurePlace) [PadicPlaceEmbedding E A ℓ] (d : ℕ) :
    decompGroup Gal(Ω/E) A →* ℤ_[ℓ][Gal(Ω/E)] :=
  singleHom.comp (((Units.coeHom ℤ_[ℓ]).comp (χ⁻¹ ^ d)).prod (decompGroup Gal(Ω/E) A).subtype)

variable {A : ClosurePlace} [PadicPlaceEmbedding E A ℓ]

/-- Read along `tateTwistHom A d`, an element `g` acts as `χ(g) ^ (-d)` times its action in `σ`. -/
lemma viaGroupRing_tateTwistHom {d : ℕ} {σ : PadicRep Gal(Ω/E) ℓ} (g : decompGroup Gal(Ω/E) A)
    (x : σ.Index → PadicAlgCl ℓ) :
    viaGroupRing (tateTwistHom A d) σ g x = (χ g ^ (-d : ℤ)).val • decompRep σ.rep A g x := by
  simp [tateTwistHom]

/-- If the twist of `σ` by `χ ^ (-d)` is crystalline and every jump of `σ` at `A` has absolute
value at most `d`, then the twist is crystalline with jumps in `[0, 2 d]`: the twist adds `d` to
every jump. -/
lemma isCrystallineUpTo_tateTwistHom {d : ℕ} {σ : PadicRep Gal(Ω/E) ℓ}
    (h_twist : IsCrystalline (viaGroupRing (tateTwistHom A d) σ))
    (h_bound : ∀ (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (k : ℤ),
      jump (decompRep σ.rep A) γ k ≠ 0 → k.natAbs ≤ d) :
    IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) σ) := by
  refine ⟨h_twist, fun γ k hk ↦ ?_⟩
  have h_shift : (k - d).natAbs ≤ d := h_bound γ _ <| by
    rw [← jump_twist_cyclotomicGp _ (viaGroupRing_tateTwistHom (d := d))]
    simpa using hk
  omega

end Chart

/-- The trace of `r` is the uniform limit along `F` of the sums ∑ᵢ a η i · tr ρ η i, where the
`ρ η i` are unramified or crystalline at `A`, and are finitely many or share their jumps. -/
structure IsTraceLimit [PadicIso ℓ] (r : GalRep ℓ E m) (A : ClosurePlace) (F : Filter I)
    (a : (η : I) → ι η → PadicAlgCl ℓ) (ρ : (η : I) → ι η → PadicRep Gal(Ω/E) ℓ) : Prop where
  /-- The limit is continuous. -/
  continuous_limit : Continuous r
  /-- The trace form of the limit is non-degenerate. -/
  isTraceNondeg : IsTraceNondeg r
  /-- Each `ρ η i` is continuous. -/
  continuous_approx (η : I) (i : ι η) : Continuous (ρ η i).rep
  /-- Each `ρ η i` is unramified or crystalline at `A`. -/
  isGoodAt_approx (η : I) (i : ι η) : IsGoodAt (ρ η i).rep A
  /-- There are finitely many `η`, or all `ρ η i` have the same jumps. -/
  finite_or_hasJumpsAt : Finite I ∨
    ∃ J : (E →+* ℂ) → Multiset ℤ, ∀ (η : I) (i : ι η), HasJumpsAt (ρ η i).rep A J
  /-- The combinations of traces converge uniformly along `F` to the trace of `r`. -/
  tendstoUniformly_trace :
    TendstoUniformly (fun (η : I) (g : Gal(Ω/E)) ↦ ∑ i : ι η, a η i * ((ρ η i).rep g).val.trace)
      (fun g : Gal(Ω/E) ↦ (r g).val.trace) F

namespace IsTraceLimit

variable [PadicIso ℓ] {r : GalRep ℓ E m} {A : ClosurePlace} {F : Filter I}
  {a : (η : I) → ι η → PadicAlgCl ℓ} {ρ : (η : I) → ι η → PadicRep Gal(Ω/E) ℓ}

/-- `Amax` has a `p`-adic basis, for the ideal of `ℤ_p` generated by `p`. -/
lemma _root_.GRHReadable.New.Period.nonempty_adicBasis_span_natCast (p : ℕ) [ThePrime p] :
    Nonempty (Lift.AdicBasis (Ideal.span {(p : ℤ_[p])}) Amax) := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  exact nonempty_adicBasis _ PadicInt.maximalIdeal_eq_span_p

/-- The convergence of traces is uniform on the group ring: for every `ε > 0`, eventually along
`F`, the trace of every `y ∈ ℤ_ℓ[Gal(Ω/E)]` on `r` differs by at most `ε` from the combination
∑ᵢ a η i · (trace of `y` on `ρ η i`). -/
lemma eventually_norm_trace_sub_le (h : IsTraceLimit r A F a ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η : I in F, ∀ y : ℤ_[ℓ][Gal(Ω/E)],
      ‖(groupRingHom ⟨r⟩ y).trace - ∑ i : ι η, a η i * (groupRingHom (ρ η i) y).trace‖ ≤ ε := by
  simpa using eventually_trace_sub_sum_mem_closedBall (b := 1) (r := r) (ρ := ρ)
    (by simpa using h.tendstoUniformly_trace) hε

variable [NeBot F]

/-- Relations in the group ring pass to the limit. Let the traces weighted by the coefficients of
the `Q η i` and of `P` converge (`h_coeff`). If the group ring elements `y θ l` satisfy, in each
`ρ θ x`, the relation with the coefficients of `Q θ x`, and their combination with the
coefficients of `P` has in `r` a value `M` that does not depend on `θ`, then `M = 0`. -/
lemma eq_zero_of_relation (h : IsTraceLimit r A F a ρ) {n : ℕ} {P : (PadicAlgCl ℓ)[X]}
    {Q : (η : I) → ι η → (PadicAlgCl ℓ)[X]}
    (h_coeff : ∀ l : ℕ, TendstoUniformly
        (fun (η : I) (g : Gal(Ω/E)) ↦
          ∑ i : ι η, a η i * (Q η i).coeff l * ((ρ η i).rep g).val.trace)
        (fun g : Gal(Ω/E) ↦ P.coeff l * (r g).val.trace) F)
    (y : I → ℕ → ℤ_[ℓ][Gal(Ω/E)])
    (hy_rel : ∀ (θ : I) (x : ι θ),
      ∑ l ∈ range n, (Q θ x).coeff l • groupRingHom (ρ θ x) (y θ l) = 0)
    {M : Matrix m m (PadicAlgCl ℓ)}
    (hM_eq : ∀ θ : I,
      (∑ l ∈ range n, P.coeff l • groupRingHom ⟨r⟩ (y θ l) : Matrix m m (PadicAlgCl ℓ)) = M) :
    M = 0 :=
  matrix_eq_zero_of_relation_of_limit F h.isTraceNondeg a ρ (range n)
    (c := fun l η x ↦ (Q η x).coeff l) h_coeff y hy_rel hM_eq

end IsTraceLimit

end New.GaloisRep

end LocalLimit
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.SiegelLemma
attribute [-instance] _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instNontrivialInfinitePlaceOfHasPrimitiveRoot5040 _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Discriminants of sublattices, Siegel's lemma and a height zeta function of subspaces

Let `E` be a CM field containing a primitive 5040th root of unity, `𝔸f E` its finite adeles and
`Ô E` their integers. A lattice is given by an adelic basis: a matrix over `E`, embedded by
`New.Filling.finAdeleMatrix`, times a matrix over the finite adeles. Subspaces `T` of `E^κ` have
heights relative to the lattice `E^κ ∩ u Ô^κ` of a finite adelic unitary matrix `u : New.Gf E κ`.
Here `d T = New.Filling.sublatticeDiscriminant u.val.val_inv T` is the discriminant of `T ∩ u Ô^κ`;
the first argument proves `u u⁻¹ = 1`.

## Main definitions and results

* `New.Filling.sublatticeBasis`, `New.Filling.sublatticeDiscriminant`: a basis and the discriminant
  of the points of a subspace `V` that `H` makes integral.
* `New.Filling.siegel_lemma`: a subspace of codimension `s` is cut out by `s` short vectors.
* `New.Filling.tsum_sublatticeDiscriminant_inv_le`: an explicit bound for `∑ (d T)⁻¹ ^ (#κ + 1)`
  over the subspaces `T` of `E^κ` of codimension `s`. It follows from `New.Filling.siegel_lemma`:
  each `T` is charged to its tuple of vectors, and a packing bound sums over the lattice.

Notions from other files:
* `New.CMType E`: `E` is a CM number field (it extends `NumberField E` and `IsCMField E`) with a
  chosen complex embedding `Φ v` inducing each infinite place `v`.
* `New.IsPrimitiveMatrix O X`: `X` has entries in `O` and a left inverse with entries in `O`.
* `New.genIndex a`: the inverse of the factor by which a unit `a` scales Haar measure, `0` for a
  non-unit.

## Relation to the literature

Known result: Siegel's lemma over number fields (Bombieri–Vaaler). It is stated for lattices in the
genus of the standard hermitian lattice over a stably unramified CM field
(`New.HasPrimitiveRoot5040`: `E` contains a primitive `5040`-th root of unity). A subspace is cut
out by lattice vectors; a power of the product of their norms is bounded by an explicit constant,
depending on the degree, the codimension and the root discriminant, times its discriminant. Source:
E. Bombieri, J. Vaaler, On Siegel's lemma, Invent. Math. 73 (1983).
-/

noncomputable section

namespace New.Filling

/-! ## Adelic matrices, bases along a kernel, and discriminants of subspaces -/

section GramLiouville

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module

variable {E P σ τ m n k : Type} [Field E] [NumberField E] [IsCMField E] [Fintype P] [Fintype σ]
  [DecidableEq σ] [Field k]

/-! ### Splitting along a kernel -/

/-- The columns of `y` lie in `L` and in the kernel of `A`, and together with the columns of `x`
they form a basis of `L`. `colSpan` is the span of the columns, and `HasLeftInv` says that there is
a left inverse. -/
structure IsKernelExtension (A : Matrix σ P k) (x : Matrix P σ k) (L : Submodule k (P → k)) {s : ℕ}
    (y : Matrix P (Fin s) k) : Prop where
  /-- The number of columns of `y` is the dimension of `L ⊓ ker A`. -/
  finrank_eq : finrank k ↥(L ⊓ A.mulVecLin.ker) = s
  /-- The columns of `x` and `y` together are independent. -/
  hasLeftInv : HasLeftInv (fromCols x y)
  /-- The columns of `x` and `y` together span `L`. -/
  colSpan_fromCols : colSpan (fromCols x y) = L
  /-- The columns of `y` lie in `L`. -/
  colSpan_le : colSpan y ≤ L
  /-- The columns of `y` lie in the kernel of `A`. -/
  mul_eq_zero : A * y = 0
  /-- Only the trivial combination of the columns of `y` lies in the span of those of `x`. -/
  eq_zero_of_mulVec_mem : ∀ t : Fin s → k, y *ᵥ t ∈ colSpan x → t = 0

/-! ### The discriminant of the integral points of a subspace -/

variable [HasPrimitiveRoot5040 E] {L : Matrix σ P (𝔸f E)} {H : Matrix P σ (𝔸f E)}

/-- The discriminant `√[det mᴴ m]` of the lattice of adelic points of `V` that `H` makes integral,
for its basis `m = New.Filling.sublatticeBasis hLH V`. Here `[·]` is the generalised index
`New.genIndex`, which is `|N(z)|` at a nonzero `z ∈ E` for the norm `N` from `E` to `ℚ`. So for a
lattice with a basis `x` over `E` the discriminant is `√|N(det xᴴ x)|`. -/
def sublatticeDiscriminant (hLH : L * H = 1) (V : Submodule E (σ → E)) : ℝ :=
  √(genIndex ((sublatticeBasis hLH V).valᴴ * (sublatticeBasis hLH V).val).det)

/-- The index of `K ∩ M` in `M` (`0` if infinite), where `M` is the `Ô`-span of the columns of
`Y H m` and `m = New.Filling.sublatticeBasis hLH V` is the basis of the points of `V` that `H`
makes integral. -/
abbrev sublatticeIndex (hLH : L * H = 1) (V : Submodule E (σ → E)) (Y : Matrix τ P (𝔸f E))
    (K : Submodule (Ô E) (τ → 𝔸f E)) : ℕ :=
  submoduleIndex K (colLattice (Ô E) (Y * (H * (sublatticeBasis hLH V).val)))

end GramLiouville

/-!
## Siegel's lemma and convergence of the height zeta function

`(stdSpace E κ).move (1, u)` is `E^κ` with the form `∑ x_i x̄_i` and the point `u`.
`.baseLattice` is its lattice `E^κ ∩ u Ô^κ`, `.archCoords` the vector of complex coordinates at all
infinite places, and `numInfPlaces E` the number of infinite places.
-/

end New.Filling

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.Discriminants
attribute [-instance] _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instNontrivialInfinitePlaceOfHasPrimitiveRoot5040 _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Discriminants of lattices and sums over sublattices

Lattices of rational subspaces of a space with the standard hermitian form, written over `Ô`;
their discriminants; and a bound for the sum of a negative power of the index over all sublattices
of finite index.

The bound for the sum over sublattices is a consequence of Hey's formula for the zeta function of a
lattice. Here it is proved directly, by induction on the rank, over any
commutative ring whose ideals of finite index are principal.

The formula that compares the discriminant of `L ∩ W` with that of the dual lattice in `W^⊥` is
`New.Filling.jacobi_perp_discriminant`, stated for Gram determinants.
-/

noncomputable section

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.ENNReal

section SubmoduleZeta

variable {R N N' : Type*} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']

variable (R N) in
/-- The sum of `[N : M] ^ (-s)` over the submodules `M` of finite index in `N`. -/
def submoduleZeta (s : ℕ) : ℝ≥0∞ :=
  ∑' M : {M : Submodule R N // M.cardQuot ≠ 0}, (M.1.cardQuot : ℝ≥0∞)⁻¹ ^ s

end SubmoduleZeta

variable {E κ P : Type} [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E] [Fintype κ]
  [Fintype P] {r : ℕ}

/-- Let `𝔸f E` be the finite adeles of the number field `E` and `Ô E` the integral ones. An
`Ô E`-submodule `L` of `(𝔸f E) ^ κ` is a lattice of rank `r` if it is spanned over `Ô E` by the
columns of `x a`, where the `r` columns of `x` are independent vectors in `E ^ κ` and `a` is an
invertible `r × r` matrix over `𝔸f E`. -/
def IsLatticeOfRank (r : ℕ) (L : Submodule (Ô E) (κ → 𝔸f E)) : Prop :=
  ∃ (x : Matrix κ (Fin r) E) (a : GL (Fin r) (𝔸f E)),
    HasLeftInv x ∧ colLattice (Ô E) (finAdeleMatrix x * a.1) = L

open scoped _root_.Classical in
/-- The discriminant of a lattice `L` of rank `r`: the square root of `genIndex (det (Bᴴ * B))` for
some chosen basis `B = x a`. Here `ᴴ` is the conjugate transpose and `genIndex u` is the inverse of
the factor by which a unit `u` scales Haar measure on the finite adeles (`0` for a non-unit). The
value is `0` if `L` is not a lattice of rank `r`. -/
def discriminant (r : ℕ) (L : Submodule (Ô E) (κ → 𝔸f E)) : ℝ :=
  if h : IsLatticeOfRank r L then
    √(genIndex ((finAdeleMatrix h.choose * h.choose_spec.choose.1)ᴴ *
      (finAdeleMatrix h.choose * h.choose_spec.choose.1)).det)
  else 0

variable [DecidableEq κ]

section Saturated

variable {H' : Matrix κ P (𝔸f E)} {H : Matrix P κ (𝔸f E)}

/-- The saturated lattice of a subspace `V` of `E ^ κ` for a matrix `H` with left inverse `H'`: the
`Ô`-span of the chosen basis `sublatticeBasis u V`, where `u` is the identity `H' * H = 1`. Its
columns are adelic points of `V`, and their image under `H` is a primitive integral matrix. -/
def saturatedLattice (u : H' * H = 1) (V : Submodule E (κ → E)) : Submodule (Ô E) (κ → 𝔸f E) :=
  colLattice (Ô E) (sublatticeBasis u V).val

end Saturated

end New.Filling

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.BesselLevelStructure
attribute [-instance] _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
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

/-!
## Unimodularity of the lattice form and Eichler maps in 𝖴

Matrix computations for the form `T.splitGram` of `ϱ` hyperbolic planes and a middle space with Gram
matrix `T`, over a commutative ring with involution.

The basis is `e₁, …, e_ϱ`, a basis of the middle space ending in `z`, and `e*₁, …, e*_ϱ`. The frame
is `f = (e₁, …, e_ϱ, z)`, and `h(x, y)` is `xᴴ J y`.
-/

namespace New

open scoped _root_.Classical in
/-- The weight of a head `p 0, …, p (i - 1)` at the finite places: the product over `l < i` of the
`K`-th power of `√(genIndex D)`, where `D = p 0 * ⋯ * p l` and `genIndex D` is the inverse of the
factor by which multiplication by `D` scales Haar measure. It is `0` unless all these partial
products lie in the ring of integers `SemilocalField.O`. -/
noncomputable def finHeadWeight {A : Type*} [SemilocalField A] (K i : ℕ) (p : ℕ → Aˣ) : ℝ :=
  ∏ l ∈ Finset.range i,
    let D : A := ∏ a ∈ Finset.range (l + 1), (p a).1
    if D ∈ SemilocalField.O then √(genIndex D) ^ K else 0

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.Sum _root_.GRHReadable.New.Floors _root_.GRHReadable.Finset _root_.Finset

end New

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


