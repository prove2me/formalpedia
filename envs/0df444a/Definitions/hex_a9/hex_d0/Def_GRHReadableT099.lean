-- Prove2me | Definitions.hex_a9.hex_d0.Def_GRHReadableT099
-- name    : GRHReadableT099
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:31:25.203332+00:00
-- url     : https://prove2.me/theorems/a9d08150-d20a-535a-b4f3-958cada75dc3
-- title:
--   Definitions bundle GRHReadableT099 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 84 declarations of that development: 12 definitions, 3 inductive types or structures, 1 instance and 68 theorems. The definitions and types are `GRHReadable.New.IsBiInvariantAt`, `GRHReadable.New.IsCommutingHeckeFamily`, `GRHReadable.New.IsHeckeFunctionRelation`, `GRHReadable.New.IsHeckeProduct`, `GRHReadable.New.IsHeckeStableAt`, `GRHReadable.New.IsHeckeStableMatching`, `GRHReadable.New.IsLocalRetraction`, `GRHReadable.New.IsMatchingPairAbove`, `GRHReadable.New.IsOperatorOf`, `GRHReadable.New.IsSphericalOff`, `GRHReadable.New.Variety.leftTranslation`, `GRHReadable.New.belowPair`, `GRHReadable.New.biInvariantPairs`, `GRHReadable.New.heckeFamily`, `GRHReadable.New.otherConjugates`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.TraceFormula.TestFunction`, `Lib.GaloisRep.BaseChange.CommutingHeckeFamilies`, `Lib.GaloisRep.BaseChange.GlobalRoot`, `Lib.GaloisRep.BaseChange.StepMatchingPairs`, `Lib.GaloisRep.Main.Defs`, `Lib.GaloisRep.Main.QuadraticStep`, `Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations`, `Lib.PadicHodge.Characters`, `Lib.PadicHodge.Limit.CrystallineLimit`, `Lib.Weil.Unramified.SplitHecke`.
--
--   **Imports.** It imports the bundles `GRHReadableT077`, `GRHReadableT078`, `GRHReadableT081`, `GRHReadableT083`, `GRHReadableT084` and `GRHReadableT086` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT117`, `GRHReadableT118`, `GRHReadableT124` and `GRHReadableT198`; the proof of `GRHReadable_New_DiscreteModule_local_duality_card_dvd`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_fb.hex_1a.Def_GRHReadableT077
import Definitions.hex_8b.hex_4a.Def_GRHReadableT078
import Definitions.hex_9f.hex_cc.Def_GRHReadableT081
import Definitions.hex_35.hex_71.Def_GRHReadableT083
import Definitions.hex_7a.hex_66.Def_GRHReadableT084
import Definitions.hex_81.hex_8f.Def_GRHReadableT086

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.TestFunction
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Test functions and the two local conditions of the comparison of traces

Test functions on a topological group, their translates, and the function `a ⋆ 1_K` of an element
`a` of the group algebra. On the finite adelic group the comparison of traces asks for two
conditions: the test function is cuspidal at a split place (`IsCuspidalAt`), and at a second place
the components of the elements of its support are integral with a simple eigenvalue zero modulo the
place. `HasSimpleZero` is this last property of one matrix over the completion at the place.

Notions from other files:
* `Gf E n`: the group of finite adelic points of the unitary group of the `n × n` identity matrix;
* `LocField w`, `LocInt w`, `ResField w`, `localIntGL n w`: the completion at a finite place `w`,
  its ring of integers, its residue field, and `GL_n` of that ring inside `GL_n` of the completion;
* `ofSplitPlace hw`: at a split place `w`, the map from `GL_n` of the completion at `w` to `Gf E n`;
* `radicalHom`: for an idempotent `ε`, the homomorphism `Y ↦ 1 + ε Y (1 - ε)` onto the unipotent
  radical of the parabolic subgroup that keeps the image of `ε`.

## Relation to the literature

Known; see `Lib.Adelic.TraceFormula.TraceComparison` for sources.
-/

open _root_.NumberField _root_.Polynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing _root_.Multiplicative

namespace New

section Radical

variable {n k : Type} [Fintype n] [DecidableEq n] [CommRing k] (T : Finset n)

lemma isIdempotentElem_coordProjector : IsIdempotentElem (coordProjector (k := k) T) := by
  simp [IsIdempotentElem, coordProjector, ← ite_and]

end Radical

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.SplitHecke
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- Hecke operators at split places `w` and `u` commute on a vector `v` spherical at both:
`T_{w,i} T_{u,j} v = T_{u,j} T_{w,i} v`. A case of the commutativity of the spherical Hecke
algebra. -/
lemma heckeSplit_comm (hw : w.IsSplit) (hu : u.IsSplit) (i j : ℕ) (hv : v ∈ sphericalAt π w)
    (hv' : v ∈ sphericalAt π u) :
    heckeSplit π hw i (heckeSplit π hu j v) = heckeSplit π hu j (heckeSplit π hw i v) := by
  have h_sph : v ∈ levelSpace (π.comp (ofSplitPlace hw)) (localIntGL n w) :=
    (mem_sphericalAt_iff hw).mp hv
  rcases em (w = u ∨ star w = u) with (rfl | rfl) | h_ne
  · -- same place: Gelfand's trick (`IsHeckeFunction.heckeFun_comm`: bi-invariant functions commute)
    rw [heckeSplit_eq_heckeFun π hw i, heckeSplit_eq_heckeFun π hu j]
    exact (isHeckeFunction_basicDoubleCoset i).heckeFun_comm (isHeckeFunction_basicDoubleCoset j)
      h_sph
  · -- conjugate places: on vectors spherical at `w`, `T_{w̄,j}` is the action at `w` of the inverse
    -- double coset (`heckeSplit_star`), which is again bi-invariant, so Gelfand's trick applies
    have h_Tv_sph : heckeSplit π hw i v ∈ sphericalAt π w :=
      heckeSplit_mem_levelSpace hw i hv inf_le_left hv
    rw [heckeSplit_star hw j h_Tv_sph, heckeSplit_star hw j hv, heckeSplit_eq_heckeFun π hw i]
    exact (isHeckeFunction_basicDoubleCoset i).heckeFun_comm
      (isHeckeFunction_basicDoubleCoset_inv w j)
      h_sph
  · -- different pairs of places: elements supported at `u, ū` are trivial at `w`, so commute with
    -- `T_{w,i}` (`heckeSplit_comm_of_trivialOn`)
    refine map_heckeSplit hu j (heckeSplit π hw i) fun g hg ↦ ?_
    have h_triv : g ∈ trivialOn n {w} := by simp_all [trivialOn, supportedOn]
    exact (heckeSplit_comm_of_trivialOn hw i h_triv).symm

/-! ### Joint eigenvectors in a unitary representation -/

open _root_.ComplexOrder in
/-- Spectral theorem for spherical Hecke operators. Let `π` be a unitary representation of the
finite adelic unitary group and `S` a set of split places stable under conjugation. Let `U` be a
finite-dimensional subspace, spherical at every `w ∈ S` and stable under every `T_{w,j}` with
`w ∈ S`. Then `U` lies in the span of its vectors `x` that are eigenvectors of all these `T_{w,j}`
at once; `c w j` is the eigenvalue. -/
lemma IsUnitary.le_span_joint_eigenvectors [Module ℂ W] {π : Representation ℂ (Gf E n) W}
    {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} (hB : IsUnitary π B) {S : Set (FinPlace E)}
    (h_split : ∀ w ∈ S, w.IsSplit) (h_star : ∀ w ∈ S, star w ∈ S)
    {U : Submodule ℂ W} [Module.Finite ℂ U] (hU : ∀ w ∈ S, U ≤ sphericalAt π w)
    (h_stable : ∀ w ∈ S, ∀ (hw : w.IsSplit) (j : ℕ), ∀ x ∈ U, heckeSplit π hw j x ∈ U) :
    U ≤ Submodule.span ℂ {x ∈ U | ∃ c : FinPlace E → ℕ → ℂ,
      ∀ w ∈ S, ∀ (hw : w.IsSplit) (j : ℕ), heckeSplit π hw j x = c w j • x} := by
  -- If the span were proper, the commuting operators `T_{w̄,i}` on `U` would have a joint
  -- generalised eigenspace not contained in it. But `T_{w̄,i}` is adjoint to `T_{w,i}` and commutes
  -- with it, so each vector of that space is a joint eigenvector of the `T_{w,i}`.
  classical
  let T' (w : S) (i : ℕ) : Module.End ℂ W := heckeSplit π (h_split w w.property).star i
  have h_stable' (w : S) (i : ℕ) : ∀ x ∈ U, T' w i x ∈ U := h_stable _ (h_star w w.property) _ i
  have h_comm' (w u : S) (i j : ℕ) : ∀ x ∈ U, T' w i (T' u j x) = T' u j (T' w i x) := fun x hx ↦
    heckeSplit_comm _ _ i j (hU _ (h_star w w.property) hx) (hU _ (h_star u u.property) hx)
  rw [← U.comap_subtype_eq_top]
  by_contra h_ne
  obtain ⟨c, h_not_le, -⟩ := exists_eigenvector_of_commute (fun a : S × ℕ ↦ T' a.1 a.2)
    (fun a ↦ h_stable' a.1 a.2) (fun a b ↦ h_comm' a.1 b.1 a.2 b.2) h_ne
  refine h_not_le fun x hx ↦ Submodule.subset_span ⟨x.property,
    fun w i ↦ if hwS : w ∈ S then star (c (⟨w, hwS⟩, i)) else 0, fun w hwS hw i ↦ ?_⟩
  -- A power of `T_{w̄,i} - c (w, i)` kills `x`: apply `eigenvector_of_pow_adjoint` on `U`.
  let T_U : Module.End ℂ U := (heckeSplit π hw i).restrict (h_stable w hwS hw i)
  let T'_U : Module.End ℂ U := (T' ⟨w, hwS⟩ i).restrict (h_stable' ⟨w, hwS⟩ i)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ((T'_U - c (⟨w, hwS⟩, i) • 1) ^ k) x = 0 :=
    (Module.End.mem_maxGenEigenspace ..).1 ((Submodule.mem_iInf _).1 hx (⟨w, hwS⟩, i))
  have h_def : ∀ y : U, B.domRestrict₁₂ U U y y = 0 → y = 0 := fun y hy ↦
    by_contra fun hy_ne ↦ (hB.pos y (by simpa using hy_ne)).ne' hy
  -- `T_{w̄,i}` is adjoint to `T_{w,i}`
  have h_adj : ∀ y z : U, B.domRestrict₁₂ U U (T_U y) z = B.domRestrict₁₂ U U y (T'_U z) :=
    fun y z ↦ heckeSplit_adjoint hw i B (hU w hwS y.property) (hU w hwS z.property) hB.map_map_eq
  -- the two operators commute
  have h_comm : ∀ y : U, T_U (T'_U y) = T'_U (T_U y) := fun y ↦
    Subtype.ext <| heckeSplit_comm hw _ i i (hU w hwS y.property) (hU _ (h_star w hwS) y.property)
  simpa [T_U, hwS, Subtype.ext_iff] using eigenvector_of_pow_adjoint h_def h_adj h_comm k x hk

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
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.CommutingHeckeFamilies
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Steps E'/E of base change and commuting families of Hecke operators

This file sets up base change along an extension `E'/E` of prime degree. It records
place-by-place properties of base change `New.baseChangeGf` and of the Galois action
`New.galoisGf` on the finite adelic unitary group. It defines matching pairs of test functions at
the places above a set `S` of places. It relates operators on fixed vectors to functions on the
group through a common element of the group ring, and builds commuting families of local and
spherical Hecke operators.

## Main definitions and results

* `New.IsStep`: the extension `E'/E` with a character `μ` of the finite ideles of `E` that detects
  norms: `μ (z z̄) = 1` exactly when `z` is a principal idele times a norm from `E'`.
* `New.IsMatched`: the places of `E` that split completely in `E'` and at which `μ` is trivial.
* `New.placesAbove E' S`: the places of `E'` above `S ∪ S̄`; `New.IsMatchingPairAbove`: matching
  pairs of functions (`New.IsMatchingPair`) at these places.
* `New.IsLocalRetraction`, `New.isLocalRetraction_ofSplitPlace`: a group `A` that is a retract of
  the finite adelic unitary group at a set `S` of places; GL_n of the completion at a split place is
  one.
* `New.exists_isHeckeFunctionRelation`: the Hecke operators of `A` and spherical operators away from
  `S` commute on the vectors fixed by the level, and their products are operators of functions.

Notions from other files:
* `New.adeleNorm`: for an extension `L/K` of number fields, the norm from the finite adeles of `L`
  to the finite adeles of `K`, as a multiplicative map.
* `New.Gf.supportedOn`, `New.Gf.trivialOn`: the elements with component `1` at every place outside
  `S ∪ S̄`, and those with component `1` at every place of `S`.
* `New.localLevel`: the elements whose component at each `w ∈ S` lies in `K w`; by default `K w` is
  `New.localIntGL`, the integral matrices with integral inverse.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` and `Lib.Adelic.Hecke.ClassSums` for
sources.
-/

/-!
## Steps, compatible CM types and matched places

* `New.CMTypeOver`: a CM type of the larger field that restricts to the given one.
* `New.kerCompNorm`: the ideles of `E'` whose norm is killed by `μ`.
-/

namespace New

/-!
## Base change and Galois action place by place

* `New.atPlace_galoisGf`, `New.atPlace_baseChangeGf`: local components;
  `New.baseChangeGf_mem_stdLevel`, `New.baseChangeGf_mem_supportedOn`: base change respects
  integrality and supports.

`g.atPlace w` is the component at `w`; `New.Gf.supportedOn n S` consists of the elements trivial
outside `S ∪ S̄`, `New.Gf.trivialOn n S` of those trivial on `S`; `New.idem S` is the indicator
adele of `S`.
-/

section BaseChangePlaces

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Valued _root_.Module _root_.Matrix.Module _root_.GRHReadable.New.Gf _root_.IsGalois

variable {E E' n : Type _} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E'] [Fintype n]
  [DecidableEq n] (σ : Gal(E'/E)) (μ : (𝔸f E)ˣ →* ℂˣ) {w : FinPlace E} {u : FinPlace E'}
  (S : Set (FinPlace E)) (g : Gf E n)

/-! ### Places above `S` and local components -/

/-- The condition `New.IsMatchingPair` for `σ` on the finite adeles of `E'`, the degree `[E' : E]`,
the idempotent of the places above `S ∪ S̄`, the ideles killed by `μ ∘ Nm`, and the base change map
`New.baseChangeGf`. -/
abbrev IsMatchingPairAbove :
    Subgroup (U (1 : Matrix n n (𝔸f E'))) → (Gf E n → ℂ) → (U (1 : Matrix n n (𝔸f E')) → ℂ) →
      Prop :=
  IsMatchingPair (adeleMap_star σ) (finrank E E') (idem (placesAbove E' S)) (kerCompNorm E' μ)
    (baseChangeGf : Gf E n → Gf E' n)

variable {σ μ S g}

/-! ### Integrality and supports -/

omit [Algebra E E'] in
/-- An invertible matrix over the completion at `w` is integral with integral inverse exactly when
its image at a place `u` above `w` is, under `locMap f h` with `h : u.comap f = w` (`v.integer`: the
valuation ring of `Valued.v`). -/
lemma map_locMap_mem_intGL_iff {f : E →+* E'} (h : u.comap f = w)
    {g : GL n (IsDedekindDomain.HeightOneSpectrum.adicCompletion E w)} :
    .map (locMap f h) g ∈ intGL n v.integer ↔ g ∈ intGL n v.integer := by
  simp [mem_intGL, ← map_inv, v.mem_integer_iff]

lemma baseChangeGf_mem_stdLevel : baseChangeGf g ∈ stdLevel E' n ↔ g ∈ stdLevel E n := by
  simp [mem_stdLevel, baseChangeGf, U.map]

lemma baseChangeGf_mem_supportedOn :
    g ∈ supportedOn n S → baseChangeGf g ∈ supportedOn n (placesAbove E' S) := by
  simp_all [atPlace_baseChangeGf, placesAbove]

lemma trivialOn_le_localLevel {K : (w : FinPlace E) → Subgroup (GL n (LocField w))} :
    trivialOn n S ≤ localLevel n S K := by
  aesop_cat

lemma IsStep.isClopen_kerCompNorm (hμ : IsStep E' μ) : IsClopen (kerCompNorm E' μ).carrier :=
  OpenSubgroup.isClopen ⟨kerCompNorm E' μ, hμ.isOpen_ker.preimage_of_continuous⟩

lemma IsStep.exists_gal_ne_one (hμ : IsStep E' μ) : ∃ σ : Gal(E'/E), σ ≠ 1 := by
  -- The order of the Galois group is the degree, which is prime.
  refine Fintype.exists_ne_of_one_lt_card ?_ 1
  simpa [← card_aut_eq_finrank] using hμ.out.one_lt

lemma adeleMap_pow_finrank_eq_one [IsGalois E E'] :
    adeleMap (σ : E' →+* E') ^ finrank E E' = 1 := by
  -- `σ ^ [E' : E] = 1`, as the order of the Galois group is the degree. The `erw` matches the
  -- identity ring map with the image of `1 : Gal(E'/E)`.
  ext
  simp [adeleMap_gal_pow, ← card_aut_eq_finrank]
  erw [adeleMap_id]

end BaseChangePlaces

/-!
## Operators on fixed vectors coming from one group ring element

Bookkeeping for the trace formula. For a representation `π` of `G` and a subgroup `K`,
`New.IsOperatorOf π K T f` says that the operator `T` on the `K`-fixed vectors and the function `f`
on `G` come from one element `a` of the group ring: `T` is the action of `a`, and `f` is read from
its image `New.Variety.cosetFn K a` in `ℂ[G ⧸ K]`.
-/

section HeckeOperatorOfFunction

open _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Variety

variable {G G' W : Type*} [Group G] [Group G'] [AddCommGroup W] [Module ℂ W]
  (π : Representation ℂ G W) (K : Subgroup G) {J : Subgroup G'} {f : G → ℂ} {F : G' → ℂ}
  (T : Module.End ℂ (levelSpace π K))

/-- The left regular representation of `G` on functions `G → ℂ`: `(g • F) x = F (g⁻¹ * x)`. -/
def Variety.leftTranslation : Representation ℂ G (G → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ fun x ↦ g⁻¹ * x
  map_one' := by aesop
  map_mul' := by aesop (add simp mul_assoc)

/-- There is `a` in the group ring such that `f g` is the coefficient of `gK` in the image of `a` in
`ℂ[G ⧸ K]`, and `T` is the action of `a` on the `K`-fixed vectors. So `f` is right `K`-invariant
and nonzero on finitely many cosets, and `T` is the operator `∑ g ∈ G ⧸ K, f g • π g`. -/
def IsOperatorOf (f : G → ℂ) : Prop :=
  ∃ a : MonoidAlgebra ℂ G,
    (f = fun g : G ↦ cosetFn K a g) ∧ ∀ v : ↥(levelSpace π K), T v = π.asAlgebraHom a v

variable {π K T}

lemma indicator_subgroup_mul_left {k g : G} :
    k ∈ K → indicator K 1 (k * g) = (indicator K 1 g : ℂ) := by
  aesop (add simp [indicator, mul_mem_cancel_left])

/-- Let `a : G' →* G` and let `F` live on finitely many cosets of `J`. If `T` is the operator of
`f`, then the Hecke sum `∑ q : G' ⧸ J, F q • π (a q)` composed with `T` is the operator of the
function `φ` obtained from `f` by the same sum of left translations. The hypothesis `s` says that
the Hecke sum keeps the `K`-fixed vectors. -/
lemma IsOperatorOf.heckeFun_mul {φ : G → ℂ} {a : G' →* G}
    {s : ∀ x ∈ levelSpace π K, (heckeFun (MonoidHom.comp π a) J F) x ∈ levelSpace π K}
    (hF : HasFiniteCosets J F) (hφ : φ = heckeFun (leftTranslation.comp a) J F f)
    (hTf : IsOperatorOf π K T f) :
    IsOperatorOf π K ((heckeFun (π.comp a) J F).restrict s * T) φ := by
  obtain ⟨b, hf, hT⟩ : ∃ b : MonoidAlgebra ℂ G,
      (f = fun g : G ↦ cosetFn K b g) ∧ ∀ v : ↥(levelSpace π K), T v = π.asAlgebraHom b v := hTf
  -- The new element of the group ring is the Hecke sum `∑ q, F q • a q` times `b`.
  refine ⟨(∑ q ∈ hF.toFinset, .single (a q.out) (F q.out)) * b, ?_, fun v ↦ ?_⟩
  · simp [hφ, hf, hF, cosetFn, funext_iff, leftTranslation, heckeFun_eq_sum_toFinset]
  · simp [hT, hF, heckeFun_eq_sum_toFinset]

end HeckeOperatorOfFunction

/-!
## Local retracts and commuting families of Hecke operators

* `New.exists_isHeckeFunctionRelation`: commuting local and spherical Hecke operators on the vectors
  fixed by the level, with the functions of their products.
* `New.exists_remaining_places`: the places not above `S ∪ S̄` are cut into those above `T ∪ T̄`,
  where the level is maximal, and the rest.
-/

section BaseChangeHeckeFamily

open _root_.LinearMap _root_.GRHReadable.New.Gf _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Variety

variable {E E' n W A : Type*} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E']
  [Fintype n] [DecidableEq n] [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (Gf E n) W}
  {S T : Set (FinPlace E)} (H : ∀ w ∈ T, w ∉ S ∧ star w ∉ S) [Group A] (a : A →* Gf E n)
  (r : Gf E n →* A)

/-- The group `A` is a retract of the finite adelic unitary group at `S`: the homomorphism `a` maps
`A` into the elements supported on `S ∪ S̄`, `r ∘ a` is the identity, and the kernel of `r` consists
of the elements trivial at the places of `S`. -/
def IsLocalRetraction (S : Set (FinPlace E)) : Prop :=
  (∀ g : A, a g ∈ supportedOn n S) ∧ (∀ g : A, r (a g) = g) ∧ r.ker = trivialOn n S

section LocalOperators

variable {G M : Type*} [Group G] [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ G M)

/-- On the `L`-fixed vectors, the Hecke operator of `φ` composed with that of `ψ` is the Hecke
operator of `χ`. -/
def IsHeckeProduct (L : Subgroup G) (φ ψ χ : G → ℂ) : Prop :=
  ∀ x ∈ levelSpace ρ L, heckeFun ρ L φ (heckeFun ρ L ψ x) = heckeFun ρ L χ x

end LocalOperators

section Family

variable (π) (L : Subgroup (Gf E n)) (L₀ : Subgroup A) (B C : Subgroup (Gf E n)) {J X : Type*}
  (F : J → A → ℂ) {u : X → FinPlace E} (hu : ∀ x : X, (u x).IsSplit)

/-- The local Hecke operators of the functions `F j` on `A` at level `L₀`, indexed by `j`, together
with the spherical operators at the split places `u x`, indexed by `(x, i)`:
`heckeSplit π (hu x) i`, the Hecke operator of the indicator of `basicDoubleCoset n (u x) i` at
level `localIntGL n (u x)`. -/
noncomputable abbrev heckeFamily : J ⊕ X × ℕ → Module.End ℂ W :=
  Sum.elim (fun j : J ↦ heckeFun (π.comp a) L₀ (F j)) fun x : X × ℕ ↦ heckeSplit π (hu x.1) x.2

variable (S) in
/-- Fixed by `L` means fixed by `L₀` and by the part of `L` that is trivial on `S`. `A` preserves
the vectors fixed by that part and commutes with the spherical operators. The operators of
`New.heckeFamily` preserve the `L`-fixed vectors and commute there. -/
structure IsCommutingHeckeFamily : Prop where
  /-- Fixed by `L` means fixed by `L₀` and by the part of `L` that is trivial on `S`. -/
  levelSpace_eq : levelSpace π L = levelSpace (π.comp a) L₀ ⊓ levelSpace π (trivialOn n S ⊓ L)
  /-- `A` preserves the vectors fixed by the part of `L` that is trivial on `S`. -/
  apply_mem (g : A) :
    ∀ v ∈ levelSpace π (trivialOn n S ⊓ L), π (a g) v ∈ levelSpace π (trivialOn n S ⊓ L)
  /-- `A` commutes with the spherical operators. -/
  commute_heckeSplit (g : A) (x : X) (i : ℕ) : Commute (heckeSplit π (hu x) i) (π (a g))
  /-- The operators of the family preserve the `L`-fixed vectors. -/
  heckeFamily_mem (i : J ⊕ X × ℕ) :
    ∀ v ∈ levelSpace π L, heckeFamily π a L₀ F hu i v ∈ levelSpace π L
  /-- The operators of the family commute on the `L`-fixed vectors. -/
  commute_restrict (i j : J ⊕ X × ℕ) :
    Commute ((heckeFamily π a L₀ F hu i).restrict (heckeFamily_mem i))
      ((heckeFamily π a L₀ F hu j).restrict (heckeFamily_mem j))

/-- Let `family` be operators on the `L`-fixed vectors, indexed as in `New.heckeFamily`. The
relation `R k t φ` records operators `t` of the functions `(F k ∘ r) · φ · 1_C`. It holds for the
local operator of index `k` with `φ = 1_B`. Composing `t` with the local operator of index `i`
changes `k` to `j`, if the operator of `F i` composed with that of `F k` is that of `F j`. Composing
`t` with a spherical operator at `u x` applies it to `φ`, if the elements supported at `u x` lie in
`C`. -/
structure IsHeckeFunctionRelation (family : J ⊕ X × ℕ → Module.End ℂ (levelSpace π L))
    (R : J → Module.End ℂ (levelSpace π L) → (Gf E n → ℂ) → Prop) : Prop where
  /-- The local operator of index `k` is related to the indicator of `B`. -/
  base (k : J) : R k (family (.inl k)) (indicator B 1)
  /-- A related `t` is the operator of the function `(F k ∘ r) · φ · 1_C`. -/
  isOperatorOf {k : J} {t : Module.End ℂ (levelSpace π L)} {φ : Gf E n → ℂ} (h : R k t φ) :
    IsOperatorOf π L t (F k ∘ r * (φ * indicator C 1))
  /-- Composing with the local operator of index `i` changes `k` to `j`, if the operator of `F i`
  composed with that of `F k` is that of `F j`. -/
  local_mul {k : J} {t : Module.End ℂ (levelSpace π L)} {φ : Gf E n → ℂ} (h : R k t φ) {i j : J}
    (h_prod : IsHeckeProduct (π.comp a) L₀ (F i) (F k) (F j)) : R j (family (.inl i) * t) φ
  /-- Composing with a spherical operator at `u x` applies it to `φ`, if the elements supported
  at `u x` lie in `C`. -/
  spherical_mul {k : J} {t : Module.End ℂ (levelSpace π L)} {φ : Gf E n → ℂ} (h : R k t φ)
    (x : X) (i : ℕ) (hx : supportedOn n {u x} ≤ C) :
    R k (family (.inr (x, i)) * t) (heckeSplit leftTranslation (hu x) i φ)

variable {π L₀ B C F}

/-- Let `A` be a retract at `S`, and let `L ≤ New.stdLevel` be the level given by `L₀` through `r`
and by a subgroup `N` that contains the image of `a`. Let `F j` be `L₀`-bi-invariant functions with
commuting operators, and let `u x` be split places off `S ∪ S̄` where `L` is maximal. Then
`New.IsCommutingHeckeFamily` holds. In particular, the local and the spherical operators act on the
`L`-fixed vectors and commute. -/
lemma isCommutingHeckeFamily_of_isLocalRetraction {N : Subgroup (Gf E n)}
    (h_retract : IsLocalRetraction a r S)
    (hL : L = L₀.comap r ⊓ N) (hK : L ≤ stdLevel E n) (h_local : ∀ g : A, a g ∈ N)
    (hF : ∀ j : J, IsHeckeFunction L₀ (F j))
    (h_comm : ∀ i j : J, HeckeCommute (π.comp a) L₀ (F i) (F j))
    (h_off : ∀ x : X, u x ∉ S.conjClosure) (h_max : ∀ x : X, maxCompactAt n (u x) ≤ L) :
    IsCommutingHeckeFamily π S a L L₀ F hu := by
  obtain ⟨h_on, h_retr, h_ker⟩ : (∀ g : A, a g ∈ supportedOn n S) ∧ (∀ g : A, r (a g) = g) ∧
      r.ker = trivialOn n S := h_retract
  let ρ : Representation ℂ A W := π.comp a
  let V : Submodule ℂ W := levelSpace π (trivialOn n S ⊓ L)
  have h_mem (g : A) (hg : g ∈ L₀) : a g ∈ L := by
    have hg_comap : a g ∈ L₀.comap r := by simpa [h_retr] using hg
    exact hL.ge ⟨hg_comap, h_local g⟩
  -- An element `k` of `L` is `k * (a (r k))⁻¹`, which is trivial on `S`, times `a (r k)`.
  have h_fixed : levelSpace π L = levelSpace ρ L₀ ⊓ V := by
    apply le_antisymm
    · intro v hv
      have hv_local : v ∈ levelSpace ρ L₀ :=
        mem_levelSpace.2 fun g ↦ mem_levelSpace.1 hv ⟨a g, h_mem g g.prop⟩
      exact ⟨hv_local, levelSpace_anti inf_le_right hv⟩
    rintro v ⟨hv_local, hv_off⟩ ⟨k, hk⟩
    obtain ⟨hk_local, -⟩ : r k ∈ L₀ ∧ k ∈ N := Subgroup.mem_inf.1 (hL.le hk)
    have hk_ker : k * (a (r k))⁻¹ ∈ r.ker := by simp [h_retr]
    have hk_L : k * (a (r k))⁻¹ ∈ L := L.mul_mem hk (L.inv_mem (h_mem (r k) hk_local))
    have hk_off : k * (a (r k))⁻¹ ∈ trivialOn n S ⊓ L := ⟨h_ker.le hk_ker, hk_L⟩
    have h_fix_local : π (a (r k)) v = v := by
      simpa [ρ] using mem_levelSpace.1 hv_local ⟨r k, hk_local⟩
    calc π k v = π (k * (a (r k))⁻¹) (π (a (r k)) v) := by
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
      _ = π (k * (a (r k))⁻¹) v := by rw [h_fix_local]
      _ = (1 : ℂ) • v := mem_levelSpace.1 hv_off ⟨k * (a (r k))⁻¹, hk_off⟩
  have h_le_local : levelSpace π L ≤ levelSpace ρ L₀ := h_fixed.le.trans inf_le_left
  -- The image of `a` is supported on `S ∪ S̄`, so it commutes with the elements trivial on `S`.
  have h_apply_mem (g : A) : ∀ v ∈ V, π (a g) v ∈ V := by
    intro v hv
    refine map_mem_levelSpace_of_commute hv fun k ↦ ?_
    obtain ⟨hk_triv, -⟩ : (k : Gf E n) ∈ trivialOn n S ∧ (k : Gf E n) ∈ L := k.prop
    exact (commute_supportedOn_trivialOn (h_on g) hk_triv).symm.map π
  -- It is trivial at the places `u x`, so it commutes with the spherical operators there.
  have h_sph (g : A) (x : X) (i : ℕ) : Commute (heckeSplit π (hu x) i) (π (a g)) := by
    have hx_not_S : u x ∉ S := fun hxS ↦ h_off x (.inl hxS)
    have hx_star_not_S : star (u x) ∉ S := fun hxS ↦ h_off x (.inr hxS)
    have h_trivial : a g ∈ trivialOn n {u x} := by
      refine mem_trivialOn.2 ?_
      rintro w rfl
      exact mem_supportedOn.1 (h_on g) (u x) hx_not_S hx_star_not_S
    refine LinearMap.ext fun v ↦ ?_
    exact (heckeSplit_comm_of_trivialOn (hu x) i h_trivial).symm
  have h_stable : ∀ i : J ⊕ X × ℕ,
      ∀ v ∈ levelSpace π L, heckeFamily π a L₀ F hu i v ∈ levelSpace π L := by
    rintro (j | ⟨x, i⟩) v hv
    · -- the local operator is a finite sum of multiples of `π (a g)`, which preserve `V`
      rw [h_fixed] at hv ⊢
      obtain ⟨hv_local, hv_off⟩ : v ∈ levelSpace ρ L₀ ∧ v ∈ V := Submodule.mem_inf.1 hv
      refine Submodule.mem_inf.2 ⟨(hF j).heckeFun_mem hv_local, ?_⟩
      simp [hF, sum_mem, V.smul_mem, fun g : A ↦ h_apply_mem g v hv_off, heckeFun_eq_sum_toFinset]
    · exact heckeSplit_mem_levelSpace (hu x) i (levelSpace_anti (h_max x) hv) hK hv
  have h_mixed (j : J) (x : X) (i : ℕ) (v : W) :
      heckeSplit π (hu x) i (heckeFun ρ L₀ (F j) v) =
        heckeFun ρ L₀ (F j) (heckeSplit π (hu x) i v) := by
    obtain ⟨h_finite, -⟩ : HasFiniteCosets L₀ (F j) ∧ _ := hF j
    refine map_heckeFun (heckeSplit π (hu x) i) h_finite fun g ↦ ?_
    exact LinearMap.congr_fun (h_sph g x i).eq v
  refine ⟨h_fixed, h_apply_mem, h_sph, h_stable, ?_⟩
  rintro (i | ⟨x, m⟩) (j | ⟨y, m'⟩)
  · ext ⟨v, hv⟩
    exact h_comm i j v (h_le_local hv)
  · ext ⟨v, hv⟩
    exact (h_mixed i y m' v).symm
  · ext ⟨v, hv⟩
    exact h_mixed j x m v
  · ext ⟨v, hv⟩
    exact heckeSplit_comm (hu x) (hu y) m m'
      (levelSpace_anti (h_max x) hv) (levelSpace_anti (h_max y) hv)

/-- Let `A` be a retract at `S`, and let `L ≤ New.stdLevel` be `L₀.comap r ⊓ (B ⊓ C)`, where `a`
maps `A` into `B ⊓ C`. Let `F j` be `L₀`-bi-invariant functions with commuting operators, and let
`u x` be split places off `S ∪ S̄` where `L` is maximal. Then `New.IsCommutingHeckeFamily` holds, so
the local and the spherical operators act on the `L`-fixed vectors and commute. Also, some `R`
satisfies `New.IsHeckeFunctionRelation` for the restricted operators. That is, `R k t φ` records
operators `t` of the functions `(F k ∘ r) · φ · 1_C`, holds for the local operator of index `k` with
`φ = 1_B`, and is carried along by composing with local and spherical operators. -/
lemma exists_isHeckeFunctionRelation (h_retract : IsLocalRetraction a r S)
    (hL : L = L₀.comap r ⊓ (B ⊓ C)) (hK : L ≤ stdLevel E n) (h_local : ∀ g : A, a g ∈ B ⊓ C)
    (hF : ∀ j : J, IsHeckeFunction L₀ (F j))
    (h_comm : ∀ i j : J, HeckeCommute (π.comp a) L₀ (F i) (F j))
    (h_off : ∀ x : X, u x ∉ S.conjClosure) (h_max : ∀ x : X, maxCompactAt n (u x) ≤ L) :
    ∃ h : IsCommutingHeckeFamily π S a L L₀ F hu,
      ∃ R : J → Module.End ℂ (levelSpace π L) → (Gf E n → ℂ) → Prop,
        IsHeckeFunctionRelation π a r L L₀ B C F hu
          (fun i : J ⊕ X × ℕ ↦ (heckeFamily π a L₀ F hu i).restrict (h.heckeFamily_mem i)) R := by
  classical
  have h_family : IsCommutingHeckeFamily π S a L L₀ F hu :=
    isCommutingHeckeFamily_of_isLocalRetraction a r L hu h_retract hL hK h_local hF h_comm h_off
      h_max
  obtain ⟨-, h_retr, h_ker⟩ : (∀ g : A, a g ∈ supportedOn n S) ∧ (∀ g : A, r (a g) = g) ∧
      r.ker = trivialOn n S := h_retract
  let family (i : J ⊕ X × ℕ) : Module.End ℂ (levelSpace π L) :=
    (heckeFamily π a L₀ F hu i).restrict (h_family.heckeFamily_mem i)
  have h_commute (i j : J ⊕ X × ℕ) : Commute (family i) (family j) :=
    h_family.commute_restrict i j
  -- `R k t φ`: `t` is the local operator of index `k` times some `s`, and for all `i` the local
  -- operator of index `i` times `s` is that of the function `(F i ∘ r) · φ · 1_C`.
  let R (k : J) (t : Module.End ℂ (levelSpace π L)) (φ : Gf E n → ℂ) : Prop :=
    ∃ s : Module.End ℂ (levelSpace π L), t = family (.inl k) * s ∧
      ∀ i : J, IsOperatorOf π L (family (.inl i) * s) (F i ∘ r * (φ * indicator C 1))
  refine ⟨h_family, R, fun k ↦ ⟨1, rfl, fun i ↦ ?_⟩, ?_, ?_, ?_⟩
  · -- The identity is the operator of the indicator of `L`; apply the local operator of index `i`
    -- to that function.
    have h_one : IsOperatorOf π L 1 fun g : Gf E n ↦ cosetFn L 1 g := by
      refine ⟨1, rfl, fun v ↦ ?_⟩
      simp
    obtain ⟨h_finite, -⟩ : HasFiniteCosets L₀ (F i) ∧ _ := hF i
    refine .heckeFun_mul h_finite ?_ h_one
    -- The chosen representative of the coset of `g` is `g * c g`, with `c g ∈ L₀`.
    have h_out : ∀ g : A, ∃ h : L₀, (g : A ⧸ L₀).out = g * h := QuotientGroup.mk_out_eq_mul L₀
    choose c hc using h_out
    simp only [Subgroup.mem_inf, forall_and] at h_local
    subst hL
    simp [cosetFn, Finsupp.single_apply, QuotientGroup.eq, hF, hc, h_retr, h_local, indicator,
      mul_mem_cancel_left, ← QuotientGroup.eq (s := L₀), ite_and, leftTranslation,
        heckeFun_eq_sum_toFinset,
      funext_iff]
    -- What is left: both sides are `F i (r x)` on `B ∩ C` and `0` off it, as nested `if`s
    lia
  · rintro k t φ ⟨s, rfl, hs⟩
    exact hs k
  · rintro k t φ ⟨s, rfl, hs⟩ i j h_prod
    refine ⟨s, LinearMap.ext fun v ↦ Subtype.ext ?_, hs⟩
    have h_sv_local : (s v : W) ∈ levelSpace (π.comp a) L₀ :=
      (h_family.levelSpace_eq.le.trans inf_le_left) (s v).prop
    exact h_prod (s v) h_sv_local
  · rintro k t φ ⟨s, rfl, hs⟩ x m hx
    refine ⟨family (.inr (x, m)) * s, (h_commute _ _).left_comm s, fun i ↦ ?_⟩
    -- The factors `F i ∘ r` and `indicator C 1` are invariant under the group at `u x`, so
    -- multiplication by them commutes with the spherical operator.
    rw [(h_commute _ _).left_comm]
    obtain ⟨h_finite, -⟩ : HasFiniteCosets (localIntGL n (u x))
        ((basicDoubleCoset n (u x) m).indicator (1 : GL n (LocField (u x)) → ℂ)) ∧ _ :=
      isHeckeFunction_basicDoubleCoset m
    refine (hs i).heckeFun_mul h_finite (map_heckeSplit (hu x) m
      (mulLeft ℂ (F i ∘ r) * mulRight ℂ (indicator C 1)) fun g hg ↦ ?_)
    have h_subset : {u x} ⊆ S.conjClosureᶜ := singleton_subset_iff.2 (h_off x)
    have h_trivial : r g = 1 := h_ker.ge (supportedOn_compl.le (supportedOn_mono h_subset hg))
    simp [indicator_subgroup_mul_left, hx hg, h_trivial, leftTranslation, funext_iff]

end Family

/-- If no place of `T` lies in `S` or in its conjugate, the elements supported on `S ∪ S̄` are
trivial at the places of `T`. -/
lemma Gf.supportedOn_le_trivialOn (H : ∀ w ∈ T, w ∉ S ∧ star w ∉ S) :
    supportedOn n S ≤ trivialOn n T :=
  biInf_mono H

end BaseChangeHeckeFamily

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.GlobalRoot
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Idele Hasse principle, unitary roots and rationality of adelic roots up to coboundary

The main setting is a cyclic extension `E'/E` of CM fields of prime degree with character `μ`
(`New.IsStep`: `μ` kills `Eˣ`, and each idele `t` of `E` with `μ (t * star t) = 1` is a norm from
`E'` times an element of `Eˣ`) and Galois automorphism `σ`. For a unitary matrix `γ` and a
polynomial `z`, `New.IsRootQuotient γ z a` means `a * z(γ)ᴴ = z(γ)`. The file proves a Hasse
principle for ideles in a single CM field `L` and develops the calculus of this relation. It
combines the two to show that an adelic root for a `σ`-fixed characteristic polynomial is rational
up to a coboundary.

## Main definitions and results

* `New.exists_isSelfAdjoint_principalIdele_mul`: an adele `w` with `w = x * star w`, `x` in `L`,
  becomes conjugation invariant after multiplication by an element of `Lˣ`.
* `New.IsStep.exists_isSelfAdjoint_of_mem_kerCompNorm`: the twisted form, for an idele in
  `kerCompNorm L μ` whose norm under a Galois automorphism `g` has this property, where `x` is fixed
  by `g` and `E'[x] = ⊤`. It uses the Artin map, Hasse's norm theorem and Hilbert 90 for ideles.
* `New.U.existsUnique_isRootQuotient`: if `z(γ)` is invertible there is exactly one unitary `a`.
* `New.exists_global_root`: let `z` be a root for `P`, where `P` is the characteristic polynomial of
  a unitary matrix over `E'` and is fixed by `σ`. Then there are a rational `w` and an adelic `c`
  with the following property. Let `x = w * z * σ c`. At every adelic unitary `γ` killed by the
  radical of `P`, `x(γ)` is invertible, and `a = x(γ) / x(γ)ᴴ` satisfies `a * c(γ)ᴴ = c(γ)`.

Notions from other files:
* `New.adeleMap`: For an embedding f: K → L of number fields, the induced ring homomorphism from the
  finite adeles of K to those of L.
* `New.kerCompNorm`: The group of finite ideles of E' whose norm to E is killed by μ.
* `New.U.mapEnd`: The endomorphism of the unitary group {g : gᴴg = 1} over R given by applying
  entrywise a ring endomorphism σ commuting with the involution.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` for sources.
-/

/-!
## The Hasse principle for ideles in one CM field

The Hasse principle behind `New.exists_global_root`, in a single CM field `L`.
-/

section IdeleHassePrinciple

open _root_.GRHReadable.Subgroup _root_.Subgroup _root_.NumberField _root_.Algebra _root_.IntermediateField _root_.GRHReadable.New.Cohomology _root_.IsGalois _root_.NumberField.ComplexEmbedding _root_.GRHReadable.Finset _root_.Finset

/-- Let `L` be a CM field. If the finite adele `w` satisfies `w = x * star w` with `x` in `L`, then
`y * w` is invariant under conjugation for some `y` in `Lˣ`. -/
lemma New.exists_isSelfAdjoint_principalIdele_mul {L : Type*} [Field L] [NumberField L]
    [IsCMField L] (x : L) {w : 𝔸f L} (hw : w = (x : 𝔸f L) * star w) :
    ∃ y : Lˣ, IsSelfAdjoint ((principalIdele y : (𝔸f L)ˣ) * w) := by
  -- Take `y = star (z + x * star z)` with `z + x * star z ≠ 0`. Since `star x * w = star w`,
  -- `y * w = star z * w + z * star w`, which is invariant under conjugation.
  have h_star : algebraMap L (𝔸f L) (star x) * w = star w := by simpa using (congrArg star hw).symm
  obtain ⟨z, hz⟩ : ∃ z : L, IsUnit (z + x * star z) := by
    -- `z = 1` works unless `x = -1`, and then any `z ≠ star z` works
    by_cases hx : x = -1
    · simpa [hx, sub_eq_add_neg] using exists_isUnit_sub_star (E := L)
    · refine ⟨1, Ne.isUnit fun h ↦ hx ?_⟩
      rw [star_one, mul_one] at h
      exact eq_neg_of_add_eq_zero_right h
  have h_mul : (principalIdele hz.star.unit : (𝔸f L)ˣ) * w =
      star (z : 𝔸f L) * w + (z : 𝔸f L) * star w := by
    -- with `star w = star x * w`, both sides are `(star z + star x * z) * w`
    have h_ring : (algebraMap L (𝔸f L) (star z) +
          algebraMap L (𝔸f L) (star x) * algebraMap L (𝔸f L) z) * w =
        algebraMap L (𝔸f L) (star z) * w +
          algebraMap L (𝔸f L) z * (algebraMap L (𝔸f L) (star x) * w) := by
      ring
    simpa [← h_star] using h_ring
  refine ⟨hz.star.unit, ?_⟩
  rw [h_mul]
  simp [IsSelfAdjoint, add_comm, mul_comm]

/-- The norm from `L` to the fixed field of `g` is the product of the conjugates under the powers
of `g`. -/
lemma New.finAdeleIncl_adeleNorm_fixedField_zpowers {E L : Type} [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra E L] (g : Gal(L/E)) (w : 𝔸f L) :
    finAdeleIncl (fixedField (zpowers g)) L (adeleNorm (fixedField (zpowers g)) L w) =
      ∏ i ∈ range (orderOf g), adeleMap (↑(g ^ i) : L →+* L) w := by
  have : IsGalois (fixedField (zpowers g)) L := of_fixed_field L (zpowers g)
  let e : Fin (orderOf g) ≃ Gal(L/fixedField (zpowers g)) :=
    (finEquivZPowers (isOfFinOrder_of_finite g)).trans (subgroupEquivAlgEquiv (zpowers g)).toEquiv
  rw [finAdeleIncl_adeleNorm, prod_range]
  exact (e.prod_comp fun σ ↦ adeleMap (σ : L →+* L) w).symm

/-- Let `K` be the fixed field of `g ∈ Gal(L/E)`, and let `t` be a finite idele of `L` whose norm to
`K` is the principal idele of a totally positive `k`. Then `z / t * g c = c` for some `z` in `Lˣ`
and some invertible finite adele `c`. -/
lemma New.exists_principalIdele_div_mul_adeleMap_eq {E L : Type} [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra E L] {g : Gal(L/E)} {t : (𝔸f L)ˣ} {k : (fixedField (zpowers g))ˣ}
    (hk_pos : IsTotallyPositive (k : fixedField (zpowers g)))
    (hk : principalIdele k = t.map (adeleNorm (fixedField (zpowers g)) L)) :
    ∃ (z : Lˣ) (c : 𝔸f L), IsUnit c ∧
      ↑(principalIdele z / t) * adeleMap (g : L →+* L) c = c := by
  let K : IntermediateField E L := fixedField (zpowers g)
  have : IsGalois K L := of_fixed_field L (zpowers g)
  have : IsCyclic Gal(L/K) := (subgroupEquivAlgEquiv (zpowers g)).isCyclic.mp (isCyclic_zpowers g)
  -- `k` is the norm of an idele of `L`, so a local norm everywhere, so a norm from `L`
  obtain ⟨z, rfl⟩ : ∃ z : Lˣ, z.map (norm K) = k := by
    refine hasse_norm k (fun v ↦ ?_) hk_pos
    have hk_v : algebraMap K (LocField v) k = adeleNorm K L t v :=
      congrArg (fun x : (𝔸f K)ˣ ↦ (x : 𝔸f K) v) hk
    rw [hk_v]
    exact adeleNorm_mem_closure
  -- `z / t` has norm one, so Hilbert 90 for ideles applies
  refine ⟨z, hilbert90_finite_idele ?_⟩
  rw [← finAdeleIncl_adeleNorm_fixedField_zpowers, ← Units.coe_map, map_div, ← hk,
    map_adeleNorm_principalIdele, div_self', Units.val_one, map_one]

/-- Let `L` be a CM field and `g` an automorphism of `L` over the CM field `E`. Then the fixed field
of `g` is a CM field: it is stable under conjugation, which commutes with `g`. -/
lemma New.isCMField_fixedField_zpowers {E L : Type} [Field E] [NumberField E] [IsCMField E]
    [Field L] [NumberField L] [IsCMField L] [Algebra E L] (g : Gal(L/E)) :
    IsCMField (fixedField (zpowers g)) := by
  refine isCMField_of_forall_exists_conj E fun y : fixedField (zpowers g) ↦
    ⟨⟨star y.val, fun a ↦ ?_⟩, fun φ ↦ ?_⟩
  · -- `star y` is fixed by `g`, as `y` is and conjugation commutes with `g`
    exact (map_star_CM a.val.toRingHom y).trans (congrArg star (y.property a))
  · simp [← lift_algebraMap_apply L φ]

/-- Hasse principle in one CM field. Let `E'/E` be a step with character `μ` (`IsStep`): `E`
contains a primitive 5040th root of unity, `E'` is a CM field Galois over `E` of prime degree, and
`μ` is a finite idele character of `E` with open kernel, trivial on `Eˣ`. Let `L = E'[x]` be a CM
field, and let `g ∈ Gal(L/E)` fix `x` and have order `n`. Let `u` be a finite idele of `L` with
`μ (N_{L/E} u) = 1` whose norm `N = ∏_{i < n} g ^ i u` satisfies `N = x * star N`. Then
`star c * (z * u * g c)` is self-adjoint for `star` for some `z` in `Lˣ` and some invertible finite
adele `c`. -/
lemma New.IsStep.exists_isSelfAdjoint_of_mem_kerCompNorm {E E' L : Type} [Field E] [NumberField E]
    [IsCMField E] [Field E'] [NumberField E'] [IsCMField E'] [Field L] [NumberField L] [IsCMField L]
    [Algebra E E'] [Algebra E' L] [Algebra E L] [IsScalarTower E E' L]
    {μ : (𝔸f E)ˣ →* ℂˣ} (hμ : IsStep E' μ) {g : Gal(L/E)} {x : L}
    (hx : g x = x) (hL : E'[x] = ⊤) (u : (𝔸f L)ˣ) (hu : u ∈ kerCompNorm L μ)
    (hN :
      let N : 𝔸f L := ∏ i ∈ range (orderOf g), adeleMap (↑(g ^ i) : L →+* L) u
      N = (x : 𝔸f L) * star N) :
    ∃ (z : Lˣ) (c : 𝔸f L), IsUnit c ∧
      IsSelfAdjoint (star c * (↑(principalIdele z * u) * adeleMap (g : L →+* L) c)) := by
  -- Let `K` be the fixed field of `g`. The norm of `u` to `K` is `a / y * (w * star w)`; class
  -- field theory shows that `w` is a norm from `L` up to `Kˣ`, say of `s`. Hasse's norm theorem
  -- and Hilbert 90 for ideles then write `z * u / (s * star s)` as a coboundary.
  let K : IntermediateField E L := fixedField (zpowers g)
  -- an embedding of `L` into `Ω` places all four fields inside `Ω`
  algebraize [Ω.fieldEmb L, (Ω.fieldEmb L).comp (algebraMap E L),
    (Ω.fieldEmb L).comp (algebraMap E' L)]
  have : IsScalarTower E E' Ω := IsScalarTower.to₁₂₄ E E' L Ω
  lift x to K using fun a ↦ smul_eq_self_of_mem_zpowers a.property hx
  have : IsGalois K L := of_fixed_field L (zpowers g)
  have h_cyc : IsCyclic Gal(L/K) :=
    (subgroupEquivAlgEquiv (zpowers g)).isCyclic.mp (isCyclic_zpowers g)
  have : IsCMField K := isCMField_fixedField_zpowers g
  have h_norm : finAdeleIncl K L (adeleNorm K L u) =
      ∏ i ∈ range (orderOf g), adeleMap (↑(g ^ i) : L →+* L) u :=
    finAdeleIncl_adeleNorm_fixedField_zpowers g u
  -- the hypothesis on the norm, pulled back from `L` to `K`
  have hN_map : adeleMap (algebraMap K L) (adeleNorm K L u) =
      adeleMap (algebraMap K L) (x * star (adeleNorm K L u)) := by
    simpa [adeleMap_star, h_norm] using hN
  have hN' : adeleNorm K L u = x * star (adeleNorm K L u) :=
    adeleMap_injective (algebraMap K L) hN_map
  -- `y` times the norm of `u` is invariant under conjugation, and such an idele of the CM field `K`
  -- has the form `a * (w * star w)` (`exists_eq_principalIdele_mul_mul_star_of_star_eq`)
  obtain ⟨y, hy⟩ := exists_isSelfAdjoint_principalIdele_mul x hN'
  let : CMType K := {}
  obtain ⟨a, w, hw⟩ : ∃ (a : Kˣ) (w : (𝔸f K)ˣ),
      principalIdele y * u.map (adeleNorm K L) = principalIdele a * (w * star w) :=
    exists_eq_principalIdele_mul_mul_star_of_star_eq hy
  -- the characters `χ`, `ψ` cut out `E' / E` and `L / K`
  obtain ⟨χ, hχ⟩ : ∃ χ : QZChar Gal(Ω/E), IsProGalois (QZChar.ker χ) E' Ω :=
    exists_isProGalois_ker_of_isCyclic (isCyclic_of_prime_card (card_aut_eq_finrank E E'))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : QZChar Gal(Ω/K), IsProGalois (QZChar.ker ψ) L Ω :=
    exists_isProGalois_ker_of_isCyclic h_cyc
  -- `μ` kills `Eˣ` and the norm of `u`, hence the norm of `w * star w`; by the definition of a step
  -- the norm of `w` to `E` is then a norm from `E'` up to `Eˣ`
  have h_step : ∃ (b : Eˣ) (v : (𝔸f E')ˣ), IsTotallyPositive (b : E) ∧
      w.map (adeleNorm E K) = principalIdele b * v.map (adeleNorm E E') := by
    have h_tower : (adeleNorm E K).comp (adeleNorm K L) = adeleNorm E L :=
      MonoidHom.ext adeleNorm_adeleNorm
    -- the norm of `u` to `E` is that of `w * star w` times principal ideles, which `μ` kills
    have h_ww : μ (w.map (adeleNorm E K) * star (w.map (adeleNorm E K))) = 1 := by
      simpa [← h_tower, hμ.apply_principal, map_adeleNorm_principalIdele,
        units_map_adeleNorm_star, eq_inv_mul_of_mul_eq hw] using hu
    obtain ⟨b, v, hbv⟩ := (hμ.apply_norm_eq_one_iff _).mp h_ww
    exact ⟨b, v, isTotallyPositive_of_isTotallyComplex _, hbv⟩
  -- the Artin symbol `f` of `w` fixes `E'` and `x`, hence all of `L = E'[x]`
  have h_art : New.QZChar.abelianLift ψ (artinMap Gal(Ω/K) w) = 1 := by
    obtain ⟨f, hf⟩ := Quot.exists_rep (artinMap Gal(Ω/K) w)
    -- `f` is also the symbol of the norm of `w` to `E`, so it lies in the kernel of `χ`, the
    -- subgroup that fixes `E'`
    have hf_norm : artinMap Gal(Ω/E) (w.map (adeleNorm E K)) = f.restrictScalars E :=
      artinMap_map_adeleNorm hf.symm 1 (fun _ ↦ rfl) fun _ ↦ rfl
    have hf_ker : New.QZChar.abelianLift χ ↑(f.restrictScalars E) = 1 := by
      rwa [← hf_norm, abelianLift_artinMap_eq_one_iff]
    obtain ⟨χ_ker, -⟩ : QZChar.ker χ = fixingSubgroup Gal(Ω/E) (Set.range (algebraMap E' Ω)) ∧
        (QZChar.ker χ).index = Module.finrank E E' :=
      eq_fixingSubgroup_of_isProGalois (J := hχ)
    obtain ⟨ψ_ker, -⟩ : QZChar.ker ψ = fixingSubgroup Gal(Ω/K) (Set.range (algebraMap L Ω)) ∧
        (QZChar.ker ψ).index = Module.finrank K L :=
      eq_fixingSubgroup_of_isProGalois (J := hψ)
    have hf_E' (t : E') : f (algebraMap E' Ω t) = algebraMap E' Ω t :=
      χ_ker.le hf_ker ⟨algebraMap E' Ω t, Set.mem_range_self t⟩
    let f' : L →ₐ[E'] Ω := ⟨f.toRingHom.comp (algebraMap L Ω), hf_E'⟩
    have hf_L (t : L) : f (algebraMap L Ω t) = algebraMap L Ω t :=
      AlgHom.adjoin_le_equalizer f' (algHom E' L Ω) (forall_eq.mpr (f.commutes x)) (hL.ge trivial)
    rw [← hf]
    exact ψ_ker.ge fun ⟨_, t, rfl⟩ ↦ hf_L t
  -- so `w = b * N s` with `b` in `Kˣ` and `s` an idele of `L`, and `N (s * star s / u)` is in `Kˣ`
  obtain ⟨b, s, -, rfl⟩ := (abelianLift_artinMap_eq_one_iff ψ w).mp h_art
  obtain ⟨k, hk⟩ : ∃ k : Kˣ, principalIdele k = (s * star s / u).map (adeleNorm K L) := by
    refine ⟨y / (a * b * star b), ?_⟩
    -- after substituting `hw`, the two sides in `𝔸f K` differ by the order of the factors
    have h_vals : algebraMap K (𝔸f K) a * (algebraMap K (𝔸f K) b * adeleNorm K L s *
        (algebraMap K (𝔸f K) (star (b : K)) * star (adeleNorm K L s))) =
        adeleNorm K L s * star (adeleNorm K L s) *
          (algebraMap K (𝔸f K) a * algebraMap K (𝔸f K) b * algebraMap K (𝔸f K) (star (b : K))) := by
      ring
    simpa [div_eq_div_iff_mul_eq_mul, hw, Units.ext_iff] using h_vals
  obtain ⟨z, c, hc, h_cob⟩ : ∃ (z : Lˣ) (c : 𝔸f L), IsUnit c ∧
      ↑(principalIdele z / (s * star s / u)) * adeleMap (g : L →+* L) c = c :=
    exists_principalIdele_div_mul_adeleMap_eq (isTotallyPositive_of_isTotallyComplex _) hk
  -- `z * u * g c = s * star s * c`, so the product is `star c * (s * star s * c)`
  have h_split : principalIdele z * u = s * star s * (principalIdele z / (s * star s / u)) := by
    rw [div_div_eq_mul_div, mul_div_cancel]
  refine ⟨z, c, hc, ?_⟩
  rw [h_split, Units.val_mul, mul_assoc, h_cob]
  -- `star c * (s * star s * c)` is its own adjoint, as `𝔸f L` is commutative
  simp only [IsSelfAdjoint, star_mul, star_star, Units.val_mul, Units.coe_star]
  ring

end IdeleHassePrinciple

/-! ## Unitary roots, twisted norms and products of matching pairs -/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.U

variable {R : Type*} {S : Type*}
  {n : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]
  {γ γ' a c : U (1 : Matrix n n R)} {σ : R →+* R} {z w : R[X]} {p : ℕ} {u v : R} {D : Subgroup Rˣ}
  {x y : Matrix n n R} [CommRing S] [StarRing S]
  {hσ : ∀ (x : R), σ (star x) = star (σ x)}

/-- A unitary matrix commutes with its adjoint, which is its inverse. -/
instance instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat : IsStarNormal γ.val.val where
  star_comm_self := by simp [commute_iff_eq, star, ← inv_val_eq_conjTranspose]

/-! ### Roots -/

/-- Suppose `γ * c = c * γ'` in the unitary group and `a` satisfies `a * z(γ')ᴴ = z(γ')`
(`New.IsRootQuotient`). Then the conjugate `c * a * c⁻¹` satisfies the same relation for `γ`
and `z`. -/
lemma U.isRootQuotient_conj (hc : γ * c = c * γ') (ha : IsRootQuotient γ' z a) :
    IsRootQuotient γ z ↑(c * a * c⁻¹) := by
  have h_semiconj : SemiconjBy c.val.val γ'.val.val γ.val.val :=
    congrArg (fun g : U (1 : Matrix n n R) ↦ g.val.val) hc.symm
  have h_conj : c.val.val * aeval γ'.val.val z * c.val⁻¹.val = aeval γ.val.val z :=
    c.val.mul_inv_eq_iff_eq_mul.mpr (aeval_semiconj h_semiconj z)
  have ha_conj : c.val.val * (a.val.val * (aeval γ'.val.val z)ᴴ) * c.val⁻¹.val =
      c.val.val * aeval γ'.val.val z * c.val⁻¹.val :=
    congrArg (fun M : Matrix n n R ↦ c.val.val * M * c.val⁻¹.val) ha
  -- As `c` is unitary, `cᴴ = c⁻¹` and the inner factors `c⁻¹ * c` cancel.
  simpa [← h_conj, ← inv_val_eq_conjTranspose, IsRootQuotient, mul_assoc,
    conjTranspose_nonsing_inv] using ha_conj

/-- Let `f` be a ring homomorphism commuting with the involutions. If `a * z(γ)ᴴ = z(γ)`, then
applying `f` to `γ`, to `a` and to the coefficients of `z` preserves this relation. -/
lemma U.isRootQuotient_map {f : R →+* S} (hf : ∀ x : R, f (star x) = star (f x))
    (h_root : IsRootQuotient γ z a) :
    IsRootQuotient (map f hf (one_map_ringHom f) γ) (z.map f)
      (map f hf (one_map_ringHom f) a : U (1 : Matrix n n S)) := by
  have h_map : (a.val.val * (aeval γ.val.val z)ᴴ).map f = (aeval γ.val.val z).map f :=
    congrArg (fun M : Matrix n n R ↦ M.map f) h_root
  show (a.val.val).map f * (aeval ((γ.val.val).map f) (z.map f))ᴴ =
    aeval ((γ.val.val).map f) (z.map f)
  simpa [conjTranspose_map _ hf, map_aeval_matrix] using h_map

/-- If `z(γ)` is invertible, exactly one unitary `a` satisfies `a * z(γ)ᴴ = z(γ)`
(`New.IsRootQuotient`), namely `z(γ) * (z(γ)ᴴ)⁻¹`. -/
lemma U.existsUnique_isRootQuotient (h_unit : IsUnit (aeval γ.val.val z)) :
    ∃! a : U 1, IsRootQuotient γ z a.val.val := by
  have h_invertible : Invertible (aeval γ.val.val z) := h_unit.invertible
  -- The root is `z(γ) / z(γ)ᴴ`, which is unitary as `z(γ)` commutes with its adjoint.
  have h_unitary :
      (aeval γ.val.val z * ⅟(aeval γ.val.val z)ᴴ)ᴴ * 1 *
        (aeval γ.val.val z * ⅟(aeval γ.val.val z)ᴴ) = 1 := by
    simp [commute_conjTranspose_aeval, Commute.left_comm, conjTranspose_nonsing_inv, mul_assoc]
  refine ⟨of isUnit_one _ h_unitary,
    invOf_mul_cancel_right (aeval γ.val.val z) (aeval γ.val.val z)ᴴ, fun b hb ↦ ?_⟩
  exact Subtype.ext (Units.ext (mul_right_eq_iff_eq_mul_invOf.mp hb))

/-- If `x * z(γ)ᴴ = z(γ)` and `y * w(γ)ᴴ = w(γ)`, then `(x * y) * (z * w)(γ)ᴴ = (z * w)(γ)`: the
values of polynomials at `γ` commute with their adjoints. -/
lemma IsRootQuotient.mul (hx : IsRootQuotient γ z x) (hy : IsRootQuotient γ w y) :
    IsRootQuotient γ (z * w) (x * y) := by
  have h_comm :
      (aeval γ.val.val z)ᴴ * aeval γ.val.val w = aeval γ.val.val w * (aeval γ.val.val z)ᴴ :=
    (commute_conjTranspose_aeval γ.val.val).eq
  grind [conjTranspose_mul]

/-! ### Matching pairs and norms -/

/-- Let `z(γ)` be invertible, and let `a * z(γ)ᴴ = z(γ)`. Let `γ * N(γ)ᴴ = N(γ)` for
`N = twistedNorm (.map σ) p z = z * σ(z) * ⋯ * σ^(p-1)(z)` (likewise `twistedNorm (mapEnd hσ) p
c = c * σ(c) * ⋯ * σ^(p-1)(c)`), and let `c` conjugate `σ γ` to `γ`. Then the twisted norm of `c` is
`γ` times that of `a⁻¹ * c`. -/
lemma IsRootQuotient.twistedNorm_eq_mul
    (h_norm : IsRootQuotient γ (twistedNorm (Polynomial.map σ) p z) γ)
    (h_conj : γ * c = c * mapEnd hσ γ) (h_root_a : IsRootQuotient γ z a)
    (h_isUnit : IsUnit (aeval γ.val.val z)) :
    twistedNorm (mapEnd hσ) p c = γ * twistedNorm (mapEnd hσ) p (a⁻¹ * c) := by
  -- By induction on `q`, the quotient of the two norms of length `q` is the root for the norm
  -- of `z` of length `q`, whose value at `γ` is a unit. For `q = p` roots are unique.
  have h_quotient_root (q : ℕ) :
      IsUnit (aeval γ.val.val (twistedNorm (.map σ) q z)) ∧
      IsRootQuotient γ (twistedNorm (.map σ) q z)
        ↑(twistedNorm (mapEnd hσ) q c * (twistedNorm (mapEnd hσ) q (a⁻¹ * c))⁻¹) := by
    induction q with
    | zero => simp [twistedNorm, IsRootQuotient]
    | succ q ih =>
      obtain ⟨ih_unit, ih_root⟩ := ih
      -- Apply `σ`, conjugate by `c` back to `γ`, and multiply by the root `a` of `z`.
      have h_unit : IsUnit (c.val.val * σ.mapMatrix (aeval γ.val.val (twistedNorm (.map σ) q z))) :=
        c.val.isUnit.mul (ih_unit.map σ.mapMatrix)
      have h_root :
          IsRootQuotient γ ((twistedNorm (.map σ) q z).map σ * z)
            ((c *
              mapEnd hσ (twistedNorm (mapEnd hσ) q c * (twistedNorm (mapEnd hσ) q (a⁻¹ * c))⁻¹) *
              c⁻¹).val.val * a.val.val) :=
        (isRootQuotient_conj h_conj (isRootQuotient_map hσ ih_root)).mul h_root_a
      have h_succ : twistedNorm (Polynomial.map σ) (q + 1) z =
          (twistedNorm (Polynomial.map σ) q z).map σ * z :=
        (twistedNorm_succ' (mapRingHom σ).toMonoidHom q z).trans (mul_comm _ _)
      rw [h_succ]
      have h_semiconj : SemiconjBy c.val.val (γ.val.val.map σ) γ.val.val :=
        congrArg (fun g : U (1 : Matrix n n R) ↦ g.val.val) h_conj.symm
      simpa [h_isUnit, aeval_semiconj h_semiconj, twistedNorm_succ', mul_assoc,
        map_aeval_matrix] using And.intro h_unit h_root
  obtain ⟨h_unit_p, h_root_p⟩ := h_quotient_root p
  exact eq_mul_of_mul_inv_eq ((existsUnique_isRootQuotient h_unit_p).unique h_root_p h_norm)

end New

/-!
## Rationality of adelic roots up to a coboundary

The global step of the comparison of traces for a cyclic extension `E'/E` of prime degree
(`New.IsStep`, with its character `μ`). A root (`New.IsNormRoot`) for a polynomial `P` is an adelic
polynomial `z` whose `σ`-norm `N` satisfies `γ = N(γ) / N(γ)ᴴ` at unitary `γ` with characteristic
polynomial `P`, with a determinant condition given by `μ`.

The proof of `New.exists_global_root` works in the CM fields `E'[X] / (q)` for the prime factors `q`
of `P`, applies the Hasse principle `New.IsStep.exists_isSelfAdjoint_of_mem_kerCompNorm` at each
prime factor fixed by `σ`, and glues along the orbits of `σ`.
-/

section GlobalRoot

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.UniqueFactorizationMonoid _root_.AdjoinRoot _root_.MulAction _root_.GRHReadable.Function _root_.Function _root_.Matrix.Norms.L2Operator _root_.Algebra _root_.AlgEquiv _root_.MulDistribMulAction _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.ComplexConjugate _root_.Ring

/-- If `v(γ)` inverts the unitary matrix `γ`, the adjoint of `f(γ)` is obtained by conjugating the
coefficients of `f` and substituting `v` for `X`. -/
lemma New.U.conjTranspose_aeval {R n : Type} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]
    {γ : U (1 : Matrix n n R)} {v : R[X]}
    (hv : aeval (γ : Matrix n n R) v * (γ : Matrix n n R) = 1) (f : R[X]) :
    (aeval (γ : Matrix n n R) f)ᴴ = aeval (γ : Matrix n n R) ((f.map conj).comp v) := by
  have h_inv : (γ : Matrix n n R)ᴴ = aeval (γ : Matrix n n R) v := by
    simpa using left_inv_eq_left_inv γ.property hv
  calc (aeval (γ : Matrix n n R) f)ᴴ = aeval (γ : Matrix n n R)ᴴ (f.map conj) :=
        star_aeval (R := R) (γ : Matrix n n R) f
    _ = aeval (γ : Matrix n n R) ((f.map conj).comp v) := by rw [h_inv, aeval_comp]

/-- The complex eigenvalues of a unitary matrix over a CM field have absolute value `1`. -/
lemma New.U.mul_star_eq_one_of_isRoot_charpoly {K n : Type} [Field K] [NumberField K]
    [IsCMField K] [Fintype n] [DecidableEq n] (γ : U (1 : Matrix n n K)) (φ : K →+* ℂ) {x : ℂ}
    (hx : ((γ : Matrix n n K).charpoly.map φ).IsRoot x) : x * star x = 1 := by
  have h_eigen : x ∈ spectrum ℂ ((γ : Matrix n n K).map φ) := by
    rw [← charpoly_map] at hx
    exact mem_spectrum_of_isRoot_charpoly hx
  have h_unitary : (γ : Matrix n n K).map φ ∈ unitaryGroup n ℂ :=
    U_one_mem_unitaryGroup (U.map φ (by simp) (one_map_ringHom φ) γ)
  exact Unitary.mul_star_self_of_mem (spectrum_subset_unitary_of_mem_unitary h_unitary h_eigen)

open scoped _root_.Classical in
/-- The Chinese remainder theorem for the prime factors of `P`, after a change of coefficients. -/
lemma New.exists_forall_map_dvd_sub {K S : Type} [Field K] [CommRing S] (f : K →+* S) (P : K[X])
    (x : primeFactors P → S[X]) : ∃ r : S[X], ∀ q : primeFactors P, q.val.map f ∣ r - x q := by
  have h_coprime : Pairwise fun q q' : primeFactors P ↦
      IsCoprime (span {q.val.map f}) (span {q'.val.map f}) := by
    intro q q' h_ne
    have h_rel : IsRelPrime q.val q'.val :=
      pairwise_primeFactors_isRelPrime q.property q'.property (Subtype.coe_injective.ne h_ne)
    rw [isCoprime_span_singleton_iff]
    exact h_rel.isCoprime.map (mapRingHom f)
  obtain ⟨r, hr⟩ : ∃ r : S[X], ∀ q : primeFactors P, r - x q ∈ span {q.val.map f} :=
    exists_forall_sub_mem_ideal h_coprime x
  exact ⟨r, fun q ↦ mem_span_singleton.mp (hr q)⟩

open scoped _root_.Classical in
/-- Polynomials congruent modulo every prime factor of `P` agree at an element killed by the
radical of `P`. -/
lemma New.aeval_eq_of_forall_map_dvd_sub {K S A : Type} [Field K] [CommRing S] [Ring A]
    [Algebra S A] (f : K →+* S) {P : K[X]} {a : A}
    (ha : aeval a ((UniqueFactorizationMonoid.radical P).map f) = 0) {g g' : S[X]}
    (hg : ∀ q ∈ primeFactors P, q.map f ∣ g - g') : aeval a g = aeval a g' := by
  have h_coprime : (primeFactors P : Set K[X]).Pairwise fun q q' ↦ IsCoprime (q.map f) (q'.map f) :=
    pairwise_primeFactors_isRelPrime.imp fun q q' h_rel ↦ h_rel.isCoprime.map (mapRingHom f)
  have h_dvd : ∏ q ∈ primeFactors P, q.map f ∣ g - g' := Finset.prod_dvd_of_coprime h_coprime hg
  -- the radical of `P` is the product of its prime factors
  have h_rad_dvd : (radical P).map f ∣ g - g' := by
    rw [UniqueFactorizationMonoid.radical, Polynomial.map_prod]
    exact h_dvd
  have h_zero : aeval a (g - g') = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero h_rad_dvd ha
  rwa [map_sub, sub_eq_zero] at h_zero

/-- Each orbit of a permutation `τ` of a finite type has a representative `r a`, and the position
`j a` of `a` on its orbit, counted from `r a`, grows by one modulo the period under `τ`. -/
lemma New.exists_orbit_representatives {α : Type} [Finite α] (τ : α ≃ α) :
    ∃ (r : α → α) (j : α → ℕ),
      (∀ a : α, r (τ a) = r a) ∧
      (∀ a : α, j a < minimalPeriod τ (r a)) ∧
      (∀ a : α, a = τ^[j a] (r a)) ∧
      ∀ a : α, j (τ a) = (j a + 1) % minimalPeriod τ (r a) := by
  let r (a : α) : α :=
    haveI : Nonempty α := ⟨a⟩
    invFun (periodicOrbit τ) (periodicOrbit τ a)
  have h_mem (a : α) : r (τ a) = r a ∧ a ∈ periodicOrbit τ (r a) := by
    simp [r, τ.injective.mem_periodicPts, invFun_eq, periodicOrbit_apply_eq]
  have h_orbit (a : α) : r (τ a) = r a ∧ ∃ j < minimalPeriod τ (r a), a = τ^[j] (r a) := by
    simpa [periodicOrbit] using h_mem a
  choose r_τ j j_lt hr using h_orbit
  refine ⟨r, j, r_τ, j_lt, hr, fun a ↦ ?_⟩
  rw [← r_τ a]
  -- both sides are the position of `τ a` on the orbit of `r (τ a)`
  have h_iter : τ^[j (τ a)] (r (τ a)) = τ^[(j a + 1) % minimalPeriod τ (r (τ a))] (r (τ a)) := by
    rw [← hr (τ a), iterate_mod_minimalPeriod_eq, r_τ, iterate_succ_apply', ← hr a]
  exact iterate_injOn_Iio_minimalPeriod (j_lt (τ a)) (Nat.mod_lt _ (j_lt (τ a)).pos) h_iter

/-- Transport along the orbits of `τ`. Let `θ a` read `B` in a star ring `A a`, with
`θ (τ a) (T b) = u (τ a) * g a (θ a b)` for units `u`. If at each `a` some `b` with `θ a b` a unit
and `y` in `Y a` make `star (θ a b) * (ι a y * θ a (T^[period of a] b))` self-adjoint, then some
`y a`, `c a` make `ι a (y a) * θ a (T b)` a unit and `star (θ a b)` times it self-adjoint, at every
`a`, whenever `θ a b = θ a (c a)` for all `a`. -/
lemma New.exists_isSelfAdjoint_along_orbits {α B : Type} [Finite α] {A Y : α → Type}
    [∀ a : α, CommRing (A a)] [∀ a : α, StarRing (A a)] [∀ a : α, Monoid (Y a)] (τ : α ≃ α)
    (θ : ∀ a : α, B → A a) (ι : ∀ a : α, Y a →* (A a)ˣ) (g : ∀ a : α, A a →+* A (τ a))
    {u : ∀ a : α, A a} (hu : ∀ a : α, IsUnit (u a)) {T : B → B}
    (hT : ∀ (a : α) (b : B), θ (τ a) (T b) = u (τ a) * g a (θ a b))
    (h_period : ∀ a : α, ∃ (y : Y a) (b : B), IsUnit (θ a b) ∧
      IsSelfAdjoint (star (θ a b) * ((ι a y).val * θ a (T^[minimalPeriod τ a] b)))) :
    ∃ (y : ∀ a : α, Y a) (c : α → B), ∀ b : B, (∀ a : α, θ a b = θ a (c a)) → ∀ a : α,
      IsUnit ((ι a (y a)).val * θ a (T b)) ∧
        IsSelfAdjoint (star (θ a b) * ((ι a (y a)).val * θ a (T b))) := by
  -- With `a = τ^[j a] (r a)`, take `c a = T^[j a] (b₀ (r a))`, and the given factor at the
  -- representatives of the orbits, `1` elsewhere.
  choose y b₀ b₀_unit b₀_adj using h_period
  obtain ⟨r, j, r_τ, j_lt, hr, j_succ⟩ := exists_orbit_representatives τ
  refine ⟨fun a ↦ if j a = 0 then y a else 1, fun a ↦ T^[j a] (b₀ (r a)), fun b hb a ↦ ?_⟩
  obtain ⟨a, rfl⟩ := τ.surjective a
  have T_unit (i : ℕ) : IsUnit (θ (τ^[i] (r a)) (T^[i] (b₀ (r a)))) := by
    induction i with
    | zero => exact b₀_unit _
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply', hT]
      exact (hu _).mul (ih.map _)
  have τ_eq : τ a = τ^[j a + 1] (r a) := by rw [iterate_succ_apply', ← hr]
  have T_eq : θ (τ a) (T b) = θ (τ a) (T^[j a + 1] (b₀ (r a))) := by
    rw [hT, hb, ← hT, iterate_succ_apply']
  have T_succ_unit : IsUnit (θ (τ a) (T^[j a + 1] (b₀ (r a)))) := by
    rw [τ_eq]
    exact T_unit _
  beta_reduce at hb ⊢
  rw [T_eq, hb, r_τ]
  refine ⟨(Units.isUnit _).mul T_succ_unit, ?_⟩
  obtain h_eq | h_lt := Nat.eq_or_lt_of_le (j_lt a)
  · -- `τ a` is the representative
    have hj : j (τ a) = 0 := by rw [j_succ, Nat.add_one, h_eq, Nat.mod_self]
    have h_back : τ a = r a := by rw [τ_eq, Nat.add_one, h_eq, iterate_minimalPeriod]
    rw [ite_eq_left hj, hj, Nat.add_one, h_eq, h_back]
    exact b₀_adj (r a)
  · -- elsewhere the element has the form `star t * t`
    have hj : j (τ a) = j a + 1 := by rw [j_succ, Nat.mod_eq_of_lt h_lt]
    rw [hj, ite_eq_right (Nat.succ_ne_zero _), map_one, Units.val_one, one_mul]
    exact .star_mul_self _

/-- An automorphism of `E'[X] / (q)` that extends `σ` and fixes the root has the prime order
of `σ`. -/
lemma New.orderOf_eq_of_semiconj {E E' : Type} [Field E] [Field E'] [Algebra E E'] {p : ℕ}
    (hp : p.Prime) {σ : Gal(E'/E)} (hσ_pow : σ ^ p = 1) (hσ : σ ≠ 1) {q : E'[X]}
    [Fact (Irreducible q)] {g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q} (hg : Semiconj (of q) σ g)
    (hg_root : g (root q) = root q) : orderOf g = p := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have g_pow : g ^ p = 1 := by
    apply coe_toAlgHom_injective
    ext
    · simp [← coe_pow σ, ← hg.iterate_right p _, hσ_pow]
    · simp [iterate_fixed hg_root]
  have g_ne : g ≠ 1 := by
    intro h_one
    apply hσ
    ext x
    have h_of : of q (σ x) = of q x := by simpa [h_one] using hg x
    exact coe_injective' h_of
  exact orderOf_eq_prime g_pow g_ne

/-- If `γ * N(γ)ᴴ = N(γ)` and `v(γ)` inverts `γ`, the same relation holds for the polynomial `N`
up to nilpotents modulo the characteristic polynomial of `γ`. -/
lemma New.IsRootQuotient.charpoly_dvd_pow {R n : Type} [CommRing R] [StarRing R] [Fintype n]
    [DecidableEq n] {γ : U (1 : Matrix n n R)} {v N : R[X]}
    (hv : aeval (γ : Matrix n n R) v * (γ : Matrix n n R) = 1)
    (hN : IsRootQuotient γ N (γ : Matrix n n R)) :
    (γ : Matrix n n R).charpoly ∣ (X * (N.map conj).comp v - N) ^ Fintype.card n := by
  let D : R[X] := X * (N.map conj).comp v - N
  have h_vanish : aeval (γ : Matrix n n R) D = 0 := by
    rw [map_sub, map_mul, aeval_X, ← U.conjTranspose_aeval hv, hN, sub_self]
  -- `charpoly γ` divides `(charpoly D(γ)).comp D`, and `charpoly 0 = X ^ Fintype.card n`
  have h_dvd : (γ : Matrix n n R).charpoly ∣ (aeval (γ : Matrix n n R) D).charpoly.comp D :=
    charpoly_dvd_charpoly_aeval_comp D
  rwa [h_vanish, charpoly_zero, X_pow_comp] at h_dvd

/-- Let the maps `θ i` detect equality of values at `γ`, and let `β` represent both the adjoint at
`γ` and `star` under each `θ i`. If `x` has an inverse `x'` and `star c * x` is self-adjoint
under every `θ i`, then `x(γ)` is invertible, and every `a` with `a * x(γ)ᴴ = x(γ)` also has
`a * c(γ)ᴴ = c(γ)`. -/
lemma New.isUnit_and_isRootQuotient_of_isSelfAdjoint {R n ι : Type} [CommRing R] [StarRing R]
    [Fintype n] [DecidableEq n] {A : ι → Type} [∀ i : ι, CommRing (A i)]
    [∀ i : ι, StarRing (A i)] [∀ i : ι, Algebra R (A i)] {γ : U (1 : Matrix n n R)}
    (θ : ∀ i : ι, R[X] →ₐ[R] A i)
    (h_glue : ∀ {f f' : R[X]}, (∀ i : ι, θ i f = θ i f') →
      aeval (γ : Matrix n n R) f = aeval (γ : Matrix n n R) f')
    {β : R[X] → R[X]}
    (hβ_adjoint : ∀ f : R[X], (aeval (γ : Matrix n n R) f)ᴴ = aeval (γ : Matrix n n R) (β f))
    (hβ_star : ∀ (i : ι) (f : R[X]), θ i (β f) = star (θ i f)) {x x' c : R[X]}
    (h_inv : ∀ i : ι, θ i x * θ i x' = 1)
    (h_adj : ∀ i : ι, IsSelfAdjoint (star (θ i c) * θ i x)) :
    IsUnit (aeval (γ : Matrix n n R) x) ∧
      ∀ a : Matrix n n R, IsRootQuotient γ x a → IsRootQuotient γ c a := by
  have h_inv_glued : aeval (γ : Matrix n n R) (x * x') = aeval (γ : Matrix n n R) (1 : R[X]) := by
    refine h_glue fun i ↦ ?_
    rw [map_mul, h_inv, map_one]
  have h_inv_γ : aeval (γ : Matrix n n R) x * aeval (γ : Matrix n n R) x' = 1 := by
    rwa [map_mul, map_one] at h_inv_glued
  refine ⟨.of_mul_eq_one _ h_inv_γ, fun a ha ↦ ?_⟩
  have β_eq : aeval (γ : Matrix n n R) (β c) = aeval (γ : Matrix n n R) (β x * (c * x')) := by
    refine h_glue fun i ↦ ?_
    have h_swap : star (θ i x) * θ i c = star (θ i c) * θ i x := by
      rw [← (h_adj i).star_eq, star_mul, star_star]
    rw [map_mul, map_mul, hβ_star, hβ_star, ← mul_assoc, h_swap, mul_assoc, h_inv, mul_one]
  calc
    a * (aeval (γ : Matrix n n R) c)ᴴ =
        a * (aeval (γ : Matrix n n R) x)ᴴ * aeval (γ : Matrix n n R) (c * x') := by
      rw [hβ_adjoint, hβ_adjoint, β_eq, map_mul, mul_assoc]
    _ = aeval (γ : Matrix n n R) (c * (x * x')) := by rw [ha, ← map_mul, mul_left_comm]
    _ = aeval (γ : Matrix n n R) c := by
      refine h_glue fun i ↦ ?_
      rw [map_mul, map_mul, h_inv, mul_one]

/-- The complex roots of a factor `q` of the characteristic polynomial `P` of a unitary matrix over
a CM field have absolute value `1`. -/
lemma New.U.mul_star_eq_one_of_mem_roots_of_dvd {K n : Type} [Field K] [NumberField K]
    [IsCMField K] [Fintype n] [DecidableEq n] (γ : U (1 : Matrix n n K)) (φ : K →+* ℂ)
    {P q : K[X]} (hP : (γ : Matrix n n K).charpoly = P) (hq : q ∣ P) {x : ℂ}
    (hx : x ∈ (q.map φ).roots) :
    x * star x = 1 := by
  have h_root : ((γ : Matrix n n K).charpoly.map φ).IsRoot x := by
    rw [hP]
    exact (isRoot_of_mem_roots hx).dvd (map_dvd φ hq)
  exact U.mul_star_eq_one_of_isRoot_charpoly γ φ h_root

open scoped _root_.Classical in
/-- An automorphism `σ` of `E'` over `E` that fixes the nonzero polynomial `P` maps each prime
factor of `P` to a prime factor of `P`. -/
lemma New.smul_mem_primeFactors_of_smul_eq {E E' : Type} [Field E] [Field E'] [Algebra E E']
    {σ : Gal(E'/E)} {P q : E'[X]} (hP_ne : P ≠ 0) (hP_fix : σ • P = P) (hq : q ∈ primeFactors P) :
    σ • q ∈ primeFactors P := by
  have mem_fac {f : E'[X]} : f ∈ primeFactors P ↔ Irreducible f ∧ f.Monic ∧ f ∣ P :=
    mem_primeFactors.trans (Polynomial.mem_normalizedFactors_iff hP_ne)
  obtain ⟨h_irred, h_monic, h_dvd⟩ := mem_fac.mp hq
  refine mem_fac.mpr ⟨h_irred.map (toMulEquiv _ σ), ?_, ?_⟩
  · simpa [smul_eq_map] using h_monic
  · exact (_root_.map_dvd (toMulEquiv _ σ) h_dvd).trans hP_fix.dvd

/-- Let `z` be a norm root for `P` over `R` with `u = 1` (`New.IsNormRoot`), let `γ` be a unitary
matrix with characteristic polynomial `P`, and let `v' * P + v * X = 1`. Then `P` divides a power
of `X * N̄(v) - N`, where `N` is the twisted norm of `z` under `σ` and `N̄` has conjugated
coefficients. -/
lemma New.IsNormRoot.dvd_pow_of_charpoly_eq {R n : Type} [CommRing R] [StarRing R] [Fintype n]
    [DecidableEq n] {σ : R →+* R} {p : ℕ} {D : Subgroup Rˣ} {P z : R[X]}
    (hz : IsNormRoot n σ p 1 D P z) {γ : U (1 : Matrix n n R)}
    (hγ : (γ : Matrix n n R).charpoly = P)
    {v v' : R[X]} (hv : v' * P + v * X = 1) :
    P ∣ (X * ((twistedNorm (.map σ) p z).map conj).comp v - twistedNorm (.map σ) p z) ^
      Fintype.card n := by
  obtain ⟨-, hz_roots⟩ := hz
  obtain ⟨-, h_quot⟩ := hz_roots γ hγ
  have cayley : aeval (γ : Matrix n n R) P = 0 := by rw [← hγ, aeval_self_charpoly]
  have v_inv : aeval (γ : Matrix n n R) v * (γ : Matrix n n R) = 1 := by
    have h_bezout : aeval (γ : Matrix n n R) (v' * P + v * X) = 1 := by rw [hv, map_one]
    simpa [cayley] using h_bezout
  have h_quot_γ : IsRootQuotient γ (twistedNorm (.map σ) p z) (γ : Matrix n n R) := by
    simpa using h_quot
  rw [← hγ]
  exact IsRootQuotient.charpoly_dvd_pow v_inv h_quot_γ

/-- Let `A` be a finite free algebra over `R` and `D` a subgroup of `Rˣ`. If `det z(M)` lies in `D`
for every square matrix `M` over `R` with `P(M) = 0`, then the norm of `z(a)` from `A` to `R` lies
in `D` for every `a` in `A` with `P(a) = 0`. -/
theorem exists_mem_coe_eq_norm_aeval_of_forall_det_aeval_mem {R A : Type*} [CommRing R]
    [Nontrivial R] [CommRing A] [Algebra R A] [Module.Free R A] [Module.Finite R A] {P z : R[X]}
    {D : Subgroup Rˣ}
    (hz : ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) R), aeval M P = 0 →
      (aeval M z).det ∈ D.toSubmonoid.map (Units.coeHom R))
    {a : A} (ha : aeval a P = 0) : ∃ d ∈ D, (d : R) = Algebra.norm R (aeval a z) := by
  -- apply the hypothesis to the matrix of multiplication by `a` in a basis of `A`
  let b : Module.Basis (Fin (Module.finrank R A)) R A := Module.finBasis R A
  have h_P : aeval (leftMulMatrix b a) P = 0 := by rw [aeval_algHom_apply, ha, map_zero]
  obtain ⟨d, hd, hd_det⟩ := hz _ (leftMulMatrix b a) h_P
  refine ⟨d, hd, ?_⟩
  rw [Algebra.norm_eq_matrix_det b, ← aeval_algHom_apply]
  exact hd_det

open _root_.Polynomial in
/-- The `i`-th power of `Polynomial.mapRingHom f` maps the coefficients by `f ^ i`. -/
theorem Polynomial.mapRingHom_pow_apply {R : Type*} [Semiring R] (f : R →+* R) (i : ℕ)
    (p : R[X]) : (mapRingHom f ^ i) p = p.map (f ^ i) := by
  induction i with
  | zero => simp [RingHom.one_def]
  | succ i ih =>
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, coe_mapRingHom, Polynomial.map_map,
      pow_succ', RingHom.mul_def]

/-- The finite idele of `y` in `Lˣ` is the image of `y` in the finite adeles. -/
lemma New.coe_principalIdele {L : Type*} [Field L] [NumberField L] (y : Lˣ) :
    ((principalIdele y : (𝔸f L)ˣ) : 𝔸f L) = algebraMap L (𝔸f L) y :=
  rfl

/-- The Hasse principle at one prime factor `q`, for the step `E'/E` with character `μ` and `σ` of
prime order `p`. Here `θ` presents the adeles of the CM field `L = E'[X] / (q)` as adelic
polynomials modulo `q`, and `T c = z * σ c`. Here `θ (f̄(v)) = star (θ f)`, `θ z` is a unit with
norm in `kerCompNorm E' μ`, and `q` divides `(X * N̄(v) - N) ^ m` for the twisted norm `N` of `z`.
For `l = p`, or `l = 1` when `σ` fixes `q`, some `y` in `Lˣ` and `c` with `θ c` a unit make
`star (θ c) * (y * θ (T^[l] c))` self-adjoint. -/
lemma New.IsStep.exists_isSelfAdjoint_principalIdele_of_dvd_pow {E E' : Type} [Field E]
    [CMType E] [Field E'] [NumberField E'] [IsCMField E'] [Algebra E E'] {p : ℕ}
    {μ : (𝔸f E)ˣ →* ℂˣ} [hμ : IsStep (E := E) E' μ]
    {σ : Gal(E'/E)} (hp : p.Prime) (hσ_pow : σ ^ p = 1) (hσ : σ ≠ 1) {q v : E'[X]}
    [Fact (Irreducible q)] [IsCMField (AdjoinRoot q)]
    {θ : (𝔸f E')[X] →ₐ[𝔸f E'] 𝔸f (AdjoinRoot q)} (hθ : θ = aeval (root q : 𝔸f (AdjoinRoot q)))
    (hθ_surj : Surjective θ)
    (hθ_dvd : ∀ f : (𝔸f E')[X], q.map (algebraMap E' (𝔸f E')) ∣ f → θ f = 0)
    (hθ_star : ∀ f : (𝔸f E')[X],
      θ ((f.map conj).comp (v.map (algebraMap E' (𝔸f E')))) = star (θ f))
    {z : (𝔸f E')[X]} (hz_unit : IsUnit (θ z))
    (hz_norm : ∃ d ∈ kerCompNorm E' μ, d.val = Algebra.norm (𝔸f E') (θ z))
    {T : (𝔸f E')[X] → (𝔸f E')[X]}
    (hT : T = fun c : (𝔸f E')[X] ↦ z * mapRingHom (adeleMap σ.toRingHom) c) {m : ℕ}
    (h_dvd : q.map (algebraMap E' (𝔸f E')) ∣
      (X * ((twistedNorm (.map (adeleMap σ)) p z).map conj).comp
        (v.map (algebraMap E' (𝔸f E'))) - twistedNorm (.map (adeleMap σ)) p z) ^ m)
    {l : ℕ} (hl : σ • q = q ∧ l = 1 ∨ l = p) :
    ∃ (y : (AdjoinRoot q)ˣ) (c : (𝔸f E')[X]), IsUnit (θ c) ∧
      IsSelfAdjoint (star (θ c) * ((principalIdele y).val * θ (T^[l] c))) := by
  -- the twisted norm `N` of `z` is `T^[p] 1`
  have norm_eq : T^[p] 1 = twistedNorm (.map (adeleMap σ)) p z := by
    rw [hT, iterate_mul_apply, map_one, mul_one, twistedNorm_map_eq_prod]
    exact Finset.prod_congr rfl fun i _ ↦ Polynomial.mapRingHom_pow_apply _ i z
  -- the adeles of `L` have no nilpotents, so `N = root * star N` holds in them
  have h_reduced : IsReduced (𝔸f (AdjoinRoot q)) :=
    isReduced_of_injective (RingHom.pi (evalAt (E := AdjoinRoot q))) DFunLike.coe_injective
  have θ_X : θ X = root q := by rw [hθ, aeval_X]
  set D : (𝔸f E')[X] :=
    X * ((T^[p] 1).map conj).comp (v.map (algebraMap E' (𝔸f E'))) - T^[p] 1 with hD
  have h_pow : θ D ^ m = 0 := by
    rw [← map_pow, hD, norm_eq]
    exact hθ_dvd _ h_dvd
  have h_zero : θ D = 0 := IsNilpotent.eq_zero ⟨m, h_pow⟩
  have h_norm : root q * star (θ (T^[p] 1)) = θ (T^[p] 1) := by
    rwa [hD, map_sub, map_mul, θ_X, hθ_star, sub_eq_zero] at h_zero
  obtain ⟨h_fix, rfl⟩ | rfl := hl
  · -- `σ` fixes `q`: it extends to an automorphism `g` of `L` of order `p` that fixes the root,
    -- and the Hasse principle for `g` applies to the idele `θ z`
    rw [smul_eq_map E' σ] at h_fix
    let g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q := mapAlgEquiv σ q q (.of_eq h_fix)
    have g_conj : Semiconj (of q) σ g := by simp [g, Semiconj]
    have g_root : g (root q) = root q := by simp [g]
    have g_ord : orderOf g = p := orderOf_eq_of_semiconj hp hσ_pow hσ g_conj g_root
    obtain ⟨d, hd, hd_norm⟩ := hz_norm
    -- the norm of `θ z` from `L` to `E` is that of `d` from `E'` to `E`
    have h_norm_eq : Units.map (adeleNorm E (AdjoinRoot q)) hz_unit.unit =
        Units.map (adeleNorm E E') d := by
      ext
      simp [hd_norm]
    have z_mem : hz_unit.unit ∈ kerCompNorm (AdjoinRoot q) μ := (congrArg μ h_norm_eq).trans hd
    have T_conj : Semiconj θ T fun a ↦ θ z * adeleMap g a := by
      intro f
      simp [hθ, hT, g, aeval_def, hom_eval₂, eval₂_map, algebraMap_eq_finAdeleIncl, RingHom.comp]
    have T_iterate : θ (T^[p] 1) = ∏ i ∈ Finset.range (orderOf g),
        adeleMap (↑(g ^ i) : AdjoinRoot q →+* AdjoinRoot q) (θ z) := by
      rw [g_ord, T_conj.iterate_right p 1, map_one, iterate_mul_apply, map_one, mul_one]
      simp only [adeleMap_gal_pow]
    set N : 𝔸f (AdjoinRoot q) := ∏ i ∈ Finset.range (orderOf g),
      adeleMap (↑(g ^ i) : AdjoinRoot q →+* AdjoinRoot q) (hz_unit.unit : 𝔸f (AdjoinRoot q))
      with hN
    have h_prod : N = (root q : 𝔸f (AdjoinRoot q)) * star N := by
      rw [hN, IsUnit.unit_spec, ← T_iterate]
      exact h_norm.symm
    obtain ⟨y, c, hc, h_adj⟩ :=
      hμ.exists_isSelfAdjoint_of_mem_kerCompNorm g_root adjoinRoot_eq_top _ z_mem h_prod
    obtain ⟨c, rfl⟩ := hθ_surj c
    refine ⟨y, c, hc, ?_⟩
    have h_eq : (principalIdele y).val * θ (T^[1] c) =
        (principalIdele y * hz_unit.unit).val * adeleMap g (θ c) := by
      rw [iterate_one, T_conj c, Units.val_mul, IsUnit.unit_spec, mul_assoc]
    rw [h_eq]
    exact h_adj
  · -- `l = p`, and `θ (T^[p] 1)` is the norm `N`: take `c = 1`, and `y` from `N = root * star N`
    -- alone
    obtain ⟨y, hy⟩ := exists_isSelfAdjoint_principalIdele_mul _ h_norm.symm
    refine ⟨y, 1, by simp, ?_⟩
    rw [map_one, star_one, one_mul]
    exact hy

open scoped _root_.Classical in
/-- Transport along the orbits of `σ` (as `τ` on the prime factors `q` of `P`). `θ q` evaluates at
the root of `q` in `𝔸f (E'[X] / (q))`, and `T c = z * σ c` with all `θ q z` units. If at each `q`
some unit `y` and `c` with `θ q c` a unit make `star (θ q c) * (y * θ q (T^[period of q] c))`
self-adjoint, then some `y q`, `c₀ q` make `y q * θ q (T c)` a unit and `star (θ q c)` times it
self-adjoint at all `q`, for every `c` with `θ q c = θ q (c₀ q)` for all `q`. -/
lemma New.exists_isSelfAdjoint_principalIdele_of_forall_minimalPeriod {E E' : Type}
    [Field E] [Field E'] [NumberField E'] [IsCMField E'] [Algebra E E'] {P : E'[X]}
    [∀ q : primeFactors P, Fact (Irreducible q.val)]
    [∀ q : primeFactors P, IsCMField (AdjoinRoot q.val)]
    (θ : ∀ q : primeFactors P, (𝔸f E')[X] →ₐ[𝔸f E'] 𝔸f (AdjoinRoot q.val))
    (hθ : ∀ q : primeFactors P, θ q = aeval (root q.val : 𝔸f (AdjoinRoot q.val)))
    {σ : Gal(E'/E)} (τ : primeFactors P ≃ primeFactors P)
    (hτ : ∀ q : primeFactors P, σ • q.val = (τ q).val)
    {z : (𝔸f E')[X]} (hz_unit : ∀ q : primeFactors P, IsUnit (θ q z)) {T : (𝔸f E')[X] → (𝔸f E')[X]}
    (hT : T = fun c : (𝔸f E')[X] ↦ z * mapRingHom (adeleMap σ.toRingHom) c)
    (h_hasse : ∀ q : primeFactors P, ∃ (y : (AdjoinRoot q.val)ˣ) (c : (𝔸f E')[X]),
      IsUnit (θ q c) ∧
        IsSelfAdjoint (star (θ q c) * ((principalIdele y).val * θ q (T^[minimalPeriod τ q] c)))) :
    ∃ (y : ∀ q : primeFactors P, (AdjoinRoot q.val)ˣ) (c₀ : primeFactors P → (𝔸f E')[X]),
      ∀ c : (𝔸f E')[X], (∀ q : primeFactors P, θ q c = θ q (c₀ q)) → ∀ q : primeFactors P,
        IsUnit ((principalIdele (y q)).val * θ q (T c)) ∧
          IsSelfAdjoint (star (θ q c) * ((principalIdele (y q)).val * θ q (T c))) := by
  -- `σ` induces `g q : L q ≃ L (τ q)`, which carries `T` to a twisted multiplication by `z`
  have τ_map (q : primeFactors P) : Associated (q.val.map σ) (τ q).val := by
    have h_smul : σ • q.val = (τ q).val := hτ q
    rw [smul_eq_map E' σ] at h_smul
    exact .of_eq h_smul
  let g (q : primeFactors P) : AdjoinRoot q.val ≃ₐ[E] AdjoinRoot (τ q).val :=
    mapAlgEquiv σ q (τ q) (τ_map q)
  have θ_T (q : primeFactors P) (f : (𝔸f E')[X]) :
      θ (τ q) (T f) = θ (τ q) z * adeleMap (g q) (θ q f) := by
    simp [hθ, g, hT, aeval_def, hom_eval₂, eval₂_map, algebraMap_eq_finAdeleIncl, RingHom.comp]
  exact exists_isSelfAdjoint_along_orbits τ (fun q f ↦ θ q f) (fun _ ↦ principalIdele)
    (fun q ↦ adeleMap (g q)) hz_unit θ_T h_hasse

open scoped _root_.Classical in
/-- From solutions on the orbits to one global solution: transport along the orbits of `σ`, which
permutes the prime factors `q` of `P` as `τ`, then glue by the Chinese remainder theorem. Here
`v * X ≡ 1` mod `P`, and `θ q` presents the adeles of `E'[X] / (q)` as adelic polynomials modulo
`q`. Also `z` is a unit mod each `q` and `T c = z * σ c`. For each `q`, some unit `y` of `E'[X]/(q)`
and some `c` that is a unit mod `q` make `star c · y · T^[k] c` self-adjoint mod `q`, where `k` is
the length of the `τ`-orbit of `q`. Then some `w` over `E'` and adelic `c` make `x = w * T c`
satisfy, at each adelic unitary `γ` killed by the radical of `P`: `x(γ)` is a unit, and
`a * x(γ)ᴴ = x(γ)` implies `a * c(γ)ᴴ = c(γ)`. -/
lemma New.exists_isUnit_aeval_and_isRootQuotient_of_isSelfAdjoint {E E' n : Type} [Field E]
    [Field E'] [NumberField E'] [IsCMField E'] [Algebra E E'] [Fintype n] [DecidableEq n]
    {P v v' : E'[X]} (hv : v' * P + v * X = 1) [∀ q : primeFactors P, Fact (Irreducible q.val)]
    [∀ q : primeFactors P, IsCMField (AdjoinRoot q.val)]
    (θ : ∀ q : primeFactors P, (𝔸f E')[X] →ₐ[𝔸f E'] 𝔸f (AdjoinRoot q.val))
    (hθ : ∀ q : primeFactors P, θ q = aeval (root q.val : 𝔸f (AdjoinRoot q.val)))
    (hθ_surj : ∀ q : primeFactors P, Surjective (θ q))
    (hθ_ker : ∀ (q : primeFactors P) (f : (𝔸f E')[X]),
      θ q f = 0 ↔ q.val.map (algebraMap E' (𝔸f E')) ∣ f)
    (hθ_rat : ∀ (q : primeFactors P) (f : E'[X]),
      θ q (f.map (algebraMap E' (𝔸f E'))) = AdjoinRoot.mk q.val f)
    (hθ_star : ∀ (q : primeFactors P) (f : (𝔸f E')[X]),
      θ q ((f.map conj).comp (v.map (algebraMap E' (𝔸f E')))) = star (θ q f))
    {σ : Gal(E'/E)} (τ : primeFactors P ≃ primeFactors P)
    (hτ : ∀ q : primeFactors P, σ • q.val = (τ q).val)
    {z : (𝔸f E')[X]} (hz_unit : ∀ q : primeFactors P, IsUnit (θ q z)) (T : (𝔸f E')[X] → (𝔸f E')[X])
    (hT : T = fun c : (𝔸f E')[X] ↦ z * mapRingHom (adeleMap σ.toRingHom) c)
    (h_hasse : ∀ q : primeFactors P, ∃ (y : (AdjoinRoot q.val)ˣ) (c : (𝔸f E')[X]),
      IsUnit (θ q c) ∧
        IsSelfAdjoint (star (θ q c) * ((principalIdele y).val * θ q (T^[minimalPeriod τ q] c)))) :
    ∃ (w : E'[X]) (c : (𝔸f E')[X]), ∀ γ : Gf E' n,
      aeval γ.val.val ((radical P).map (algebraMap E' (𝔸f E'))) = 0 →
      IsUnit (aeval γ.val.val (w.map (algebraMap E' (𝔸f E')) * T c)) ∧
        ∀ a : Matrix n n (𝔸f E'), IsRootQuotient γ (w.map (algebraMap E' (𝔸f E')) * T c) a →
          IsRootQuotient γ c a := by
  -- transport along the orbits of `τ`
  obtain ⟨y, c₀, h_local⟩ :=
    exists_isSelfAdjoint_principalIdele_of_forall_minimalPeriod θ hθ τ hτ hz_unit hT h_hasse
  -- choose `c` and `w` by the Chinese remainder theorem, and an inverse `x'` of `x` modulo each `q`
  obtain ⟨c, hc⟩ : ∃ c : (𝔸f E')[X], ∀ q : primeFactors P,
      q.val.map (algebraMap E' (𝔸f E')) ∣ c - c₀ q :=
    exists_forall_map_dvd_sub (algebraMap E' (𝔸f E')) P c₀
  obtain ⟨w, hw⟩ : ∃ w : E'[X], ∀ q : primeFactors P,
      q.val.map (RingHom.id E') ∣ w - (y q).val.out :=
    exists_forall_map_dvd_sub (RingHom.id E') P fun q ↦ (y q).val.out
  refine ⟨w, c, fun γ hγ ↦ ?_⟩
  set x : (𝔸f E')[X] := w.map (algebraMap E' (𝔸f E')) * T c with hx
  obtain ⟨x', hx'⟩ : ∃ x' : (𝔸f E')[X], ∀ q : primeFactors P,
      q.val.map (algebraMap E' (𝔸f E')) ∣ x' - surjInv (hθ_surj q) (θ q x)⁻¹ʳ :=
    exists_forall_map_dvd_sub (algebraMap E' (𝔸f E')) P fun q ↦ surjInv (hθ_surj q) (θ q x)⁻¹ʳ
  -- read the congruences modulo `q` as equalities in `AdjoinRoot q.val` and its adeles
  have hc_eq (q : primeFactors P) : θ q c = θ q (c₀ q) := by
    simpa only [← hθ_ker, map_sub, sub_eq_zero] using hc q
  have hw_eq (q : primeFactors P) : AdjoinRoot.mk q.val w = (y q).val := by
    have h_mk : AdjoinRoot.mk q.val w = AdjoinRoot.mk q.val (y q).val.out := by
      simpa only [Polynomial.map_id, ← mk_eq_mk] using hw q
    exact h_mk.trans (Quot.out_eq _)
  have hx'_eq (q : primeFactors P) : θ q x' = (θ q x)⁻¹ʳ := by
    simpa only [← hθ_ker, map_sub, sub_eq_zero, surjInv_eq] using hx' q
  have local_prop (q : primeFactors P) :
      IsUnit (θ q x) ∧ IsSelfAdjoint (star (θ q c) * θ q x) := by
    have θ_x : θ q x = (principalIdele (y q)).val * θ q (T c) := by
      rw [hx, map_mul, hθ_rat, hw_eq, coe_principalIdele]
    rw [θ_x]
    exact h_local c hc_eq q
  choose x_unit x_adj using local_prop
  -- an identity under all `θ q` holds modulo the radical of `P`, hence at `γ`
  have glue {f f' : (𝔸f E')[X]} (h_eq : ∀ q : primeFactors P, θ q f = θ q f') :
      aeval γ.val.val f = aeval γ.val.val f' := by
    refine aeval_eq_of_forall_map_dvd_sub _ hγ fun q hq ↦ (hθ_ker ⟨q, hq⟩ _).mp ?_
    rw [map_sub, h_eq, sub_self]
  -- `P` is a multiple of its radical, so `γ` is a root of `P`
  have hγP : aeval γ.val.val (P.map (algebraMap E' (𝔸f E'))) = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero (Polynomial.map_dvd _ (radical_dvd_self (a := P))) hγ
  -- `v` inverts `X` modulo `P`, so `f ↦ f̄(v)` represents the adjoint at `γ`
  have v_inv : aeval γ.val.val (v.map (algebraMap E' (𝔸f E'))) * γ.val.val = 1 := by
    have h_bezout : aeval γ.val.val ((v' * P + v * X).map (algebraMap E' (𝔸f E'))) = 1 := by
      rw [hv, Polynomial.map_one, map_one]
    simpa [hγP] using h_bezout
  have h_inv (q : primeFactors P) : θ q x * θ q x' = 1 := by
    rw [hx'_eq, mul_inverse_cancel _ (x_unit q)]
  exact isUnit_and_isRootQuotient_of_isSelfAdjoint θ glue (U.conjTranspose_aeval v_inv) hθ_star
    h_inv x_adj

open scoped _root_.Classical in
/-- Let `E'/E` be a step with character `μ`, `σ ≠ 1` with `σ ^ p = 1`, `p` prime, `P` the `σ`-fixed
characteristic polynomial of a unitary matrix over `E'`, and `z` a norm root for `P` (its twisted
norm `N` has `γ * N(γ)ᴴ = N(γ)` at adelic unitary `γ` with charpoly `P`;
`det z(A) ∈ kerCompNorm E' μ` if `P(A) = 0`). Then some `w` over `E'` and adelic `c` make
`x = w * z * σ c` satisfy, at each `γ` killed by the radical of `P`: `x(γ)` is a unit, and
`a * x(γ)ᴴ = x(γ)` gives `a * c(γ)ᴴ = c(γ)`. -/
lemma New.exists_global_root {E E' n : Type} [Field E] [CMType E] [Field E'] [NumberField E']
    [IsCMField E'] [Algebra E E'] [Fintype n] [DecidableEq n] {p : ℕ} {μ : (𝔸f E)ˣ →* ℂˣ}
    [hμ : IsStep (E := E) E' μ]
    {σ : Gal(E'/E)} (hp : p.Prime) (hσ_pow : σ ^ p = 1) (hσ : σ ≠ 1) {P : E'[X]}
    (hP : ∃ γ' : U (1 : Matrix n n E'), γ'.val.val.charpoly = P) (hP_fix : σ • P = P)
    {z : (𝔸f E')[X]}
    (hz : IsNormRoot n (adeleMap σ) p 1 (kerCompNorm E' μ) (P.map (algebraMap E' (𝔸f E'))) z) :
    ∃ (w : E'[X]) (c : (𝔸f E')[X]),
      let x : (𝔸f E')[X] := w.map (algebraMap E' (𝔸f E')) * (z * c.map (adeleMap σ))
      ∀ γ : Gf E' n,
        aeval γ.val.val ((UniqueFactorizationMonoid.radical P).map (algebraMap E' (𝔸f E'))) = 0 →
        IsUnit (aeval γ.val.val x) ∧
          ∀ a : Matrix n n (𝔸f E'), IsRootQuotient γ x a → IsRootQuotient γ c a := by
  -- Work in the CM fields `L q = E'[X] / (q)` for the prime factors `q` of `P`, permuted by `σ`.
  -- At each `q` the Hasse principle gives a rational `y` and an adelic `c` making
  -- `y * T^[period] c / c` invariant under conjugation; transport these along the orbits of `σ`,
  -- and glue by the Chinese remainder theorem.
  obtain ⟨γ', hγ'⟩ := hP
  have hp_fact : Fact p.Prime := ⟨hp⟩
  let k : E' →+* 𝔸f E' := algebraMap E' (𝔸f E')
  let T (c : (𝔸f E')[X]) : (𝔸f E')[X] := z * mapRingHom (adeleMap σ.toRingHom) c
  -- `γ₀`, the image of `γ'`, is an adelic unitary element with characteristic polynomial `P`
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : Gf E' n, γ₀.val.val.charpoly = P.map k :=
    ⟨U.map k (fun x : E' ↦ (star_algebraMap_finAdele x).symm) (one_map_ringHom k) γ',
      (charpoly_map γ'.val.val k).trans (congrArg (Polynomial.map k) hγ')⟩
  -- `γ'` is invertible, so `v' * P + v * X = 1` for some `v'` and `v`
  obtain ⟨v', v, hv⟩ : IsCoprime P X := by
    rw [← hγ']
    exact isUnit_aeval_iff_isCoprime.mp (by simp)
  have P_ne : P ≠ 0 := by
    rw [← hγ']
    exact (charpoly_monic _).ne_zero
  have fac (q : primeFactors P) : Fact (Irreducible q.val) ∧ q.val.Monic ∧ q.val ∣ P := by
    have h_mem : q.val ∈ normalizedFactors P := mem_primeFactors.mp q.property
    exact ((Polynomial.mem_normalizedFactors_iff P_ne).mp h_mem).imp_left Fact.mk
  choose irred monic dvd_P using fac
  -- `σ` permutes the prime factors of `P`
  let τ : primeFactors P ≃ primeFactors P :=
    (toPerm σ).subtypePermOfFintype fun q hq ↦ smul_mem_primeFactors_of_smul_eq P_ne hP_fix hq
  -- the twisted norm `N` of `z` has `N = X * N̄(v)` at `γ₀`; `P` divides a power of the difference
  have hv_map : v'.map k * P.map k + v.map k * X = 1 := by
    simpa using congrArg (Polynomial.map k) hv
  have norm_dvd : P.map k ∣ (X * ((twistedNorm (.map (adeleMap σ)) p z).map conj).comp (v.map k) -
      twistedNorm (.map (adeleMap σ)) p z) ^ Fintype.card n :=
    IsNormRoot.dvd_pow_of_charpoly_eq hz hγ₀ hv_map
  -- the roots of `P` have absolute value `1`, so each `L q` is a CM field
  have unit_root (q : primeFactors P) (φ : E' →+* ℂ) (x : ℂ) (hx : x ∈ (q.val.map φ).roots) :
      x * star x = ((1 : ℚ) : ℂ) := by
    exact_mod_cast U.mul_star_eq_one_of_mem_roots_of_dvd γ' φ hγ' (dvd_P q) hx
  -- `θ q` is evaluation at the root of `q`, an adele of `L q`; it presents the adeles of `L q` as
  -- the adelic polynomials modulo `q`
  let θ (q : primeFactors P) : (𝔸f E')[X] →ₐ[𝔸f E'] 𝔸f (AdjoinRoot q.val) :=
    aeval (root q.val : 𝔸f (AdjoinRoot q.val))
  have h_presentation (q : primeFactors P) : ∃ _ : IsCMField (AdjoinRoot q.val),
      root q.val * star (root q.val) = ((1 : ℚ) : AdjoinRoot q.val) ∧
      IsFinAdelePresentation q.val (θ q) :=
    adjoinRoot_cm_presentation (monic q) (unit_root q)
  choose isCM root_star θ_presents using h_presentation
  have surj (q : primeFactors P) : Surjective (θ q) := (θ_presents q).surjective
  have ker (q : primeFactors P) (f : (𝔸f E')[X]) : θ q f = 0 ↔ q.val.map k ∣ f :=
    (θ_presents q).eq_zero_iff f
  have θ_rat (q : primeFactors P) (f : E'[X]) : θ q (f.map k) = mk q.val f :=
    (θ_presents q).apply_map f
  have θ_comp_v_eq_star (q : primeFactors P) (f : (𝔸f E')[X]) :
      θ q ((f.map conj).comp (v.map k)) = star (θ q f) := by
    have h_bezout : mk q.val (v' * P + v * X) = 1 := by rw [hv, map_one]
    have h_inv : mk q.val v * root q.val = 1 := by
      simpa [mk_eq_zero.mpr (dvd_P q)] using h_bezout
    have h_star : root q.val * star (root q.val) = 1 := by simpa using root_star q
    exact (θ_presents q).apply_map_conj_comp (left_inv_eq_right_inv h_inv h_star) f
  -- `θ q z` is an idele of `L q` whose norm to the ideles of `E'` lies in `kerCompNorm E' μ`
  have z_norm (q : primeFactors P) :
      ∃ d ∈ kerCompNorm E' μ, d.val = Algebra.norm (𝔸f E') (θ q z) := by
    obtain ⟨-, hz_roots⟩ := hz
    obtain ⟨h_det, -⟩ := hz_roots γ₀ hγ₀
    exact exists_mem_coe_eq_norm_aeval_of_forall_det_aeval_mem h_det
      ((ker q _).mpr (map_dvd k (dvd_P q)))
  have z_unit (q : primeFactors P) : IsUnit (θ q z) := by
    obtain ⟨d, -, hd_norm⟩ := z_norm q
    exact lmul_isUnit_iff.mp ((LinearMap.isUnit_iff_isUnit_det _).mpr ⟨d, hd_norm⟩)
  -- the Hasse principle at `q`, for `T` iterated once round the orbit of `q`
  have hasse (q : primeFactors P) : ∃ (y : (AdjoinRoot q.val)ˣ) (c : (𝔸f E')[X]), IsUnit (θ q c) ∧
      IsSelfAdjoint (star (θ q c) * ((principalIdele y).val * θ q (T^[minimalPeriod τ q] c))) := by
    have τ_pow : (τ ^ p) q = q := by simp [τ, ← toPermHom_apply, ← map_pow, hσ_pow]
    have h_period : σ • q.val = q.val ∧ minimalPeriod τ q = 1 ∨ minimalPeriod τ q = p := by
      obtain h_fix | h_move := eq_or_ne (τ q) q
      · exact .inl ⟨congrArg Subtype.val h_fix, minimalPeriod_eq_one_iff_isFixedPt.mpr h_fix⟩
      · exact .inr (minimalPeriod_eq_prime τ_pow h_move)
    exact IsStep.exists_isSelfAdjoint_principalIdele_of_dvd_pow hp hσ_pow hσ rfl (surj q)
      (fun f hf ↦ (ker q f).mpr hf) (θ_comp_v_eq_star q) (z_unit q) (z_norm q) rfl
      ((map_dvd k (dvd_P q)).trans norm_dvd) h_period
  -- transport along the orbits of `τ`, and glue by the Chinese remainder theorem
  exact exists_isUnit_aeval_and_isRootQuotient_of_isSelfAdjoint (n := n) hv θ (fun _ ↦ rfl) surj
    ker θ_rat θ_comp_v_eq_star τ (fun _ ↦ rfl) z_unit T rfl hasse

end GlobalRoot
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.StepMatchingPairs
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke-stable matching pairs for a step E'/E at split matched places

This file constructs sets of matching pairs of test functions (`New.IsMatchingPairAbove`) for a
step `E'/E` that are stable under Hecke operators. It works at places of `E` that are split over
`E⁺` and matched (`New.IsMatched`: `μ` is trivial there and the places above are permuted freely
by the Galois group). The pairs come from functions that are bi-invariant under the elements
integral at a set `V` of places of `E'` with one place above each pair `{w, star w}`. This file
also gives a criterion, `New.IsStep.isNormRoot_of_one_side`, for a root (`New.IsNormRoot`) that
is `1` outside the places above a set `T` of places of `E` containing no two conjugate ones.

## Main definitions and results

* `New.biInvariantPairs`, `New.isMatchingPairAbove_of_mem_biInvariantPairs`: the pairs
  `(F ∘ baseChangeGf, 1_K * F)`, where `F` is bi-invariant at `V`; they are matching pairs above
  the places below `V`.
* `New.exists_isHeckeStableMatching`: a set of matching pairs that contains the pair of indicator
  functions of the level and is stable under the Hecke operators `(T_{w,j}, T_{u,j})`.

Notions from other files:
* `New.Gf.supportedOn`, `New.Gf.trivialOn`: the elements with component `1` at every place outside
  `S ∪ S̄`, and those with component `1` at every place of `S`.
* `New.localLevel`: the elements whose component at each `w ∈ S` lies in `K w`; by default `K w` is
  `New.localIntGL`, the integral matrices with integral inverse.
* `New.IsStep`: the extension `E'/E` with a character `μ` of the finite ideles of `E` that detects
  norms.
* `New.IsMatched`: the places of `E` that split completely in `E'` and at which `μ` is trivial.
* `New.IsMatchingPairAbove`: matching pairs of functions at the places of `E'` above `S ∪ S̄`.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` and `Lib.Adelic.Hecke.ClassSums` for
sources.
-/

namespace New

section MatchedPlacePairs

open _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Gf _root_.GRHReadable.New.Variety _root_.Module _root_.Matrix.Module

variable {E E' n W : Type _} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E'] [Fintype n]
  [DecidableEq n] {σ : Gal(E'/E)} [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ (Gf E' n) W} {u : FinPlace E'}

attribute [-simp] evalAt_apply in
/-- Let `E'/E` be a step for `μ` and `σ` an element of `Gal(E'/E)`. Let `T` be a set of places of
`E` at which `μ` is trivial and which contains no place together with its conjugate, and let `B`
be the set of places of `E'` above `T` and its conjugates. Let `z` be a polynomial over the finite
adeles of `E'` that is `1` at every place not above `T`, and whose twisted norm along `σ`, with
`p` factors, is `X` modulo `P` at every place above `T`. Then:
* `z` is a norm root for `P` on `B` (`New.IsNormRoot`, for the ideles killed by `μ` after the
  norm);
* if unitary `γ` and `a` satisfy `a * ((idem B • z)(γ))ᴴ = (idem B • z)(γ)`, then at each place
  `u` above `T` the component of `a` is `z_u(γ_u)`. -/
lemma IsStep.isNormRoot_of_one_side {μ : (𝔸f E)ˣ →* ℂˣ} (hμ : IsStep E' μ)
    {B : Set (FinPlace E')} {T : Set (FinPlace E)} (hB : B = placesAbove E' T)
    (hμ_loc : ∀ w ∈ T, ∀ x : (LocField w)ˣ, μ (locIdele w x) = 1) (hT : ∀ w ∈ T, star w ∉ T)
    {p : ℕ} {P z : (𝔸f E')[X]} [NeZero p]
    (hz : ∀ u : FinPlace E', u.below E ∉ T → z.map (evalAt u) = 1)
    (hP : ∀ u : FinPlace E', u.below E ∈ T →
      P.map (evalAt u) ∣ (twistedNorm (Polynomial.map (adeleMap σ)) p z).map (evalAt u) - X) :
    IsNormRoot n (adeleMap σ) p (idem B) (kerCompNorm E' μ) P z ∧
      ∀ γ a : Gf E' n, IsRootQuotient γ (idem B • z) a → ∀ u : FinPlace E', u.below E ∈ T →
        (a.atPlace u : Matrix n n (LocField u)) =
          aeval (γ.atPlace u : Matrix n n (LocField u)) (z.map (evalAt u)) := by
  classical
  -- The norm of `z`, evaluated at a unitary `g` with characteristic polynomial `P`, is `g` at the
  -- places above `T` and `1` elsewhere. So it is invertible, which makes `z` prime to `P`.
  have ev_idem (u : FinPlace E') (S : Set (FinPlace E')) :
      evalAt u (idem S) = if u ∈ S then 1 else 0 := idem_apply S u
  have mem_B (u : FinPlace E') : u ∈ B ↔ u.below E ∈ T ∨ star (u.below E) ∈ T := by
    rw [hB]
    rfl
  refine ⟨⟨?_, ?_⟩, fun γ a ha u hu ↦ ?_⟩
  · -- off `B` the polynomial `z` is `1`
    ext i u
    by_cases huB : u ∈ B
    · simp [← evalAt_apply, ev_idem, huB]
    · have hz_u : z.map (evalAt u) = 1 := hz u fun hu ↦ huB ((mem_B u).2 (.inl hu))
      simp [← evalAt_apply, ← coeff_map, ev_idem, huB, hz_u]
  · rintro g rfl
    have h_norm : (twistedNorm (Polynomial.map (adeleMap σ)) p z).aeval g.val.val =
        cutGL (idem_mul_self (FinPlace.below E ⁻¹' T)) g.val := by
      refine matrix_ext_evalAt fun u ↦ ?_
      by_cases hu : u.below E ∈ T
      · -- the norm is `X` modulo the characteristic polynomial; use Cayley–Hamilton
        obtain ⟨q, hq⟩ := hP u hu
        have h_norm_u : (twistedNorm (Polynomial.map (adeleMap σ)) p z).map (evalAt u) =
            g.val.val.charpoly.map (evalAt u) * q + X := sub_eq_iff_eq_add.1 hq
        rw [map_aeval_matrix, h_norm_u]
        simp [ev_idem, hu, aeval_self_charpoly, ← charpoly_map, cutGL, Matrix.map_add, map_smul']
      · -- no conjugate of `u` lies above `T`, so every factor of the norm is `1` at `u`
        have h_conj (f : E' →+* E') : (z.map (adeleMap f)).map (evalAt u) =
            (z.map (evalAt (u.comap f))).map (locMap f rfl) :=
          (z.map_map (adeleMap f) (evalAt u)).trans
            (z.map_map (evalAt (u.comap f)) (locMap f rfl)).symm
        simp [h_conj, hz, hu, ev_idem, twistedNorm_map_eq_prod, adeleMap_gal_pow, map_aeval_matrix,
          Polynomial.map_prod, cutGL, Matrix.map_add, map_smul']
    have h_coprime :
        IsCoprime g.val.val.charpoly (∏ i ∈ .range p, z.map (adeleMap σ ^ i)) := by
      rw [← twistedNorm_map_eq_prod, ← isUnit_aeval_iff_isCoprime, h_norm]
      exact Units.isUnit _
    -- `z` is the factor `i = 0` of its norm
    have h_coprime_z : IsCoprime g.val.val.charpoly (z.map (adeleMap σ ^ 0)) :=
      h_coprime.of_prod_right 0 (Finset.mem_range.2 (NeZero.pos p))
    obtain ⟨c, b, hb⟩ := h_coprime_z
    refine ⟨fun m M hM ↦ ?_, matrix_ext_evalAt fun u ↦ ?_⟩
    · -- `det z(M)` is an idele `d`; above `T` use `hμ_loc`, elsewhere its component is `1`
      have h_eval : aeval M (c * g.val.val.charpoly + b * z.map (adeleMap σ ^ 0)) = 1 := by
        rw [hb, map_one]
      have h_inv : aeval M b * aeval M z = 1 := by simpa [hM, one_def] using h_eval
      obtain ⟨d, hd⟩ : IsUnit (aeval M z).det := isUnit_det_of_left_inverse h_inv
      refine ⟨d, mem_of_locIdele_mem hμ.isClopen_kerCompNorm.isClosed fun u ↦ ?_, hd⟩
      by_cases hu : u.below E ∈ T
      · simp [adeleNorm_locIdele, hμ_loc _ hu]
      · have hd_val : (ideleAt u d : LocField u) = 1 := by
          simp [ideleAt, map_det, hd, hz u hu, map_aeval_matrix]
        simp [Units.val_eq_one.1 hd_val]
    · -- above `T` this reads `g * 1 = g`, at the conjugate places `g * g⁻¹ = 1`, and at the
      -- other places `1 * 1 = 1`
      rw [h_norm]
      by_cases hu : u.below E ∈ T
      · simp [← U.inv_val_eq_conjTranspose, Matrix.map_sub, ev_idem, mem_B, hu, hT _ hu, cutGL,
          star_idem, Matrix.map_add, map_smul', below_star]
      · by_cases hu' : star (u.below E) ∈ T <;>
          simp [← U.inv_val_eq_conjTranspose, Matrix.map_sub, ev_idem, mem_B, hu, hu', cutGL,
            star_idem, Matrix.map_add, map_smul', below_star]
  · -- take `ha` at `u`: the adjoint factor comes from `star u`, not above `T`, where `z = 1`
    have h_adj (M : Matrix n n (𝔸f E')) :
        Mᴴ.map (evalAt u) = (M.map (evalAt (star u)))ᵀ.map (conjLoc (star_star u)) := rfl
    have ha_u : ((a : Matrix n n (𝔸f E')) * (aeval (γ : Matrix n n (𝔸f E')) (idem B • z))ᴴ).map
          (evalAt u) = (aeval (γ : Matrix n n (𝔸f E')) (idem B • z)).map (evalAt u) :=
      congrArg (Matrix.map · (evalAt u)) ha
    show (a : Matrix n n (𝔸f E')).map (evalAt u) =
      aeval ((γ : Matrix n n (𝔸f E')).map (evalAt u)) (z.map (evalAt u))
    simpa [hB, mem_B, ev_idem, hz, hT, hu, h_adj, placesAbove, star_idem, map_smul', below_star,
      map_aeval_matrix] using ha_u

/-- Let `π` be a representation of the unitary group over `E'`, let `u` be a split place of `E'`
whose place `w` below is split, and let `E_w → E'_u` be onto. Let `x` be spherical at `u` (fixed by
the elements supported at `u` and integral there) and fixed by the elements supported at the other
places above `w` and their conjugates. Then the Hecke operator `T_{w,j}` of `π ∘ baseChangeGf` and
the Hecke operator `T_{u,j}` of `π` agree on `x`. -/
lemma heckeSplit_comp_baseChangeGf (hu : u.IsSplit) (hw : (u.below E).IsSplit)
    (h_surj : Function.Surjective (locMap (algebraMap E E') (Eq.refl (u.below E)))) {j : ℕ}
    {x : W} (hx : x ∈ sphericalAt π u)
    (h_fix : ∀ k ∈ supportedOn n (FinPlace.below E ⁻¹' {u.below E} \ {u}), π k x = x) :
    heckeSplit (π.comp baseChangeGf) hw j x = heckeSplit π hu j x := by
  -- Transport the Hecke operator along `φ : GL n (E_w) → GL n (E'_u)`, `w` the place below `u`.
  -- It is onto since `E_w → E'_u` is, and the preimage of `localIntGL n u` is `localIntGL n w`.
  let φ : GL n (LocField (u.below E)) →* GL n (LocField u) := GeneralLinearGroup.map (locMap _ rfl)
  have h_right_inv (g : GL n (LocField u)) (k : localIntGL n u) :
      (basicDoubleCoset n u j).indicator (1 : GL n (LocField u) → ℂ) (g * k) =
        (basicDoubleCoset n u j).indicator 1 g := by
    simp
  have h_finite : HasFiniteCosets (localIntGL n (u.below E))
      ((basicDoubleCoset n (u.below E) j).indicator (1 : GL n (LocField (u.below E)) → ℂ)) := by
    simp
  have h_preimage (g : GL n (LocField (u.below E))) :
    φ g ∈ localIntGL n u ↔ g ∈ localIntGL n (u.below E) :=
    map_locMap_mem_intGL_iff rfl
  refine heckeFun_comp φ h_right_inv ((mem_sphericalAt_iff _).1 hx) h_finite
    (GL_map_surjective _ h_surj) h_preimage (fun g ↦ ?_) fun g ↦ ?_
  · -- the two elements differ by one supported at the other places above `w` and their
    -- conjugates, and such an element fixes `x`
    show π (baseChangeGf (ofSplitPlace hw g)) x = π (ofSplitPlace hu (φ g)) x
    have h_supp : (ofSplitPlace hu (φ g))⁻¹ * baseChangeGf (ofSplitPlace hw g) ∈
        supportedOn n (FinPlace.below E ⁻¹' {u.below E} \ {u}) := by
      -- the two elements have the same component at `u`
      have h_at_u : ((ofSplitPlace hu (φ g))⁻¹ * baseChangeGf (ofSplitPlace hw g)).atPlace u =
        1 := by
        simp [φ, atPlace_baseChangeGf]
      refine mem_supportedOn.2 fun v hv hv_star ↦ ?_
      by_cases h_star : star v = u
      · subst h_star
        exact atPlace_star_eq_one_iff.1 h_at_u
      by_cases h_eq : v = u
      · rwa [h_eq]
      -- both are `1` at a place that lies above neither `w` nor `star w`
      have h_below : v.below E ≠ u.below E := fun h ↦ hv ⟨h, h_eq⟩
      have h_below_star : star (v.below E) ≠ u.below E :=
        fun h ↦ hv_star ⟨(below_star v).trans h, h_star⟩
      simp [h_eq, h_star, h_below, h_below_star, atPlace_ofSplitPlace_of_ne, atPlace_baseChangeGf]
    calc π (baseChangeGf (ofSplitPlace hw g)) x
        = π (ofSplitPlace hu (φ g) * ((ofSplitPlace hu (φ g))⁻¹ * baseChangeGf (ofSplitPlace hw g)))
          x := by
          rw [mul_inv_cancel_left]
      _ = π (ofSplitPlace hu (φ g)) (π ((ofSplitPlace hu (φ g))⁻¹ * baseChangeGf
        (ofSplitPlace hw g)) x) := by
          rw [map_mul, Module.End.mul_apply]
      _ = π (ofSplitPlace hu (φ g)) x := by rw [h_fix _ h_supp]
  · -- a uniformiser of `E'_u` comes from `E_w`, so valuations and `basicDoubleCoset` are preserved
    have h_unit : ∃ ϖ : LocField (u.below E),
        IsUnit (Valued.v (locMap (algebraMap E E') rfl ϖ)).log := by
      refine (h_surj (uniformizer u)).imp fun ϖ hϖ ↦ ?_
      rw [hϖ]
      simp
    have h_val (y : LocField (u.below E)) :
        Valued.v (locMap (algebraMap E E') rfl y) = Valued.v y :=
      v_locMap_eq_of_isUnit_log _ rfl h_unit y
    -- `-coe_units_inv` keeps `↑(g⁻¹)` whole, so that `← map_inv` moves the map past the inverse
    simp [φ, basicDoubleCoset, indicator_apply, ← map_inv, -coe_units_inv, ← map_det,
      ← mapMatrix_apply, h_val]

/-- A set `St` of pairs `(f, φ)` of functions on the finite adelic unitary groups over `E` and `E'`
is stable under the Hecke operators `(T_{w,j}, T_{u,j})` for every `j`: for each pair, the pair
`(T_{w,j} f, T_{u,j} φ)` lies in `St`, the groups acting by left translation; `T_{u,j}` is
`heckeSplit`, the Hecke operator of the indicator of `basicDoubleCoset n u j` at level
`localIntGL n u`. The condition is empty unless `w` and `u` are both split. -/
def IsHeckeStableAt (St : Set ((Gf E n → ℂ) × (Gf E' n → ℂ))) (w : FinPlace E)
    (u : FinPlace E') : Prop :=
  ∀ x ∈ St, ∀ (hw : w.IsSplit) (hu : u.IsSplit) (j : ℕ),
    (heckeSplit leftTranslation hw j x.1, heckeSplit leftTranslation hu j x.2) ∈ St

/-- A set `St` of pairs of functions on the finite adelic unitary groups over `E` and `E'`, all of
them matching pairs of level `B` above `S` for `σ` and `μ` (`New.IsMatchingPairAbove`). It contains
the indicator function of `B`, paired with its composition with `baseChangeGf`, and for each
place `w` of `S` it is stable under the Hecke operators at `w` and at some place above `w`. -/
structure IsHeckeStableMatching (σ : Gal(E'/E)) (μ : (𝔸f E)ˣ →* ℂˣ) (S : Set (FinPlace E))
    (B : Subgroup (Gf E' n)) (St : Set ((Gf E n → ℂ) × (Gf E' n → ℂ))) : Prop where
  /-- `St` contains the indicator function of `B`, paired with its composition with
  `baseChangeGf`. -/
  indicator_mem :
    ((B : Set (Gf E' n)).indicator 1 ∘ baseChangeGf, (B : Set (Gf E' n)).indicator 1) ∈ St
  /-- Every member of `St` is a matching pair of level `B` above `S`. -/
  isMatchingPairAbove : ∀ x ∈ St, IsMatchingPairAbove σ μ S B x.1 x.2
  /-- Above each `w` in `S` there is a place `u` such that `St` is stable under
  `(T_{w,j}, T_{u,j})`. -/
  exists_isHeckeStableAt : ∀ w ∈ S, ∃ u : FinPlace E', u.below E = w ∧ IsHeckeStableAt St w u

variable (E) in
/-- The unordered pair made of the place of `E` below `u` and its conjugate. -/
noncomputable def belowPair (u : FinPlace E') : Sym2 (FinPlace E) :=
  s(u.below E, star (u.below E))

omit [CMType E'] in
/-- Let `S` be a set of split places of `E`. There is a set `V` of places of `E'` with exactly one
place above each pair `{w, star w}` with `w ∈ S`. In detail:
* every place of `V` lies above a place of `S`;
* no two places of `V` lie above the same place of `E`;
* the places below `V` include no place together with its conjugate;
* `S` and the places below `V` have the same closure under conjugation. -/
lemma exists_places_above_one_side {S : Set (FinPlace E)} (h_split : ∀ w ∈ S, w.IsSplit) :
    ∃ V : Set (FinPlace E'),
      (∀ u ∈ V, u.below E ∈ S) ∧
      InjOn (FinPlace.below E) V ∧
      (∀ w ∈ FinPlace.below E '' V, star w ∉ FinPlace.below E '' V) ∧
      S.conjClosure = (FinPlace.below E '' V).conjClosure := by
  -- Choose `V` among the places above `S` such that `belowPair` is a bijection from `V` onto the
  -- pairs `{w, star w}` with `w ∈ S`.
  obtain ⟨V, hV, h_bij⟩ := exists_subset_bijOn (FinPlace.below (L := E') E ⁻¹' S) (belowPair E)
  have hV_inj_pair : InjOn (belowPair E) V := h_bij.injOn
  have hV_surj_pair :
      SurjOn (belowPair E) V (belowPair E '' (FinPlace.below (L := E') E ⁻¹' S)) :=
    h_bij.surjOn
  have h_cover (w : FinPlace E) (hw : w ∈ S) :
      ∃ v ∈ V, v.below E = w ∨ v.below E = star w := by
    obtain ⟨u, rfl⟩ := FinPlace.comap_surjective (algebraMap E E') w
    obtain ⟨v, hv, h_pair⟩ : ∃ v ∈ V, belowPair E v = belowPair E u :=
      hV_surj_pair (mem_image_of_mem _ hw)
    rcases Sym2.eq_iff.1 h_pair with ⟨h_eq, -⟩ | ⟨h_eq, -⟩
    · exact ⟨v, hv, .inl h_eq⟩
    · exact ⟨v, hv, .inr h_eq⟩
  have hV_inj : InjOn (FinPlace.below E) V := by
    intro u hu v hv h_below
    have h_pair_eq : belowPair E u = belowPair E v := by simp [belowPair, h_below]
    exact hV_inj_pair hu hv h_pair_eq
  refine ⟨V, hV, hV_inj, ?_, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    have h_pair_eq : belowPair E u = belowPair E v := by simp [belowPair, hvu, Sym2.eq_swap]
    obtain rfl : u = v := hV_inj_pair hu hv h_pair_eq
    exact h_split _ (hV hu) hvu.symm
  · rintro w (hw | hw)
    · obtain ⟨v, hv, hvw | hvw⟩ := h_cover w hw
      exacts [.inl ⟨v, hv, hvw⟩, .inr ⟨v, hv, hvw⟩]
    · obtain ⟨v, hv, hvw | hvw⟩ := h_cover (star w) hw
      exacts [.inr ⟨v, hv, hvw⟩, .inl ⟨v, hv, hvw.trans (star_star w)⟩]
  · have h_sub : FinPlace.below E '' V ⊆ S := image_subset_iff.2 hV
    exact union_subset_union h_sub (preimage_mono h_sub)

/-- Let `u` and `v` be places of `E'` above the same place of `E`. If the base change of `g` is
integral at `v` (its component lies in `localIntGL`, the integral matrices with integral inverse),
then it is integral at `u`. -/
lemma atPlace_baseChangeGf_mem_localIntGL {v : FinPlace E'} (h_below : v.below E = u.below E)
    {g : Gf E n} (hg : (baseChangeGf g).atPlace v ∈ localIntGL n v) :
    (baseChangeGf g).atPlace u ∈ localIntGL n u := by
  have h_down : g.atPlace (v.below E) ∈ localIntGL n (v.below E) :=
    (map_locMap_mem_intGL_iff rfl).1 hg
  rw [h_below] at h_down
  exact (map_locMap_mem_intGL_iff rfl).2 h_down

omit [CMType E] in
/-- Let `galoisGf σ` be the action of `σ` on the finite adelic unitary group, entry by entry. If
`k` is integral at the place `u.comap (σ ^ i)`, then its `i`-th image under `galoisGf σ` is
integral at `u`. -/
lemma atPlace_iterate_galoisGf_mem_localIntGL (i : ℕ) {k : Gf E' n}
    (hk : k.atPlace (u.comap ↑(σ ^ i)) ∈ localIntGL n (u.comap ↑(σ ^ i))) :
    ((galoisGf σ)^[i] k).atPlace u ∈ localIntGL n u := by
  induction i generalizing k with
  | zero => exact hk
  | succ i ih => exact ih ((map_locMap_mem_intGL_iff _).2 hk)

/-- If every `g ≠ 1` in the Galois group moves `u`, then `E_w → E'_u` is onto, where `w` is the
place below `u`. -/
lemma locMap_surjective_of_comap_ne [IsGalois E E']
    (h_moved : ∀ g ≠ (1 : Gal(E'/E)), u.comap g ≠ u) :
    Function.Surjective (locMap (algebraMap E E') (Eq.refl (u.below E))) := by
  -- The norm of the adele that is `y` at `u` and `1` elsewhere has component `y` at `u`.
  intro y
  have h_norm : finAdeleIncl E E' (adeleNorm E E' (1 + singleAdele u (y - 1))) =
      ∏ g : Gal(E'/E), adeleMap g (1 + singleAdele u (y - 1)) :=
    finAdeleIncl_adeleNorm E E' (1 + singleAdele u (y - 1))
  have h_prod :
      evalAt u (∏ g : Gal(E'/E), adeleMap g (1 + singleAdele u (y - 1))) = y := by
    have h_coe_one : ((1 : Gal(E'/E)) : E' →+* E') = RingHom.id E' := rfl
    rw [map_prod, Fintype.prod_eq_single 1, h_coe_one, adeleMap_id]
    · simp
    · simp +contextual [h_moved, adeleMap_apply]
  exact ⟨_, (congrArg (evalAt u) h_norm).trans h_prod⟩

variable (E) in
/-- The places of `E'` outside `V` that lie above the same place of `E` as a place of `V`. -/
def otherConjugates (V : Set (FinPlace E')) : Set (FinPlace E') :=
  FinPlace.below E ⁻¹' FinPlace.below E '' V \ V

/-- `F` is invariant on both sides under the elements `k` that are integral at `V`:
`F (k⁻¹ * g) = F g` (left translation) and `F (g * k) = F g` for every `g`. -/
def IsBiInvariantAt (V : Set (FinPlace E')) (F : Gf E' n → ℂ) : Prop :=
  ∀ k ∈ localLevel n V, leftTranslation k F = F ∧ ∀ g : Gf E' n, F (g * k) = F g

variable (E n) in
/-- The pairs `(F ∘ baseChangeGf, 1_K * F)`, where `F` is bi-invariant at `V` and `K` is the
group of elements integral at `otherConjugates E V`. -/
noncomputable def biInvariantPairs (V : Set (FinPlace E')) :
    Set ((Gf E n → ℂ) × (Gf E' n → ℂ)) :=
  {(F ∘ baseChangeGf, indicator (localLevel n (otherConjugates E V)) 1 * F) |
    (F : Gf E' n → ℂ) (_ : IsBiInvariantAt V F)}

/-- An element is integral at every place above the places below `V` and their conjugates if
and only if it is integral at the places of `V` and at the other places above the same places of
`E` (`New.otherConjugates`). -/
lemma mem_localLevel_placesAbove_image {V : Set (FinPlace E')} {g : Gf E' n} :
    g ∈ localLevel n (placesAbove E' (FinPlace.below E '' V)) ↔
      g ∈ localLevel n V ∧ g ∈ localLevel n (otherConjugates E V) := by
  -- A unitary element is integral at `star u` iff it is integral at `u`.
  constructor
  · -- the places of `V` and the other conjugates all lie above the places below `V`
    intro hg
    refine ⟨fun u hu ↦ hg u (.inl ⟨u, hu, rfl⟩), ?_⟩
    rintro u ⟨hu_below, -⟩
    exact hg u (.inl hu_below)
  rintro ⟨hgV, hgA⟩
  have h_fibre (u : FinPlace E') (hu : u.below E ∈ FinPlace.below E '' V) :
      g.atPlace u ∈ localIntGL n u := by
    by_cases huV : u ∈ V
    · exact hgV u huV
    · exact hgA u ⟨hu, huV⟩
  rintro u (hu | hu)
  · exact h_fibre u hu
  · have h_star_below : (star u).below E ∈ FinPlace.below E '' V := by rwa [below_star]
    exact atPlace_star_mem_iff.1 (h_fibre (star u) h_star_below)

/-- Let `E'/E` be a step for `μ` and `σ ≠ 1`. Let `V` be a set of places of `E'` above matched
places of `E` (`New.IsMatched`), with at most one place above each place of `E`, and such that the
places below `V` include no place together with its conjugate. Then every pair in
`biInvariantPairs E n V` is a matching pair above the places below `V`, of level the group of
elements integral at the places above them and their conjugates. These pairs are
`(F ∘ baseChangeGf, 1_K * F)`, with `F` bi-invariant at `V` and `K` the elements integral at
`otherConjugates E V`. -/
lemma isMatchingPairAbove_of_mem_biInvariantPairs {μ : (𝔸f E)ˣ →* ℂˣ} (hσ : σ ≠ 1)
    [hμ : IsStep E' μ] {V : Set (FinPlace E')} (h_matched : ∀ v ∈ V, IsMatched E' μ (v.below E))
    (hV_inj : InjOn (FinPlace.below E) V)
    (hV_side : ∀ w ∈ FinPlace.below E '' V, star w ∉ FinPlace.below E '' V)
    {x : (Gf E n → ℂ) × (Gf E' n → ℂ)} (hx : x ∈ biInvariantPairs E n V) :
    IsMatchingPairAbove σ μ (FinPlace.below E '' V)
      (localLevel n (placesAbove E' (FinPlace.below E '' V))) x.1 x.2 := by
  classical
  -- The root is `X` at `V` and `1` elsewhere. Write `A` for the other conjugates.
  obtain ⟨F, hF, rfl⟩ := hx
  set B := localLevel n (placesAbove E' (FinPlace.below E '' V))
  set A := otherConjugates E V with hA
  have hB {g : Gf E' n} : g ∈ B ↔ g ∈ localLevel n V ∧ g ∈ localLevel n A :=
    mem_localLevel_placesAbove_image
  have h_bij : Function.Bijective (fun i : Fin (finrank E E') ↦ σ ^ i.val) :=
    bijective_pow_of_ne_one_of_prime_finrank hσ
  obtain ⟨h_inj, h_surj⟩ := h_bij
  -- the Galois group acts freely above matched places, and an orbit meets `V` at most once
  have h_unique {u : FinPlace E'} {g d : Gal(E'/E)} (hg : u.comap g ∈ V) :
      u.comap d ∈ V ↔ d = g := by
    obtain ⟨d, rfl⟩ := mul_left_surjective g d
    refine ⟨fun hd ↦ mul_eq_left.2 ?_, fun hdg ↦ by rwa [hdg]⟩
    have h_fixed : ((u.comap g : FinPlace E').comap d : FinPlace E') = u.comap g :=
      hV_inj hd hg ((below_comap _ u).trans (below_comap _ u).symm)
    -- by `IsMatched`, only `d = 1` fixes the place `u.comap g`
    exact (((h_matched _ hg).2 _ rfl).2 d).mtr h_fixed
  refine ⟨fun k hk ↦ ?_, fun P _hP_char _hP_fixed ↦ ⟨1 + idem V • (X - 1), ?_⟩⟩
  · -- twisted invariance under `B`, which is stable under `σ`
    have hσk : galoisGf σ k ∈ B := by
      intro u hu
      have hu_comap : u.comap ↑(σ ^ 1) ∈ placesAbove E' (FinPlace.below E '' V) := by
        simpa [placesAbove] using hu
      exact atPlace_iterate_galoisGf_mem_localIntGL 1 (hk _ hu_comap)
    intro δ
    show ((localLevel n A : Set (Gf E' n)).indicator 1 * F : Gf E' n → ℂ) (k⁻¹ * δ * galoisGf σ k) =
      ((localLevel n A : Set (Gf E' n)).indicator 1 * F : Gf E' n → ℂ) δ
    simp_all [IsBiInvariantAt, indicator, leftTranslation, funext_iff, mul_mem_cancel_left,
      mul_mem_cancel_right]
  have hμ_loc : ∀ w ∈ FinPlace.below E '' V, ∀ x : (LocField w)ˣ, μ (locIdele w x) = 1 := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨h_trivial, -⟩ := h_matched v hv
    exact h_trivial
  have h_one (u : FinPlace E') (hu : u.below E ∉ FinPlace.below E '' V) :
      (1 + idem V • (X - 1) : (𝔸f E')[X]).map (evalAt u) = 1 := by
    have huV : u ∉ V := fun huV ↦ hu ⟨u, huV, rfl⟩
    simp [huV]
  -- at a Galois conjugate of a place of `V` one factor of the norm is `X`, the others are `1`
  have h_dvd (u : FinPlace E') (hu : u.below E ∈ FinPlace.below E '' V) :
      P.map (evalAt u) ∣ (twistedNorm (Polynomial.map (adeleMap σ)) (finrank E E')
        (1 + idem V • (X - 1))).map (evalAt u) - X := by
    obtain ⟨v, hv, h_below⟩ := hu
    obtain ⟨i, rfl⟩ := h_surj.exists.1 (FinPlace.exists_gal_comap_eq h_below.symm)
    simp [Finset.prod_range, add_ite, h_unique hv, h_inj.eq_iff, twistedNorm_map_eq_prod,
      adeleMap_gal_pow, Polynomial.map_prod, adeleMap_apply, idem_apply]
  obtain ⟨h_root, h_at⟩ :=
    hμ.isNormRoot_of_one_side (n := n) rfl hμ_loc hV_side h_one h_dvd
  refine ⟨h_root, fun (γ a : Gf E' n) _ ha ↦ ?_⟩
  -- `a` is `γ` at `V` and `1` at `A`
  have h_off : a ∈ trivialOn n A ∧ γ⁻¹ * a ∈ trivialOn n V := by
    -- `↓` makes the membership lemmas fire first
    simp +contextual [↓mem_trivialOn, Units.ext_iff, h_at _ _ ha, ↓mem_image_of_mem,
      hA, otherConjugates]
  obtain ⟨haA_triv, haV_triv⟩ := h_off
  have haA : a ∈ localLevel n A := trivialOn_le_localLevel haA_triv
  have haV : γ⁻¹ * a ∈ localLevel n V := trivialOn_le_localLevel haV_triv
  -- write the degree as a successor, so that `twistedNorm δ` splits off its first factor `δ`
  rw [← Nat.succ_pred_prime hμ.out] at *
  refine ⟨?_, ?_⟩
  · -- first clause: `F γ = F a`, by invariance of `F` under `γ⁻¹ * a`
    obtain ⟨-, hF_right⟩ := hF _ haV
    simp +contextual [← hF_right γ, haA]
  rintro δ rfl hδ_ne
  have hδ : δ ∈ localLevel n A := by
    by_contra h_not
    simp [h_not] at hδ_ne
  -- the conjugates `σ ^ (i + 1) δ` in `twistedNorm δ` are integral at `V`, as `δ` is at `A`
  have h_rest :
      ((List.range (finrank E E').pred).map fun i ↦ (galoisGf σ)^[i + 1] δ).prod ∈
        localLevel n V := by
    refine list_prod_mem (List.forall_mem_map.2 fun i hi u hu ↦ ?_)
    refine atPlace_iterate_galoisGf_mem_localIntGL _ (hδ _ ⟨⟨u, hu, (below_comap _ u).symm⟩, ?_⟩)
    intro h_mem
    exact h_inj.ne (Fin.succ_ne_zero ⟨i, List.mem_range.1 hi⟩) ((h_unique (g := 1) hu).1 h_mem)
  -- second clause, `a⁻¹ * δ ∈ B`: at `A` both factors are integral; at `V` it is `(γ⁻¹ * a)⁻¹`
  -- divided by the product of those conjugates, as `γ` is `δ` times that product
  have h_at_V : a⁻¹ * δ ∈ localLevel n V := by
    simpa [twistedNorm, mul_div_assoc] using div_mem (inv_mem haV) h_rest
  have h_at_A : a⁻¹ * δ ∈ localLevel n A := mul_mem (inv_mem haA) hδ
  exact hB.2 ⟨h_at_V, h_at_A⟩

/-- Let `V` be a set of places of `E'` with at most one place above each place of `E`, such that the
places below `V` include no place together with its conjugate. Let `u` lie in `V` or be conjugate to
a place of `V`, with `E_w → E'_u` onto for the place `w` below `u`. Then the set
`biInvariantPairs E n V` is stable under the Hecke operators at `(w, u)`: this set consists of the
pairs `(f, φ) = (F ∘ baseChangeGf, 1_K * F)`, with `F` bi-invariant at `V` and `K` the group of
elements integral at `otherConjugates E V`, and for every such pair and every `j` the pair
`(T_{w,j} f, T_{u,j} φ)` of Hecke operators for left translation again lies in the set. -/
lemma isHeckeStableAt_biInvariantPairs {V : Set (FinPlace E')}
    (hV_inj : InjOn (FinPlace.below E) V)
    (hV_side : ∀ w ∈ FinPlace.below E '' V, star w ∉ FinPlace.below E '' V)
    (hu_conj : u ∈ V.conjClosure)
    (h_onto : Function.Surjective (locMap (algebraMap E E') (Eq.refl (u.below E)))) :
    IsHeckeStableAt (biInvariantPairs E n V) (u.below E) u := by
  rintro _ ⟨F, hF, rfl⟩ hw_split hu j
  -- an element of `localLevel V` is integral at `u`, which lies in `V` or is conjugate to it
  have h_at_u {k : Gf E' n} (hk : k ∈ localLevel n V) : k.atPlace u ∈ localIntGL n u :=
    hu_conj.elim (hk u) fun h_star ↦ atPlace_star_mem_iff.1 (hk _ h_star)
  have hF_sph : F ∈ sphericalAt leftTranslation u := by
    have hF_left (k : Gf E' n) (hk : k ∈ localLevel n V) (g : Gf E' n) : F (k⁻¹ * g) = F g := by
      obtain ⟨hF_k, -⟩ := hF k hk
      simpa [leftTranslation] using congrFun hF_k g
    simp +contextual [hF_left, mem_localLevel, mem_stdLevel_iff, leftTranslation, funext_iff]
  -- `u` is the only place above `w` in `V` or conjugate to a place of `V`
  have h_only (v : FinPlace E') (hv : v ∈ V.conjClosure) (h_below : v.below E = u.below E) :
      v = u := by
    match hv, hu_conj with
    | .inl hv, .inl huV => exact hV_inj hv huV h_below
    | .inr hv, .inr huV =>
      have h_below_star : (star v).below E = (star u).below E := by
        rw [below_star, below_star, h_below]
      exact star_injective (hV_inj hv huV h_below_star)
    | .inl hv, .inr huV =>
      have h_below_star : (star u).below E = star (v.below E) := by rw [below_star, h_below]
      exact absurd ⟨star u, huV, h_below_star⟩ (hV_side _ ⟨v, hv, rfl⟩)
    | .inr hv, .inl huV =>
      have h_below_star : (star v).below E = star (u.below E) := by rw [below_star, h_below]
      exact absurd ⟨star v, hv, h_below_star⟩ (hV_side _ ⟨u, huV, rfl⟩)
  have h_star_mem {v : FinPlace E'} (hv : v ∈ V) : star v ∈ V.conjClosure := by
    have h_star_star : star (star v) ∈ V := by rwa [star_star]
    exact .inr h_star_star
  refine ⟨heckeSplit leftTranslation hu j F, fun k hk ↦ ⟨?_, fun g ↦ ?_⟩, Prod.ext ?_ ?_⟩
  · obtain ⟨hF_left_k, -⟩ := hF k hk
    rw [← heckeSplit_comm_of_atPlace_mem hu j hF_sph (h_at_u hk), hF_left_k]
  · obtain ⟨-, hF_right_k⟩ := hF k hk
    simp [heckeSplit, heckeGL, heckeFun_eq_sum_toFinset, ← mul_assoc, hF_right_k, leftTranslation]
  · -- the other places above `w` and their conjugates lie outside `V`
    have h_other : supportedOn n (FinPlace.below E ⁻¹' {u.below E} \ {u}) ≤ trivialOn n V :=
      supportedOn_le_trivialOn fun v hv ↦
        ⟨fun ⟨h_below, h_ne⟩ ↦ h_ne (h_only v (.inl hv) h_below),
          fun ⟨h_below, h_ne⟩ ↦ h_ne (h_only (star v) (h_star_mem hv) h_below)⟩
    have h_fix (k : Gf E' n) (hk : k ∈ supportedOn n (FinPlace.below E ⁻¹' {u.below E} \ {u})) :
        leftTranslation k F = F := (hF k (trivialOn_le_localLevel (h_other hk))).left
    rw [← heckeSplit_comp_baseChangeGf hu hw_split h_onto hF_sph h_fix]
    simp [heckeSplit, heckeGL, heckeFun_eq_sum_toFinset, leftTranslation, funext_iff]
  · -- translations at `u` are trivial at the other conjugates, so they fix the indicator
    have h_away : supportedOn n {u} ≤ trivialOn n (otherConjugates E V) := by
      refine supportedOn_le_trivialOn ?_
      rintro v ⟨⟨v', hv', h_below⟩, hvV⟩
      -- `u` is the only place above `w` in `V` or conjugate to it, and `v' ∈ V` but `v ∉ V`
      have h_ne : v' ≠ v := by
        rintro rfl
        exact hvV hv'
      constructor
      · intro hv_u
        rw [mem_singleton_iff] at hv_u
        have h_below_u : v'.below E = u.below E := by rw [h_below, hv_u]
        exact h_ne ((h_only v' (.inl hv') h_below_u).trans hv_u.symm)
      · intro hv_u
        rw [mem_singleton_iff] at hv_u
        have h_below_star : (star v').below E = u.below E := by
          rw [← hv_u, below_star, below_star, h_below]
        have h_star_eq : star v' = u := h_only (star v') (h_star_mem hv') h_below_star
        exact h_ne (star_injective (h_star_eq.trans hv_u.symm))
    have h_off (g : GL n (LocField u)) : ofSplitPlace hu g ∈ localLevel n (otherConjugates E V) :=
      trivialOn_le_localLevel (h_away (ofSplitPlace_mem_supportedOn hu g))
    simp [heckeSplit, heckeGL, heckeFun_eq_sum_toFinset, Finset.mul_sum, h_off, leftTranslation,
      funext_iff,
      indicator_subgroup_mul_left]

/-- Let `E'/E` be a step for `μ` (`New.IsStep`: `E'` CM, Galois of prime degree over `E`, with
conditions on `μ`), `σ ≠ 1` in `Gal(E'/E)`, and `S` a set of split places of `E` that are matched
(`μ` trivial on `E_w^×`; places above `w` have residue degree 1 and are moved by `σ`). Then some set
of matching pairs of level `B` above `S` contains the indicator of `B` paired with its composition
with `baseChangeGf`, and is Hecke-stable at each `w ∈ S` and at some place above it. Here `B` is the
group of elements integral at the places above `S` and their conjugates. -/
lemma exists_isHeckeStableMatching {μ : (𝔸f E)ˣ →* ℂˣ} (hσ : σ ≠ 1) [hμ : IsStep E' μ]
    {S : Set (FinPlace E)} (h_split : ∀ w ∈ S, w.IsSplit)
    (h_matched : ∀ w ∈ S, IsMatched E' μ w) :
    ∃ St : Set ((Gf E n → ℂ) × (Gf E' n → ℂ)),
      IsHeckeStableMatching σ μ S (localLevel n (placesAbove E' S)) St := by
  classical
  -- Choose a set `V` with one place of `E'` above each pair `{w, star w}` with `w ∈ S`, and
  -- take the bi-invariant pairs at `V`.
  obtain ⟨V, hV, hV_inj, hV_side, hV_conj⟩ := exists_places_above_one_side (E' := E') h_split
  have h_above : placesAbove E' S = placesAbove E' (FinPlace.below E '' V) :=
    congrArg (preimage (FinPlace.below E)) hV_conj
  -- the indicator function of the level at `V` is bi-invariant at `V`
  have h_ind : IsBiInvariantAt V (indicator (localLevel n V) 1 : Gf E' n → ℂ) := by
    simp +contextual [IsBiInvariantAt, indicator, leftTranslation, funext_iff, mul_mem_cancel_left,
      mul_mem_cancel_right]
  refine ⟨biInvariantPairs E n V, ⟨indicator (localLevel n V) 1, h_ind, ?_⟩,
    fun x hx ↦ ?_, fun w hw ↦ ?_⟩
  · -- a point from `E` that is integral at `V` is integral at all conjugates
    have h_int (g : Gf E n) (hg : baseChangeGf g ∈ localLevel n V) :
        baseChangeGf g ∈ localLevel n (otherConjugates E V) := by
      rintro u ⟨⟨v, hv, h_below⟩, -⟩
      exact atPlace_baseChangeGf_mem_localIntGL h_below (hg v hv)
    rw [h_above]
    ext g
    · simp +contextual [indicator, mem_localLevel_placesAbove_image, ite_and, h_int]
    · simp [indicator, mem_localLevel_placesAbove_image, ite_and]
  · rw [IsMatchingPairAbove, h_above]
    exact isMatchingPairAbove_of_mem_biInvariantPairs hσ (fun v hv ↦ h_matched _ (hV v hv))
      hV_inj hV_side hx
  · obtain ⟨u, rfl, hu_conj⟩ : ∃ u : FinPlace E', u.below E = w ∧ u ∈ V.conjClosure := by
      obtain ⟨v, hv, hvw⟩ | ⟨v, hv, hvw⟩ := hV_conj.le (.inl hw)
      · exact ⟨v, hvw, .inl hv⟩
      · have h_below : (star v).below E = w := by rw [below_star, hvw, star_star]
        have h_star_star : star (star v) ∈ V := by rwa [star_star]
        exact ⟨star v, h_below, .inr h_star_star⟩
    obtain ⟨-, h_over⟩ := h_matched _ hw
    obtain ⟨-, h_moved⟩ := h_over u rfl
    exact ⟨u, rfl, isHeckeStableAt_biInvariantPairs hV_inj hV_side hu_conj
      (locMap_surjective_of_comap_ne h_moved)⟩

end MatchedPlacePairs

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.Defs
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weights, Hecke polynomials, eigenforms and the filter of most Frobenii

The automorphic side concerns functions `f` on the finite adelic points `New.Gf E n` of the definite
unitary group, with values in a complex vector space, under right translation `New.rightRegular`. At
a split place `w` (one with `star w ≠ w`), `GL n (E_w)` acts through `New.ofSplitPlace`, and
`q = New.FinPlace.q w` is the order of the residue field. We define weights and their jumps, Hecke
polynomials built from the eigenvalues of the Hecke operators `New.heckeSplit`, and eigenforms.

## Main definitions and results

* `New.Weight`, `New.jumps`: weights, and the multiset of integers attached to an embedding.
* `New.heckePoly`, `New.HasHeckePolyAt`: the polynomial made from the eigenvalues of the Hecke
  operators `New.heckeSplit`, and the statement that `f` is spherical at `w` with this polynomial.
* `New.IsEigenform`, `New.IsSphericalOff`: eigenforms at almost all places of prime norm, and at all
  split places outside a finite set and its conjugate.
* `New.HasHeckePolyAt.isMonicOfDegree`: the Hecke polynomial of a nonzero spherical eigenvector
  (`New.HasHeckePolyAt`) of rank `n` is monic of degree `n`.
* `New.mostFrobenii`: the filter. `New.mostFrobeniiAt` adds that the Frobenius element `frob` tends
  to `g`.
* `New.dense_of_mostFrobenii`: a property of most Frobenius elements holds on a dense set; hence the
  filters `New.mostFrobeniiAt` are not trivial.

Notions from other files:
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsPlaceOver`: The valuation subring A of Ω lies over the prime w of E: an integer of E is in
  the maximal ideal of A exactly when it lies in w.
* `New.stdLevel`: The subgroup K_0 = G_f ∩ GL_n(Ô) of the finite adelic unitary group, the
  stabiliser of the standard lattice Ô^n.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank`, `Lib.GaloisRep.LocalGlobal.LabelCompatibility` and
`Lib.ClassField.Global.Chebotarev` for sources.
-/

noncomputable section

/-!
## Weights, Hecke polynomials and eigenforms on the definite unitary group

Besides the notions of the file head, this section defines `New.HasLabel`, a condition on the action
of `GL n` of the residue field at `w`.
-/

section FormDefs

open _root_.NumberField _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Function _root_.Function

namespace New

variable {E n M : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  (f : Gf E n → M → ℂ) {w : FinPlace E} (hw : star w ≠ w)

/-- `f` is spherical off the finite set `S` of places with Hecke polynomials `P`: `f ≠ 0`, `f` is
fixed by the integral points `stdLevel E n` that are trivial at the places of `S`
(`Gf.trivialOn n S`), and `f` has Hecke polynomial `P w` (`New.HasHeckePolyAt`) at every split
place `w` with `w ∉ S` and `star w ∉ S`. -/
def IsSphericalOff (S : Finset (FinPlace E)) (f : Gf E n → M → ℂ) (P : FinPlace E → ℂ[X]) : Prop :=
  f ≠ 0 ∧
  (∀ k ∈ stdLevel E n ⊓ Gf.trivialOn n S, rightRegular ℂ (Gf E n) (M → ℂ) k f = f) ∧
  ∀ (w : FinPlace E) (hw : star w ≠ w), w ∉ S → star w ∉ S → HasHeckePolyAt f w hw (P w)

end New

end FormDefs

/-!
## Coefficients and monicity of Hecke polynomials; distinct jumps

* `New.coeff_heckePoly`: the coefficients of
  `New.heckePoly q N t = ∑ j, (-1) ^ j q ^ (j choose 2) t j X ^ (N - j)`.
-/

/-!
## The filter of most Frobenii and density by Chebotarev

A filter that expresses that a property holds for most Frobenius elements.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.QuadraticStep
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

/-- For a finite set S of finite places of the CM field E and a nonzero natural number ℓ, almost all
finite places w satisfy three conditions. Neither w nor its complex conjugate lies in S, and ℓ does
not lie in the prime ideal of w. -/
lemma eventually_notMem_star_notMem (ℓ : ℕ) [NeZero ℓ] (S : Finset (FinPlace E)) :
    ∀ᶠ w : FinPlace E in cofinite, w ∉ S ∧ star w ∉ S ∧ ↑ℓ ∉ w.asIdeal := by
  filter_upwards [S.eventually_cofinite_notMem, S.finite_toSet.star.eventually_cofinite_notMem,
    (finite_natCast_mem (K := E) ℓ).eventually_cofinite_notMem] with w h h_star h_ℓ
  exact ⟨h, by simpa using h_star, h_ℓ⟩

end SplitPlaceCount

/-!
## Existence of a quadratic step

`New.QZChar.stepField χ` is the field cut out by the character `symmetrise χ : g ↦ χ g + χ gᶜ`,
where `gᶜ` is the conjugate of `g` by complex conjugation `cmConj` on `Ω`, an algebraic closure of ℚ
into which `E` is embedded (`EmbeddedNumberField E`).
-/

section QuadraticStep

open _root_.NumberField _root_.IsDedekindDomain _root_.NumberField.HeightOneSpectrum _root_.IsDedekindDomain.HeightOneSpectrum _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.Nat _root_.Nat _root_.ZMod _root_.GRHReadable.New.decompGroup _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.Cohomology _root_.GRHReadable.New.QuadField _root_.algebraMap

/-- For `R ≠ 0` divisible by `4` and `n ≠ 0` there is `D ≡ -1 (mod R)` that is a norm `α * star α`
from `𝓞 E` and such that `-D` is a uniformiser at some place `P` prime to `n`. -/
lemma exists_norm_uniformiser (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] {R n : ℕ} (hR : R ≠ 0) (h4 : 4 ∣ R) (hn : n ≠ 0) :
    ∃ (D : ℕ) (α : 𝓞 E) (P : FinPlace E),
      R ∣ D + 1 ∧ α * star α = D ∧ ↑n ∉ P.asIdeal ∧
      P.valuation E ↑(-D : 𝓞 E) = WithZero.exp (-1) := by
  obtain ⟨i, ω, hi_sq, hi_star, hω_trace, hω_norm⟩ :=
    HasPrimitiveRoot5040.exists_mul_self_eq_neg_one_and_mul_star_eq_two (E := E)
  -- With `b` the odd part of `R`, the norm `C` of `1 + 2 * b * ω` is odd and `1` mod `b`, so it is
  -- prime to `R`; moreover it is `3` mod `4`.
  obtain ⟨j, b, hb_odd, hRb⟩ := exists_eq_two_pow_mul_odd hR
  let C : ℕ := 1 + b * (2 + 8 * b)
  have hC4 : C % 4 = 3 := by grind
  have hC : C.Coprime R := by cases j <;> simp [hRb, C, coprime_mul_iff_right, parity_simps]
  -- Dirichlet: a large prime `q` with `C * q ≡ -1 (mod R)`. Then `q ≡ 1 (mod 4)`, so `q` is a sum
  -- of two squares, the norm of some `s + t * i`.
  have : NeZero R := ⟨hR⟩
  obtain ⟨q, hq_large, hq, hq_mod⟩ : ∃ q > C * n * absNorm (differentIdeal ℤ (𝓞 E)),
      q.Prime ∧ (q : ZMod R) = (-unitOfCoprime C hC)⁻¹ :=
    forall_exists_prime_gt_and_eq_mod (-unitOfCoprime C hC)⁻¹.isUnit _
  have hD : R ∣ C * q + 1 :=
    (natCast_eq_zero_iff ..).mp (by simp [hq_mod, neg_add_eq_zero])
  have : Fact q.Prime := ⟨hq⟩
  -- `4` divides `C * q + 1` and `C ≡ 3 (mod 4)`, so `q ≡ 1 (mod 4)`.
  have hq_mod_four : q % 4 ≠ 3 := by grind [h4.trans hD, Nat.mul_mod C q 4]
  obtain ⟨s, t, hst⟩ : ∃ s t : ℕ, s ^ 2 + t ^ 2 = q := Prime.sq_add_sq hq_mod_four
  -- A place `P` over `q`; being large, `q` divides none of `C`, `n` and the norm of the different.
  obtain ⟨P, hP⟩ := FinPlace.exists_natCast_mem E q
  obtain ⟨⟨hCP, hnP⟩, h_different⟩ :
      (↑C ∉ P.asIdeal ∧ ↑n ∉ P.asIdeal) ∧ ↑(absNorm (differentIdeal ℤ (𝓞 E))) ∉ P.asIdeal := by
    simpa [hq.dvd_mul, ← P.natCast_mem_iff_dvd hP, hn, C, NeZero.ne] using
      fun h ↦ eq_zero_of_dvd_of_lt h hq_large
  refine ⟨C * q, (1 + 2 * b * ω) * (s + t * i), P, hD, ?_, hnP, ?_⟩
  · -- The norm is multiplicative: `1 + 2 * b * ω` has norm `C` and `s + t * i` has norm `q`.
    have h_star : star ((1 + 2 * (b : 𝓞 E) * ω) * (s + t * i)) =
        (1 + 2 * (b : 𝓞 E) * star ω) * (s - t * i) := by simp [hi_star, sub_eq_add_neg]
    rw [h_star]
    push_cast [C, ← hst]
    linear_combination ((s : 𝓞 E) ^ 2 - (t : 𝓞 E) ^ 2 * i * i) *
        (2 * (b : 𝓞 E) * hω_trace + 4 * (b : 𝓞 E) ^ 2 * hω_norm) -
      (1 + 2 * (b : 𝓞 E) + 8 * (b : 𝓞 E) ^ 2) * (t : 𝓞 E) ^ 2 * hi_sq
  · -- `q` is unramified at `P`, since otherwise `P` would divide the different.
    have h_unram : ↑q ∉ P.asIdeal ^ 2 :=
      fun hq2 ↦ h_different (le_of_dvd (dvd_differentIdeal_of_mem_sq hq2) (absNorm_mem _))
    have hq_val : P.intValuation q = WithZero.exp (-1) := by
      simp [hP, h_unram, intValuation_eq_exp_neg_multiplicity,
        multiplicity_eq_of_dvd_of_not_dvd (k := 1), NeZero.ne]
    refine (valuation_of_algebraMap ..).trans ?_
    simp [hCP, hq_val]

/-- Gluing at the places over `n`: let `α * star α = D` with `D ≡ -1 (mod w ^ k)` for all `w ∣ n`.
Then there is a nonzero real `t` such that at every `w ∣ n` either `α * t` is the inverse of a
square modulo `w ^ k`, or `star w = w` and `w` is prime to `2 * α * t`. -/
lemma exists_real_twist {E : Type*} [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E]
    {n k D : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) {α : 𝓞 E} (hα : α * star α = D)
    (hD : ∀ w : FinPlace E, ↑n ∈ w.asIdeal → ↑(D + 1) ∈ w.asIdeal ^ k) :
    ∃ t : 𝓞 E,
      t ≠ 0 ∧ star t = t ∧
      ∀ w : FinPlace E, ↑n ∈ w.asIdeal →
        (∃ u : 𝓞 E, 1 - α * t * u ^ 2 ∈ w.asIdeal ^ k) ∨
        star w = w ∧ α * t ∉ w.asIdeal ∧ 2 ∉ w.asIdeal := by
  obtain ⟨i, hi, -⟩ : ∃ i : 𝓞 E, i * i = -1 ∧ star i = -i :=
    HasPrimitiveRoot5040.exists_mul_self_eq_neg_one
  -- Order the places to pick one of each pair `w ≠ star w`, and choose `s ≡ α` at the larger one
  -- and `s ≡ 1` at the other places over `n`, modulo `w ^ k`.
  obtain ⟨_, -⟩ := exists_wellFoundedLT (FinPlace E)
  have : NeZero n := ⟨hn⟩
  obtain ⟨s, h_mod⟩ : ∃ s : 𝓞 E, ∀ w : FinPlace E, ↑n ∈ w.asIdeal →
      s - (if star w < w then α else 1) ∈ w.asIdeal ^ k := by
    simpa using exists_forall_sub_mem_ideal (s := (finite_natCast_mem n).toFinset) asIdeal
      (fun _ ↦ k) (by simp [prime]) (by grind [asIdeal_inj]) fun w ↦ if star w.val < w then α else 1
  have h_pow_le (w : FinPlace E) : w.asIdeal ^ k ≤ w.asIdeal := pow_le_self hk
  have h_mod_star (w : FinPlace E) (hw : ↑n ∈ w.asIdeal) :
      star s - (if w < star w then star α else 1) ∈ w.asIdeal ^ k := by
    simpa [starRingEnd_apply, apply_ite star] using le_comap_pow _ k (h_mod (star w) (by simpa))
  by_cases hs0 : s = 0
  · -- This happens only if no place divides `n`, for `s ≡ 1` at one of `w`, `star w`.
    refine ⟨1, one_ne_zero, star_one _, fun w hw ↦ absurd ?_ (one_notMem w.asIdeal)⟩
    grind [=_ Quotient.eq_zero_iff_mem, h_pow_le w (h_mod w hw), h_pow_le w (h_mod_star w hw),
      star_zero]
  refine ⟨s * star s, by simpa, by simp [mul_comm], fun w hw ↦ ?_⟩
  specialize hD w hw
  specialize h_mod w hw
  specialize h_mod_star w hw
  rcases lt_trichotomy w (star w) with hlt | heq | hgt
  · -- `s ≡ 1` and `star s ≡ star α`, so `α * t ≡ D ≡ -1 = i ^ 2`.
    refine .inl ⟨i, ?_⟩
    grind [=_ Quotient.eq_zero_iff_mem, congrArg (Ideal.Quotient.mk (w.asIdeal ^ k)) hi]
  · refine .inr ⟨heq.symm, fun h ↦ one_notMem w.asIdeal ?_, fun h_two ↦ ?_⟩
    · -- `s ≡ star s ≡ 1`, so `α * t * star α ≡ D ≡ -1` is not in `w`.
      grind [=_ Quotient.eq_zero_iff_mem, h_pow_le w hD, h_pow_le w h_mod, h_pow_le w h_mod_star]
    · exact HasPrimitiveRoot5040.isSplit_of_two_mem h_two heq.symm
  · -- `s ≡ α` and `star s ≡ 1`, so `α * t * star α ^ 2 ≡ D ^ 2 ≡ 1`.
    exact .inl ⟨star α, by grind [=_ Quotient.eq_zero_iff_mem]⟩

/-- The inertia group at a place `A` of `Ω` lies in the decomposition group at `A`. -/
lemma inertiaGroup_le_decompGroup {E : Type*} [Field E] [EmbeddedNumberField E] {A : ClosurePlace} :
    inertiaGroup Gal(Ω/E) A ≤ decompGroup Gal(Ω/E) A :=
  fun _ hg_inertia ↦ hg_inertia.left

/-- Let `i * i = -1`, let `t ≠ 0` be real, let `α * star α = D`, and let `b ^ 2 = α * t` and
`cmConj b ^ 2 = star (α * t)`. Then `y = (i / t) * b * cmConj b` is a square root of `-D`. -/
lemma sq_eq_neg_natCast_of_sq_eq_mul {E : Type} [Field E] [EmbeddedNumberField E] [IsCMField E]
    {i α t : 𝓞 E} {D : ℕ} (hi_sq : i * i = -1) (ht : t ≠ 0) (ht_real : star t = t)
    (hα : α * star α = D) {b : Ω} (hb : b ^ 2 = algebraMap E Ω ↑(α * t))
    (hb_conj : cmConj b ^ 2 = algebraMap E Ω (star ↑(α * t))) :
    (algebraMap E Ω (i / t) * b * cmConj b) ^ 2 = algebraMap E Ω (-D : 𝓞 E) := by
  simp_rw [mul_pow, hb, hb_conj, ← map_pow, ← _root_.map_mul]
  congr
  field_simp (disch := simp [ht])
  norm_cast
  grind [star_mul]

/-- Let `k` be the norm of the ideal `(4)`. No power `w ^ k` of a finite place `w` contains `4`:
else `N(w) ^ k` would divide the norm of `4`, whose absolute value is `k`, while
`N(w) ^ k ≥ 2 ^ k > k`. -/
lemma four_notMem_pow_absNorm_span_four {E : Type*} [Field E] [NumberField E] (w : FinPlace E) :
    4 ∉ w.asIdeal ^ (span {(4 : 𝓞 E)}).absNorm := by
  intro h_mem
  have h_le : w.q ^ (Algebra.norm ℤ (4 : 𝓞 E)).natAbs ≤ (Algebra.norm ℤ (4 : 𝓞 E)).natAbs := by
    simpa using Int.natAbs_le_of_dvd_ne_zero (absNorm_dvd_norm_of_mem h_mem) (by simp)
  exact not_le.mpr (Nat.lt_pow_self w.one_lt_q) h_le

/-- Let `x ≠ 0` in `𝓞 E` be a uniformiser at the place `P`, and let `y ^ 2 = x`. Then some `σ` in
the inertia group at `placeOver P` (a place of `Ω` over `P`) sends `y` to `-y`. -/
lemma exists_mem_inertiaGroup_smul_eq_neg {E : Type} [Field E] [EmbeddedNumberField E]
    [IsCMField E] {P : FinPlace E} {x : 𝓞 E} (hx_ne : (x : E) ≠ 0)
    (hP : P.valuation E ↑x = WithZero.exp (-1)) {y : Ω} (hy : y ^ 2 = algebraMap E Ω ↑x) :
    ∃ σ ∈ inertiaGroup (decompGroup Gal(Ω/E) (placeOver P)) (placeOver P), σ • y = -y := by
  -- `x` stays a uniformiser of the decomposition field, and inertia is transitive on the square
  -- roots of a uniformiser.
  obtain ⟨h_local, -, h_unif⟩ :=
    P.isPlaceOver_placeOver.isLocalGalois_and_residueCard_eq_and_isUniformiser Gal(Ω/E)
  exact h_local.exists_inertia_smul_eq_of_pow_eq
    (h_unif (π := .mk0 (x : E) hx_ne) (P.isPlaceOver_placeOver.isUniformiser_iff.mpr hP))
    two_pos hy (neg_sq y)

end QuadraticStep

end New.GaloisRep
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

/-- If `A'` has rank at most that of `A`, then `A' = U' * A * U` for some matrices `U`, `U'`. -/
lemma exists_mul_mul_eq_of_rank_le {A : Matrix N N k} {A' : Matrix n n k} (h : A'.rank ≤ A.rank) :
    ∃ (U : Matrix N n k) (U' : Matrix n N k), U' * A * U = A' := by
  -- The range of `A'` embeds by some `J` in the range of `A`. A lift of `J` through `A` gives `U`,
  -- and a left inverse of `J` gives `U'`.
  let R : Submodule k (N → k) := range A.mulVecLin
  let R' : Submodule k (n → k) := range A'.mulVecLin
  obtain ⟨J, J_inj⟩ : ∃ J : R' →ₗ[k] R, Function.Injective J := finrank_le_iff_exists_linearMap.1 h
  obtain ⟨lift, h_lift⟩ : ∃ lift : R' →ₗ[k] N → k, A.mulVecLin.rangeRestrict ∘ₗ lift = J :=
    Module.projective_lifting_property _ J A.mulVecLin.surjective_rangeRestrict
  obtain ⟨L, hL⟩ : ∃ L : (N → k) →ₗ[k] R', L ∘ₗ R.subtype ∘ₗ J = .id :=
    (R.subtype ∘ₗ J).exists_leftInverse_of_injective
      (ker_eq_bot.2 (R.injective_subtype.comp J_inj))
  have left_inv (y : R') : L (A *ᵥ lift y) = y := by
    rw [show A *ᵥ lift y = J y from congrArg Subtype.val (LinearMap.congr_fun h_lift y)]
    exact LinearMap.congr_fun hL y
  refine ⟨(lift ∘ₗ A'.mulVecLin.rangeRestrict).toMatrix', (R'.subtype ∘ₗ L).toMatrix',
    ext_iff_mulVec.2 fun x ↦ ?_⟩
  simp [← mulVec_mulVec, left_inv]

attribute [local ext] ext_linearMap

/-! ### Intertwiners between algebra maps -/

/-! ### The Wedderburn decomposition and its consequences -/

/-! ### Continuity -/

end New

end SemisimpleReps

/-!
## Twists by characters and cancellation of characters

* `New.twistByChar`, `New.IsTraceNondeg.twist`: the twist by a character, which keeps nondegeneracy.

The proof of `New.IsTraceNondeg.exists_cancel_chars` decomposes both sides at once through a product
of matrix algebras (`New.exists_wedderburn`). It then shows that the common virtual character has
multiplicities in `ℕ`.
-/

/-!
## Stable lattices for ℓ-adic representations of compact groups

* `New.Selmer.IsLatticeIn`: a representation u with values in matrices over O is conjugate to a
  given ℓ-adic representation r.

Auerbach's lemma (`New.exists_auerbach`) gives a basis in which all entries have norm at most 1.
Baire's theorem and compactness put them in one finite extension.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Characters
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.GaloisRep.PadicPlaceEmbedding end GRHReadable.New.GaloisRep.PadicPlaceEmbedding
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.IsCrystalline end GRHReadable.New.Period.IsCrystalline
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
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

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.IsCrystalline _root_.GRHReadable.New.GaloisRep.PadicPlaceEmbedding

variable {ℓ : ℕ} {E m : Type} {A : ClosurePlace} [ThePrime ℓ] [Field E] [EmbeddedNumberField E]
  [Fintype m] [DecidableEq m] {r : GalRep ℓ E m}

/-- If `P` kills `s` for `r` at `A`, so does every multiple of `P`. -/
lemma PolyKillsAt.of_dvd {s : Gal(Ω/E)} {P Q : (PadicAlgCl ℓ)[X]} (hP : PolyKillsAt r A s P)
    (h_dvd : P ∣ Q) : PolyKillsAt r A s Q := by
  obtain ⟨R, rfl⟩ := h_dvd
  refine ⟨fun hA ↦ by simp [hP.1 hA], fun {L} hs k hk ↦ ?_⟩
  obtain ⟨h_pcr, h_kill⟩ := hP.2 (hs := hs) hk
  -- `linearFrob` commutes with the coefficients, so evaluation at it is multiplicative.
  refine ⟨h_pcr, ?_⟩
  rw [eval₂_mul_noncomm _ _ fun _ ↦ commute_coeffEnd_linearFrob h_pcr hk _, h_kill, zero_mul]

end New.GaloisRep

/-! ## Local conditions of the twist of a representation by a character -/

section LocalTwist

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Period _root_.Multiset

namespace New.GaloisRep

variable {ℓ : ℕ} [ThePrime ℓ] {E m : Type} [Field E] [Algebra E Ω] [Fintype m] [DecidableEq m]
  {r r' : GalRep ℓ E m} {A : ClosurePlace} {μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ}

/-- Evaluating `Q (c X)` at an element `β` that commutes with the coefficients, mapped by `f`, is
evaluating `Q` at `f c * β`. -/
lemma eval₂_comp_C_mul_X {R S : Type*} [Semiring R] [Semiring S] {f : R →+* S} {β : S}
    (h_comm : ∀ a : R, Commute (f a) β) (Q : R[X]) (c : R) :
    (Q.comp (C c * X)).eval₂ f β = Q.eval₂ f (f c * β) := by
  let φ : R[X] →+* S := eval₂RingHom' f β h_comm
  have φ_C : φ.comp C = f := RingHom.ext fun a ↦ eval₂_C f β
  calc _ = Q.eval₂ (φ.comp C) (φ (C c * X)) := Q.hom_eval₂ C φ (C c * X)
    _ = Q.eval₂ f (f c * β) := by simp [φ_C, map_mul φ, φ]

/-- Let `A` be a place of Ω whose decomposition group maps with open image to Gal(Q̄_ℓ/Q_ℓ)
(`OverGp`), let `γ` be a ℤ_ℓ-algebra embedding of Q̄_ℓ into ℂ_ℓ, and let `r' = μ • r` pointwise. If
`u` is a Hodge–Tate jump of multiplicity one at `γ` of the character `μ` restricted to the
decomposition group of `A`, then for every integer `w` the multiplicity of the jump `w + u` of `r'`
at `γ` equals that of the jump `w` of `r`, both restricted to that decomposition group. -/
lemma jump_twist [OverGp (decompGroup Gal(Ω/E) A) ℓ] {γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]} {u : ℤ}
    (h_twist : ∀ g : Gal(Ω/E), (r' g).val = (μ g).val • (r g).val)
    (hμ : jump (decompRep ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A) γ u = 1) (w : ℤ) :
    jump (decompRep r' A) γ (w + u) = jump (decompRep r A) γ w := by
  -- Some `f ≠ 0` lies in `hodgeTateMaps` of `μ` for `u`, and a value `f x ≠ 0` in `ℂ_[ℓ]` is a
  -- period of `μ`.
  set r₁ : GalRep ℓ E (Fin 1) := (GeneralLinearGroup.scalar (Fin 1)).comp μ
  obtain ⟨f, hf, x, hx⟩ : ∃ f ∈ hodgeTateMaps (decompRep r₁ A) γ u,
      ∃ x : Fin 1 → PadicAlgCl ℓ, f x ≠ 0 := by
    -- `jump` is the rank of the space `hodgeTateMaps`, so that space has a nonzero element.
    obtain ⟨f, hf_ne, -⟩ := finrank_eq_one_iff'.1 hμ
    exact ⟨f, f.property, by simpa [Subtype.ext_iff, DFunLike.ext_iff] using hf_ne⟩
  have h_period : ∀ᶠ t : decompGroup Gal(Ω/E) A in nearOne _,
      γ (μ t.val).val * f x = (χ t ^ (-u)).val • toGp t • f x := by
    filter_upwards [hf x] with t ht
    have h_scalar : decompRep r₁ A t x = (μ t.val).val • x := by simp [r₁]
    rwa [h_scalar, map_smulₛₗ] at ht
  exact jump_twist_of_period _ hx h_period (by simp [h_twist])

variable [PadicIso ℓ]

/-- Let the character `μ` have the single jump `u τ` at each `τ`. If a relation `R` holds between
the multiplicities in `J τ` and those of the jumps of `r` (`JumpsRelAt`), then it holds between
those in `J τ` shifted by `u τ` and those of the jumps of the twist `r' = μ • r`. -/
lemma JumpsRelAt.twist {R : ℕ → ℕ → Prop} {J : (E →+* ℂ) → Multiset ℤ} {u : (E →+* ℂ) → ℤ}
    (hr : JumpsRelAt r A R J) (h_twist : ∀ g : Gal(Ω/E), (r' g).val = (μ g).val • (r g).val)
    (hμ : HasJumpsAt ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A fun τ : E →+* ℂ ↦ {u τ}) :
    JumpsRelAt r' A R fun τ : E →+* ℂ ↦ (J τ).map fun v : ℤ ↦ v + u τ := by
  -- Fix a chart `L` at `A`, an embedding `γ` given by `g ∈ Gal(ℚ̄_ℓ/ℚ_ℓ)`, and an integer `v`.
  intro L γ g hg v
  set τ : E →+* ℂ := .comp ιℓ.symm (.comp ↑g⁻¹ (L.e.comp (algebraMap E Ω)) : E →+* PadicAlgCl ℓ)
  have h_one : jump (decompRep ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A) γ (u τ) = 1 :=
    (hμ hg (u τ)).symm.trans (count_singleton_self (u τ))
  show R (((J τ).map fun v : ℤ ↦ v + u τ).count v) (jump (decompRep r' A) γ v)
  rw [← sub_add_cancel v (u τ), count_map_eq_count' _ _ (add_left_injective (u τ)),
    jump_twist h_twist h_one]
  exact hr hg (v - u τ)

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

/-!
## Local conditions for characters and for avatars with vanishing type

The local conditions `New.GaloisRep.IsFiniteTypeAt`, `New.GaloisRep.IsGoodAt`,
`New.GaloisRep.HasJumpsAt` and `New.GaloisRep.PolyKillsAt` for characters, at a valuation subring A
of Ω over a place w of E.
-/

namespace New.GaloisRep

open _root_.NumberField _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Period _root_.QuotientGroup _root_.GRHReadable.New.AlgHeckeChar

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [EmbeddedNumberField E]
  {A : ClosurePlace} {w : FinPlace E} {μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ}
  {m : Type} [Fintype m] [DecidableEq m]

/-- The condition `JumpsRelAt r A R J` (the relation `R` holds between the multiplicities in `J` and
those of the Hodge–Tate jumps of `r` at A) at a place A over w depends only on the values of J at
the embeddings τ that induce w. -/
lemma JumpsRelAt.congr {r : GalRep ℓ E m} {R : ℕ → ℕ → Prop} {J J' : (E →+* ℂ) → Multiset ℤ}
    (hA : IsPlaceOver A w) (h : JumpsRelAt r A R J)
    (hJ : ∀ τ : E →+* ℂ, inducedPrime τ = w → J τ = J' τ) : JumpsRelAt r A R J' := by
  intro L γ g hg
  -- The chart `L.e` induces `A` and `g⁻¹` keeps norms, so `g⁻¹ ∘ L.e` induces `w` on `E`.
  have hw : w = placeOfEmb (L.e.comp (algebraMap E Ω)) :=
    hA.unique (by simpa [L.inducesPlace.1.1] using isPlaceOver_placeOfEmb L.e)
  let τ : E →+* ℂ := .comp ιℓ.symm (.comp ↑g⁻¹ (L.e.comp (algebraMap E Ω)) : E →+* PadicAlgCl ℓ)
  have hτ : inducedPrime τ = w := by
    ext x
    simpa [τ, hw] using congrArg (· < 1)
      (norm_smul_Cp g⁻¹ (L.e (algebraMap E Ω (algebraMap (𝓞 E) E x)) : ℂ_[ℓ]))
  rw [← hJ τ hτ]
  exact h hg

/-! ### Avatars of algebraic Hecke characters -/

end New.GaloisRep
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Limit.CrystallineLimit
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

/-- For finite families `b k` in a module with topological basis `c` there are increasing finite
sets `S k` of indices that give every `b k i` modulo `I ^ k`; the other coordinates of `b k i` lie
in `I ^ k`. -/
lemma exists_monotone_coord_support {Λ A : Type} [CommRing Λ] [AddCommGroup A] [Module Λ A]
    {I : Ideal Λ} (c : AdicBasis I A) {n : ℕ → ℕ} (b : ∀ k : ℕ, Fin (n k) → A) :
    ∃ S : ℕ → Finset c.Index, Monotone S ∧
      (∀ (k : ℕ) (i : Fin (n k)),
        b k i - ∑ s ∈ S k, c.coord s (b k i) • c.b s ∈ I ^ k • (⊤ : Submodule Λ A)) ∧
      ∀ (k : ℕ) (i : Fin (n k)) (s : c.Index), s ∉ S k → c.coord s (b k i) ∈ I ^ k := by
  classical
  -- For each `k`, every large enough finite set of indices approximates all `b k i`; the partial
  -- unions of such sets are increasing.
  choose S hS using fun k : ℕ ↦ show ∃ S₀ : Finset c.Index, ∀ S' ⊇ S₀, ∀ i : Fin (n k),
      b k i - ∑ s ∈ S', c.coord s (b k i) • c.b s ∈ I ^ k • (⊤ : Submodule Λ A) from
    (Filter.eventually_all.mpr fun i ↦ c.eventually_sub_sum_mem (b k i) k).exists_forall_of_atTop
  refine ⟨partialSups S, (partialSups S).mono, fun k ↦ hS k _ (le_partialSups S k), ?_⟩
  -- The coordinate `s ∉ S k` of the approximating sum is `0`, so that of `b k i` lies in `I ^ k`.
  intro k i s hs
  have h_approx : b k i - Finsupp.linearCombination Λ c.b (∑ s' ∈ partialSups S k,
      Finsupp.single s' (c.coord s' (b k i))) ∈ I ^ k • (⊤ : Submodule Λ A) := by
    simpa using hS k _ (le_partialSups S k) i
  simpa [Finsupp.single_apply, hs] using c.coord_sub_mem_pow h_approx s

end New.Period

end CrystallineLimit
end GRHReadable
end


