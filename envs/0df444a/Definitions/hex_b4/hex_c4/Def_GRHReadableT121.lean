-- Prove2me | Definitions.hex_b4.hex_c4.Def_GRHReadableT121
-- name    : GRHReadableT121
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:38:55.804697+00:00
-- url     : https://prove2.me/theorems/b4c4a516-85b3-5ff0-9d3f-4db5ac6546e1
-- title:
--   Definitions bundle GRHReadableT121 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 36 declarations of that development: 1 definition, 1 inductive type or structure, 4 instances and 30 theorems. The definitions and types are `GRHReadable.New.ThetaObject.TorusModel.IsIsogenyOfMatrix`, `GRHReadable.New.Variety.ThetaNull.HasPeakCharts`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Shimura.Deformation.TangentBound`, `Lib.Shimura.IntegralModel.BallImmersion`, `Lib.Shimura.IntegralModel.UniversalFamily`, `Lib.Shimura.ThetaModuli.UniversalFamily`, `Lib.Shimura.Uniformisation.BallModel`, `Lib.Shimura.Uniformisation.TorusModel`.
--
--   **Imports.** It imports the bundles `GRHReadableT092`, `GRHReadableT100`, `GRHReadableT102`, `GRHReadableT103` and `GRHReadableT104` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT142` and `GRHReadableT143`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_32.hex_2a.Def_GRHReadableT092
import Definitions.hex_ca.hex_b9.Def_GRHReadableT100
import Definitions.hex_64.hex_d1.Def_GRHReadableT102
import Definitions.hex_ee.hex_c0.Def_GRHReadableT103
import Definitions.hex_4f.hex_36.Def_GRHReadableT104

section
-- module Solutions.GRHReadable.Lib.Shimura.Deformation.TangentBound
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.IsGroupBaseChange end GRHReadable.New.IsGroupBaseChange
namespace GRHReadable.New.ThetaObject end GRHReadable.New.ThetaObject
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Drinfeld lifting over k[ε] and a bound on the tangent space of the moduli scheme

In the first two sections, `x` and `x'` are first-order deformations over `k[ε]` of one object `x₀`
over a field `k`, in a family `New.ThetaFamily` of abelian schemes. In the third section, `x` is a
first-order deformation of `x₀` over `k ⊕ M*`. `New.Variety.sqZeroReduction k k` is
`Spec k ⟶ Spec k[ε]`, and `New.ThetaObject.IsPullbackAlong b x₀ x` exhibits `x₀` as the pull-back of
`x` along `b`. In the second section, `k` is algebraically closed of prime characteristic. There,
`f : x.groupScheme ⟶ x'.groupScheme` is a homomorphism that reduces to multiplication by `a` on
`x₀.groupScheme`. If `a ≠ 0`, a homomorphism `F` that reduces to `c * a` and kills the kernel of `f`
yields a homomorphism out of `x'.groupScheme` that reduces to `c`. These tools give the tangent
bound for deformations without constant directions.

## Main definitions and results

* `New.Variety.AgreeModEps`: points of `x.groupScheme` and `x'.groupScheme` with the same reduction
  modulo `ε`. The points that agree with `0` are those that vanish modulo `ε`.
  `New.Variety.AgreeModEps.ringChar_smul_and_smul_eq_zero` gives elements that kill them.
* `New.Variety.drinfeld_lift`: if `c` kills the points of `x'.groupScheme` that vanish modulo `ε`,
  then multiplication by `c` on `x₀.groupScheme` lifts to a homomorphism
  `x.groupScheme ⟶ x'.groupScheme`.
* `New.Variety.isLinear_and_pairing_eq_of_reduction`: such an `f` is linear, and `a` kills its
  kernel modulo `ε`. The lemma also describes its effect on the pairing.
* `New.Variety.finrank_tangent_le_card_index_sub_one`: under the hypotheses stated in its docstring,
  if a first-order deformation `x` over `k ⊕ M*` of `x₀` has no constant direction in `M`, then
  `finrank k M ≤ Fintype.card D.Index - 1`.

Notions from other files:
* `New.ThetaObject`: An object of the family X over a scheme T: a morphism from T to the base of X.
* `New.ThetaObject.groupScheme`: The group scheme with O_E-action of an object x over S: the
  pull-back of the abelian scheme of the family along x : S → base.
* `New.Pic.pairing`: For c in Pic A and T-points x, y of A, the class ⟨x,
  y⟩ = (x + y)^*c − x^*c − y^*c + 0^*c in Pic T (`New.Pic.atPoint` is x ↦ x^*c).
* `New.IsGroupBaseChange.pointEquiv`: For an O-compatible base change p : A' → A and an S'-scheme T,
  the O-linear bijection x ↦ p∘x from T-points of A' over S' to T-points of A over S.

## Relation to the literature

Known result: Deformations of the PEL object have at most n - 1 parameters, where n is the size of
the index set `D.Index`. Only the upper bound for first-order deformations is proved here, at every
good place, working on the finite group scheme of w-torsion with Drinfeld's lifting lemma and
without p-divisible groups or crystals. Source: N. Katz, Serre–Tate local moduli, LNM 868 (1981), §1
(Drinfeld's lemma); J. Lubin, J. Tate, Formal moduli for one-parameter formal Lie groups, Bull. SMF
94 (1966); M. Harris, R. Taylor, The Geometry and Cohomology of Some Simple Shimura Varieties
(2001), III.4.1.
-/

noncomputable section

namespace New.Variety

/-! ## Drinfeld's lifting lemma for homomorphisms of deformations over k[ε] -/

/-! ## Homomorphisms of deformations that reduce to multiplication by `a` -/

section LiftedIsogenies

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Over _root_.AlgebraicGeometry _root_.NumberField _root_.CategoryTheory.Category _root_.GRHReadable.New.ThetaObject _root_.CategoryTheory.Obj _root_.AlgebraicGeometry.Spec _root_.DualNumber _root_.GRHReadable.New.IsGroupBaseChange _root_.Algebra _root_.CategoryTheory.Algebra _root_.CategoryTheory.MorphismProperty _root_.IsArtinianRing _root_.AlgebraicGeometry.IsClosedImmersion

variable {E k : Type} [Field E] [CMBase E]
  {D : PEL E} [Field k] [IsAlgClosed k]
  {Z : Scheme} {σ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {Y : ThetaFamily D Z σ}
  {x₀ : ThetaObject Y (Spec (CommRingCat.of k))}
  {x x' : ThetaObject Y (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
  {hq : IsPullbackAlong (sqZeroReduction k k) x₀ x}
  {hq' : IsPullbackAlong (sqZeroReduction k k) x₀ x'}
  (f : x.groupScheme ⟶ x'.groupScheme) [IsAdditive f] {a : 𝓞 E}
  (hf : hq.schemeMap ≫ f = a • hq'.schemeMap) [Fact (ringChar k).Prime]

/-- The dual numbers `k[ε] = k × k` are a finite `k`-module. -/
instance instFiniteDualNumber_solutions : Module.Finite k k[ε] := .prod

end LiftedIsogenies

end New.Variety

/-!
## The tangent bound for deformations with no constant direction

An object `x` has the abelian scheme `x.groupScheme` and the ring map `x.baseHom` from `𝓞 E`.

Idea: lift the `𝔭`-torsion points of `x₀.groupScheme` (`𝔭 = ker x₀.baseHom`) with values in a local
`k`-algebra `C` to points of `x.groupScheme` over `C ⊕ Hom(M, C)`, multiply by an element of `𝔭` and
take logarithms. These maps bound the dimension, and a direction that they all kill is constant.
-/

namespace New.Variety.TangentBound

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.TrivSqZeroExt _root_.GRHReadable.New.ThetaObject _root_.CategoryTheory.Obj _root_.GRHReadable.New.IsGroupBaseChange _root_.CommRingCat _root_.DualNumber _root_.Module _root_.Dual _root_.Module.Dual _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.Over _root_.CategoryTheory.Over.OverMorphism _root_.GRHReadable.RingHom _root_.RingHom _root_.Algebra _root_.CategoryTheory.Algebra

variable {E k M : Type} [Field E] [CMBase E] {D : PEL E} [Field k] {Z : Scheme}
  {σ : Z ⟶ Spec (of (NumberField.RingOfIntegers E))} [AddCommGroup M] [Module k M]
  {X : ThetaFamily D Z σ} {x₀ : ThetaObject X (Spec (of k))}
  {x : ThetaObject X (Spec (of (TrivSqZeroExt k (M →ₗ[k] k))))}
  (hp : IsPullbackAlong (sqZeroReduction k (M →ₗ[k] k)) x₀ x) ⦃C : Type⦄ {C' : Type _} [CommRing C]
  [Algebra k C] [CommRing C'] [Algebra k C'] (φ : C →ₐ[k] C')

instance instCommRingTrivSqZeroExtLinearMapId_solutions : CommRing (TrivSqZeroExt C (M →ₗ[k] C)) := inferInstance

/-- `k ⊕ M*` is a local ring: an element is a unit exactly when its first component is not zero. -/
instance instIsLocalRingTrivSqZeroExtLinearMapId_solutions : IsLocalRing (TrivSqZeroExt k (M →ₗ[k] k)) :=
  .of_nonunits_add fun a b _ _ ↦ by simp_all [isUnit_iff_isUnit_fst]

/-! ### The rings `C ⊕ Hom(M, C)` and lifts of points -/

/-! ### The bound -/

end New.Variety.TangentBound

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.BallModel
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instGermClassAnalyticAtComplex _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Period signatures, analytic families of theta tori and the ball chart of moduli points

Φ v denotes the embedding E → ℂ that the CM type chooses at the infinite place v, and v₀ is the base
infinite place fixed by `New.CMBase`. Theta tori that vary analytically with a parameter b in a
domain of ℂⁿ⁻¹, all uniformised by one fixed space V, form analytic families. Near each b₀, their
theta coordinates become analytic after a common factor c(b) ≠ 0. For a fixed frame, the positive
lines form a ball, and the moduli points with this frame are the points of a single analytic family
over that ball.

## Main definitions and results

* `New.ThetaTori.PeriodMap.isSignedFrameFor`: the sign condition on the matrix of a polarised period
  map.
* `New.Variety.AnalyticFamily`: a family of theta tori, with periods Q_b analytic in b and with
  B(Q_b ·, ·) independent of b.
* `New.Variety.AnalyticFamily.exists_analytic_thetaCoord`: near b₀, after a common factor c(b) ≠ 0,
  the theta coordinates are analytic in (b, z).
* `New.Variety.positiveBall`, `New.Variety.exists_ball_chart`: the positive lines, in coordinates
  ℂ × ℂ^(n−1); the set is star-convex, hence connected.
* `New.Variety.ballPeriod`: an explicit period map (E ⊗ ℝ)ⁿ → `New.Variety.BallFibre`, affine in the
  point.
* `New.Variety.exists_analyticFamily_positiveBall`: the ball carries an analytic family
  `New.Variety.AnalyticFamily` with these periods and the reflections `New.Variety.formReflection`.
* `New.Variety.IsBallFamily`, `New.Variety.exists_isBallFamily`: the points with the frame of a
  given point o are the points `New.Variety.AnalyticFamily.ballPoint` of one analytic family. An
  isomorphism z in GL_n(E) from a translate o·(g, α) to o acts on the parameters near 0 by a linear
  map K, and its local term, a complex polynomial p (`New.Variety.localTerm`), satisfies
  p(t) = p(0)·det(1 − tK) for all t in ℂ.

Notions from other files:
* `New.Variety.IsSignedFrameFor` g ℓ β: the adelic matrix `g` is a frame for the matrix `β` over E,
  the matrix `β.map (Φ w)` is positive definite for every infinite place `w ≠ v₀`, and
  `β.map (Φ v₀) * ℓ` is positive definite.
* `New.Variety.IsPeriodMap` ℓ Q: Q carries iℓ at v₀ and i at the other places to multiplication by
  i.
* `New.Variety.BallBase`: The complex vector space ℂ^(n−1), which contains the parameter domains of
  the families of periods.
* `New.Variety.RealVectors`: The space (E ⊗ ℝ)ⁿ, written as n-tuples of elements of the product of
  copies of ℂ over the infinite places of E.
* `New.Variety.BallFibre`: The complex space (ℂ × ℂ^(n−1)) × ∏_{v ≠ v₀} ℂⁿ, the common target of the
  period maps of a family.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

noncomputable section

/-!
## The signature of the hermitian matrix of a polarised period map

The matrix `β` over `E` of a polarised period map (`New.ThetaTori.PeriodMap`) for the frame `g` and
the complex matrix `ℓ` satisfies the sign condition `New.Variety.IsSignedFrameFor g ℓ`.
-/

/-!
## Analytic families of theta tori and analytic theta coordinates

A theta torus (`New.ThetaTori.ThetaTorus`) has a period map Q onto V, a form B and lattices
`New.ThetaTori.PeriodMap.latticeOver` S. Its theta functions for the lattice over S = `D.lagrangian`
are the multiples of one function, chosen for each b with no regularity in b, and
`New.ThetaTori.PeriodMap.thetaCoord` lists its normalised translates by t ∈ T. The factor c(b)
replaces the chosen function by a Poincaré series (`New.IsAppellHumbert.poincareSeries`), which does
depend analytically on b.
-/

/-!
## The ball chart of moduli points with a given frame

A point `New.Variety.ModuliPoint` is a triple (x, ℓ, P): an adelic frame x, a line in ℂⁿ, recorded
as the reflection ℓ that fixes it, and vectors P_i in (E ⊗ ℝ)ⁿ. For fixed x the frame determines a
form β, and the lines that occur are those positive for H = Φ_{v₀}(β); they form a ball in ℂ^(n−1).
-/

section BallModel

open _root_.Topology _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.ComplexOrder _root_.Complex _root_.LinearMap _root_.Real _root_.Fintype _root_.GRHReadable.Finset _root_.Finset

namespace New.Variety

variable {E : Type} {n : Type} [Field E] [Ψ : CMBase E] [Fintype.{0} n]
  {D : PEL E} (e : (n → ℂ) ≃L[ℂ] ℂ × BallBase n) {H : Matrix n n ℂ}

/-- If H is Hermitian, J is a reflection (J = u wᵀ − 1 for vectors u, w with w ⬝ᵥ u = 2) and HJ is
positive definite, then J is the reflection for the form H in a vector u with uᴴHu > 0. -/
lemma exists_eq_formReflection [DecidableEq n]
    (hH : H.IsHermitian) {J : Matrix n n ℂ} (hHJ : (H * J).PosDef)
    (hJ : IsReflection J) : ∃ u : n → ℂ, 0 < star u ⬝ᵥ H *ᵥ u ∧ J = formReflection H u := by
  -- Put `H(a, b) = star a ⬝ᵥ H *ᵥ b` and write `J = u wᵀ - 1` with `w ⬝ᵥ u = 2`, so that
  -- `J u = u`. Positivity of `H * J` at `u` gives `H(u, u) > 0`, and its symmetry determines
  -- `w`: `w ⬝ᵥ x = 2 H(u, x) / H(u, u)`.
  obtain ⟨u, w, hwu, rfl⟩ := hJ
  have h_fix : (vecMulVec u w - 1) *ᵥ u = u := by simp [hwu, two_smul, sub_mulVec, vecMulVec_mulVec]
  have h_u_ne : u ≠ 0 := by aesop
  have h_pos : 0 < star u ⬝ᵥ H *ᵥ u := by
    simpa only [← mulVec_mulVec, h_fix] using hHJ.dotProduct_mulVec_pos h_u_ne
  -- As `H` and `H * J` are Hermitian, `H(u, x) = H(u, J x) = (w ⬝ᵥ x) H(u, u) - H(u, x)`.
  have h_symm (x : n → ℂ) : star u ⬝ᵥ H *ᵥ x = w ⬝ᵥ x * star u ⬝ᵥ H *ᵥ u - star u ⬝ᵥ H *ᵥ x := by
    simpa [h_fix, star_dotProduct_mulVec_comm hH, ← mulVec_mulVec, sub_mulVec, vecMulVec_mulVec,
      mulVec_sub,
      mulVec_smul] using star_dotProduct_mulVec_comm hHJ.1 x u
  have h_w : w = (2 / star u ⬝ᵥ H *ᵥ u) • star u ᵥ* H := dotProduct_eq _ _ fun x ↦ by
    grind [smul_dotProduct, dotProduct_mulVec, smul_eq_mul]
  exact ⟨u, h_pos, by rw [h_w]⟩

/-- Write `H(a, c) = star a ⬝ᵥ H *ᵥ c`. Let `H` be Hermitian, negative definite on the
hyperplane `(e (star y)).1 = 0` and positive at `star x`, `x = e.symm (1, b)`. Then
`re H(y, y) < 2 re (s * H(star x, y))` for `y ≠ 0`, where `s = (e (star y)).1`. -/
lemma re_form_lt_of_mem_positiveBall (hH : H.IsHermitian)
    (hneg : ∀ y ≠ (0 : n → ℂ), (e (star y)).1 = 0 → star y ⬝ᵥ H *ᵥ y < 0) {b : BallBase n}
    (hb : b ∈ positiveBall e H) {y : n → ℂ} (hy : y ≠ 0) :
    (star y ⬝ᵥ H *ᵥ y).re < 2 * ((e (star y)).1 * (e.symm (1, b) ⬝ᵥ H *ᵥ y)).re := by
  set s : ℂ := (e (star y)).1 with hs
  set x : n → ℂ := e.symm (1, b) with hx
  -- The vector `y' = y - star (s • x)` lies in the hyperplane, so `re H(y', y') < 0` if `y' ≠ 0`;
  -- if `y' = 0` then `s ≠ 0`, and the right side below is positive.
  let y' : n → ℂ := y - star (s • x)
  have y'_lt : (star y' ⬝ᵥ H *ᵥ y').re < normSq s * (x ⬝ᵥ H *ᵥ star x).re := by
    by_cases h : y' = 0
    · have h_s_ne : s ≠ 0 := fun hs₀ ↦ hy (by simpa [y', hs₀] using h)
      simpa [h] using mul_pos (normSq_pos.mpr h_s_ne) hb
    · have h_neg : star y' ⬝ᵥ H *ᵥ y' < 0 := hneg y' h (by simp [y', hx, ← hs])
      exact (Complex.lt_def.1 h_neg).left.trans_le (mul_nonneg s.normSq_nonneg hb.le)
  have h_expand :
      (star y' ⬝ᵥ H *ᵥ y').re =
        (star y ⬝ᵥ H *ᵥ y).re - 2 * (s * (x ⬝ᵥ H *ᵥ y)).re + normSq s * (x ⬝ᵥ H *ᵥ star x).re := by
    simp [y', normSq, ← star_dotProduct_mulVec_comm hH (star x), mulVec_sub, mulVec_smul]
    ring
  linarith

/-- Riemann relations along the periods. Assume `IsSignedFrameFor g ℓ β`: `g` is a frame for `β`,
`β` is positive definite at every place `w ≠ v₀`, and `Φ v₀ β * ℓ` is positive definite. Let
H = Φ_{v₀}(β) be negative definite on the y ≠ 0 with `(e (star y)).1 = 0`. Write
P_b = `ballPeriod E e H (1, b)` for the period map at b ∈ ℂ^(n−1). Then some A(w, p), ℝ-linear in
w ∈ (E ⊗ ℝ)ⁿ and ℂ-linear in p ∈ `BallFibre E D.Index`, has: (a) Re A(w, P_b w) > 0 for b in
`positiveBall e H`, w ≠ 0; (b) A(y, P_b z) − A(z, P_b y) = 2πi · `polarisationForm D β` y z, which
equals 2πi ∑_v 2 Re(Φ_v(ξ) z̄_vᵀ Φ_v(β) y_v), for all b; (c) A(c y, P_b z) = A(y, P_b (c̄ z)) for c
in E acting through the CM embedding. -/
lemma exists_form_along_ballPeriod (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index)
    {H : Matrix D.Index D.Index ℂ}
    (hneg : ∀ y ≠ (0 : D.Index → ℂ), (e (star y)).1 = 0 → star y ⬝ᵥ H *ᵥ y < 0)
    {ℓ : Matrix D.Index D.Index ℂ} {g : GL D.Index (𝔸f E)} {β : Matrix D.Index D.Index E}
    (hβ : IsSignedFrameFor g ℓ β) (hH : β.map (Φ v₀) = H) :
    ∃ A : RealVectors E D.Index →L[ℝ] BallFibre E D.Index →L[ℂ] ℂ,
      (∀ b ∈ positiveBall e H, ∀ w ≠ (0 : RealVectors E D.Index),
        0 < (A w (ballPeriod E e H (1, b) w)).re) ∧
      (∀ (b : BallBase D.Index) (y z : RealVectors E D.Index),
        A y (ballPeriod E e H (1, b) z) - A z (ballPeriod E e H (1, b) y) =
          2 * π * Complex.I * polarisationForm D β y z) ∧
      ∀ (b : BallBase D.Index) (c : E) (y z : RealVectors E D.Index),
        A (cmEmbedding c • y) (ballPeriod E e H (1, b) z) =
          A y (ballPeriod E e H (1, b) (cmEmbedding (star c) • z)) := by
  -- Take `A = ∑ v, f v` with `f = ballFormAt e H β`. At `v ≠ v₀` the term `f v` is a positive
  -- multiple of the Hermitian form of `β`; at `v₀` it is chosen so that `f_P` below holds.
  let f (v : NumberField.InfinitePlace E) :
      RealVectors E D.Index →ₗ[ℝ] BallFibre E D.Index →ₗ[ℂ] ℂ :=
    ballFormAt e H β v
  let A : RealVectors E D.Index →L[ℝ] BallFibre E D.Index →L[ℂ] ℂ :=
    (restrictScalars ℝ toContinuousLinearMap.toLinearMap ∘ₗ ∑ v, f v).toContinuousLinearMap
  have h_A (y : RealVectors E D.Index) (p : BallFibre E D.Index) : A y p = ∑ v, f v y p := by
    simp [A]
  let P (b : BallBase D.Index) : RealVectors E D.Index →ₗ[ℝ] BallFibre E D.Index :=
    ballPeriod E e H (1, b)
  have f_P (b : BallBase D.Index) (v : NumberField.InfinitePlace E) (y z : RealVectors E D.Index) :
      f v y (P b z) = 2 * π * (Φ v D.ξ).im *
      if v = v₀ then
        (e (star (y · v))).1 * (e.symm (1, b) ⬝ᵥ H *ᵥ (z · v)) +
          (e (star (z · v))).1 * (e.symm (1, b) ⬝ᵥ H *ᵥ (y · v)) - star (z · v) ⬝ᵥ H *ᵥ (y · v)
      else star (y · v) ⬝ᵥ β.map (Φ v) *ᵥ (z · v) :=
    ballFormAt_ballPeriod e H β b v y z
  obtain ⟨h_frame, h_posDef⟩ : IsFrameFor β g ∧
      ∀ v : NumberField.InfinitePlace E, (β.map (Φ v) * if v = v₀ then ℓ else 1).PosDef := hβ
  have h_herm_H : H.IsHermitian := by
    rw [← hH]
    exact h_frame.isHermitian_map
  refine ⟨A, fun b hb w hw ↦ ?_, fun b y z ↦ ?_, fun b c y z ↦ ?_⟩
  · -- The real part of the term at `v` is positive if `w` does not vanish at `v`, and the term is
    -- zero otherwise.
    have term_pos (v : NumberField.InfinitePlace E) (hv : (w · v) ≠ 0) :
        0 < (f v w (P b w)).re := by
      by_cases h : v = v₀
      · subst h
        simpa [f_P, pi_pos, two_mul, PEL.xi_im_pos_and_re_eq_zero] using
          re_form_lt_of_mem_positiveBall e h_herm_H hneg hb hv
      · simpa [f_P, h, pi_pos, PEL.xi_im_pos_and_re_eq_zero] using
          (h_posDef v).re_dotProduct_pos hv
    have term_nonneg (v : NumberField.InfinitePlace E) : 0 ≤ (f v w (P b w)).re := by
      by_cases hv : (w · v) = 0
      · simp [f, ballFormAt, hv]
      · exact (term_pos v hv).le
    -- `w ≠ 0` does not vanish at some place, where its term is positive.
    obtain ⟨v, hv⟩ : ∃ v : NumberField.InfinitePlace E, (w · v) ≠ 0 :=
      Function.ne_iff.1 (mt transpose_eq_zero.1 hw)
    rw [h_A, Complex.re_sum]
    exact sum_pos' (fun u _ ↦ term_nonneg u) ⟨v, mem_univ v, term_pos v hv⟩
  · -- Place by place: the terms with `e.symm (1, b)` are symmetric in `y`, `z` and cancel;
    -- `star a - a` is left, for `a` the Hermitian form at `v`, and `Φ v D.ξ` is purely imaginary.
    have term (v : NumberField.InfinitePlace E) :
        f v y (P b z) - f v z (P b y) = 2 * π * Complex.I *
          (2 * (Φ v D.ξ * star (z · v) ⬝ᵥ β.map (Φ v) *ᵥ (y · v)).re : ℝ) := by
      set a : ℂ := star (z · v) ⬝ᵥ β.map (Φ v) *ᵥ (y · v) with ha
      have diff : f v y (P b z) - f v z (P b y) = 2 * π * (Φ v D.ξ).im * (star a - a) := by
        rw [f_P, f_P, ha, star_dotProduct_mulVec_comm h_frame.isHermitian_map]
        split_ifs with h
        · rw [h, hH]
          ring
        · ring
      simp [diff, Complex.ext_iff, PEL.xi_im_pos_and_re_eq_zero]
      ring
    rw [h_A, h_A, ← sum_sub_distrib, sum_congr rfl fun v _ ↦ term v]
    simp [polarisationForm, mul_sum]
  · -- Each term of `f_P` is linear in one of `y`, `z` and antilinear in the other.
    rw [h_A, h_A]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [f_P, f_P]
    by_cases h_v : v = v₀ <;> simp [h_v, -smul_eq_mul, ← Pi.smul_def, mulVec_smul]

/-- Let x = e⁻¹(1, b) have xᵀHx̄ ≠ 0, and let the real isomorphism `Q` agree with
`New.Variety.ballPeriod` at (1, b). Then `Q` is a period map (`New.Variety.IsPeriodMap`) for the
reflection `New.Variety.formReflection` for H in x̄. -/
lemma isPeriodMap_formReflection_of_apply_eq_ballPeriod
    (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index) {H : Matrix D.Index D.Index ℂ}
    {b : BallBase D.Index} (hx : e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b)) ≠ 0)
    {Q : RealVectors E D.Index ≃L[ℝ] BallFibre E D.Index}
    (hQ : ∀ w : RealVectors E D.Index, Q w = ballPeriod E e H (1, b) w) :
    IsPeriodMap (formReflection H (star (e.symm (1, b)))) Q := by
  simp_all [IsPeriodMap, funext_iff, -smul_eq_mul, -Prod.smul_mk, -Pi.star_apply, ← Pi.sub_def,
    sub_mulVec, mulVec_smul, smul_mulVec, ← Pi.smul_def, Prod.ext_iff, vecMulVec_mulVec,
    ← dotProduct_mulVec, smul_smul, mulVec_sub]
  grind [smul_eq_mul]

open _root_.GRHReadable.New.ThetaTori in
/-- Let `positiveBall e H` (the b with x = e⁻¹(1, b) satisfying Re ∑ x_i H_ij x̄_j > 0) be
connected. Let H = β.map (Φ v₀) be negative on the y ≠ 0 with (e ȳ).1 = 0, and let g be a frame for
β with β.map (Φ w) positive definite for every infinite place w ≠ v₀ and H * ℓ positive definite
(`IsSignedFrameFor g ℓ β`). Then some analytic family has domain `positiveBall e H` and frame g, and
at each b its reflection is `formReflection H u` for u = conj e⁻¹(1, b), and the period map of its
torus is `ballPeriod E e H (1, b)`: ℂ-linear in q, ℝ-linear in w, with value ((e⁻¹q)ᵀHw₀,
q₁y₂ − y₁q', (q₁w_v)_{v≠v₀}), where (y₁, y₂) = e(w̄₀). -/
lemma exists_analyticFamily_positiveBall (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index)
    {H : Matrix D.Index D.Index ℂ} (hS : IsConnected (positiveBall e H))
    (hneg : ∀ y ≠ (0 : D.Index → ℂ), (e (star y)).fst = 0 → star y ⬝ᵥ H *ᵥ y < 0)
    {ℓ : Matrix D.Index D.Index ℂ} {g : GL D.Index (𝔸f E)} {β : Matrix D.Index D.Index E}
    (hβ : IsSignedFrameFor g ℓ β) (hH : β.map (Φ v₀) = H) :
    ∃ f : AnalyticFamily D,
      f.domain.carrier = positiveBall e H ∧
      f.frame = g ∧
      ∀ b ∈ f.domain,
        f.reflection b = formReflection H (star (e.symm (1, b))) ∧
        ⇑(f.torus b).realEquiv = ⇑(ballPeriod E e H (1, b)) := by
  -- The polarisation at `b` is the form `A` of `exists_form_along_ballPeriod`, read through the
  -- periods.
  obtain ⟨A, A_pos, A_alt, A_adj⟩ := exists_form_along_ballPeriod (D := D) e hneg hβ hH
  have ball_open : IsOpen (positiveBall e H) := isOpen_lt (by fun_prop) (by fun_prop)
  -- `r` is a retraction onto the ball, to have periods `P b` for all `b`.
  obtain ⟨r, hr, hr_eq⟩ := hS.nonempty.exists_retraction
  let x (b : BallBase D.Index) : D.Index → ℂ := e.symm (1, r b)
  have x_ne (b : BallBase D.Index) : x b ⬝ᵥ H *ᵥ star (x b) ≠ 0 := ne_zero_of_re_pos (hr b)
  let P (b : BallBase D.Index) : RealVectors E D.Index →ₗ[ℝ] BallFibre E D.Index :=
    ballPeriod E e H (1, r b)
  have hP_pos (b : BallBase D.Index) : ∀ w ≠ 0, 0 < (A w (P b w)).re := A_pos _ (hr b)
  -- By positivity of `A` the map `P b` is injective, so it is an isomorphism by dimension.
  have P_inj (b : BallBase D.Index) : Function.Injective (P b) := injective_of_re_pos (hP_pos b)
  let Q (b : BallBase D.Index) : RealVectors E D.Index ≃L[ℝ] BallFibre E D.Index :=
    ((P b).linearEquivOfInjective (P_inj b) finrank_realVectors_eq_finrank_ballFibre)
      |>.toContinuousLinearEquiv
  have hQ (b : BallBase D.Index) (w : RealVectors E D.Index) : Q b w = P b w := rfl
  have hper (b : BallBase D.Index) : IsPeriodMap (formReflection H (star (x b))) (Q b) :=
    isPeriodMap_formReflection_of_apply_eq_ballPeriod e (x_ne b) (hQ b)
  -- On the ball `Q b w = ballPeriod E e H (1, b) w` is affine in `b`.
  have hderiv {w : RealVectors E D.Index} (b : BallBase D.Index) (hb : b ∈ positiveBall e H) :
      HasFDerivAt (fun b' : BallBase D.Index ↦ Q b' w)
        (((ballPeriod E e H).flip w).toContinuousLinearMap ∘L .inr ℂ ℂ (BallBase D.Index)) b := by
    refine (hasFDerivAt_ballPeriod e H w b).congr_of_eventuallyEq ?_
    filter_upwards [ball_open.mem_nhds hb] with b' hb'
    simp [hQ, P, hr_eq b' hb']
  have h_alt (b : BallBase D.Index) (y z : RealVectors E D.Index) :
      A y (Q b z) - A z (Q b y) = 2 * π * Complex.I * polarisationForm D β y z :=
    A_alt (r b) y z
  have h_adj (b : BallBase D.Index) (c : E) (y z : RealVectors E D.Index) :
      A (cmEmbedding c • y) (Q b z) = A y (Q b (cmEmbedding (star c) • z)) := A_adj (r b) c y z
  -- `c` acts on the three components of the periods by `Φ v₀ c`, its conjugate and the `Φ v c`.
  have h_smul (b : BallBase D.Index) (c : E) (w : RealVectors E D.Index) :
      Q b (cmEmbedding c • w) =
        ((Φ v₀ c • (Q b w).1.1, star (Φ v₀ c) • (Q b w).1.2),
          fun v ↦ Φ v.val c • (Q b w).2 v) := by
    simp [hQ, P, mulVec_smul, -smul_eq_mul, ← Pi.smul_def, smul_smul, Prod.ext_iff]
    simp [funext_iff, field, smul_sub, smul_smul]
  have h_pos (b : BallBase D.Index) : ∀ u ≠ 0, 0 < ((A ∘L (Q b).symm) u u).re :=
    re_comp_symm_apply_self_pos (hQ b) (hP_pos b)
  let family : AnalyticFamily D :=
    { domain := ⟨positiveBall e H, ball_open⟩
      isConnected := hS
      frame := g
      reflection b := formReflection H (star (x b))
      torus b :=
        { formMatrix := β, realEquiv := Q b
          automorphyForm := A ∘L (Q b).symm
          isFrameFor := hβ.left
          isPeriodMap := hper b
          -- the right side of `h_alt` is purely imaginary, and gives the Riemann form
          re_symm := by simp [reindex_equiv (Q b), ← sub_eq_zero, ← sub_re, h_alt, -Prod.forall]
          riemannForm_eq := by simp [riemannForm_def, h_alt, field]
          isPosRiemann := isPosRiemann_of_re_pos (h_pos b)
          reflection := ⟨star (x b), _, by simp [x_ne, ← dotProduct_mulVec], rfl⟩
          -- using! lets the two sides match after unfolding the equivalence
          adjoint c := by
            simpa [reindex_equiv (Q b), -Prod.forall, PeriodMap.intAction] using! h_adj b c
          exists_std_equiv := ⟨.refl ℂ (BallFibre E D.Index), fun a ↦ by
            simp [LinearMap.ext_iff, -Prod.forall, PeriodMap.intAction,
              h_smul, Prod.ext_iff, funext_iff]⟩ }
      analyticAt b hb w := analyticAt_of_eventually_differentiableAt
        (.mono (ball_open.mem_nhds hb) fun b' hb' ↦ (hderiv b' hb').differentiableAt)
      -- Test linearity on `Q b w` for `w` in the line of `b`: the `BallBase` component of the
      -- derivative along `v` is `-v` at this `w` and is antilinear in `w`, which forces `v = -v`.
      eq_zero_of_linear b hb v hlin := by
        let y : BallFibre E D.Index := Q b fun i _ ↦ star (x b) i
        have h_lin : (fderiv ℂ (Q · ((Q b).symm (Complex.I • y))) b v).1.2 =
            (Complex.I • fderiv ℂ (Q · ((Q b).symm y)) b v).1.2 :=
          congrArg (fun p : BallFibre E D.Index ↦ p.1.2) (hlin y)
        -- `hper ..` is the period equation of `Q b` with its vector left open, as a rewrite rule.
        simpa [y, x, x_ne, ← hper .., (hderiv b hb).fderiv, two_smul, self_eq_neg, sub_mulVec,
          mulVec_smul, smul_mulVec, -smul_eq_mul, -Pi.star_apply, ← Pi.smul_def, vecMulVec_mulVec,
          ← dotProduct_mulVec, smul_smul] using h_lin
      form_const := by simp
      re_pos := h_pos }
  exact ⟨family, rfl, rfl, fun b hb ↦ by simp [family, x, hr_eq b hb, hQ, P, funext_iff]⟩

/-- If H is hermitian and a = ūᵀHu > 0, there are linear coordinates e : ℂⁿ ≅ ℂ × ℂ^(n−1) with
a·e(y)₁ = yᵀHu and e(ū) = (1, 0). In these coordinates the b for which x = e⁻¹(1, b) has Re xᵀHx̄ >
0 form a set star-convex at 0. -/
lemma exists_ball_chart (hH : H.IsHermitian) {u : n → ℂ} {a : ℂ} (ha : star u ⬝ᵥ H *ᵥ u = a)
    (hu : 0 < a) :
    ∃ e : (n → ℂ) ≃L[ℂ] ℂ × BallBase n,
      StarConvex ℝ 0 (positiveBall e H) ∧
      (∀ y : n → ℂ, a * (e y).fst = y ⬝ᵥ H *ᵥ u) ∧
      e.symm (1, 0) = star u := by
  -- Split off the line through `star u`: the functional `y ↦ a⁻¹ * (y ⬝ᵥ H *ᵥ u)` is `1` at
  -- `star u`, and its kernel has dimension `card n - 1`.
  obtain ⟨e, he, he₀⟩ : ∃ e : (n → ℂ) ≃L[ℂ] ℂ × BallBase n,
      (∀ y : n → ℂ, a * (e y).fst = y ⬝ᵥ H *ᵥ u) ∧ e.symm (1, 0) = star u := by
    let φ : (n → ℂ) →L[ℂ] ℂ := (a⁻¹ • (dotProductBilin ℂ ℂ).flip (H *ᵥ u)).toContinuousLinearMap
    have h_rightInv : Function.RightInverse (ContinuousLinearMap.toSpanSingleton ℂ (star u)) φ := by
      intro c
      simp [φ, ha, hu.ne']
    let j : (n → ℂ) ≃L[ℂ] ℂ × φ.ker :=
      ContinuousLinearEquiv.equivOfRightInverse φ (.toSpanSingleton ℂ (star u)) h_rightInv
    have h_rank : Module.finrank ℂ (ℂ × φ.ker) - 1 = Module.finrank ℂ (n → ℂ) - 1 :=
      congrArg (fun k : ℕ ↦ k - 1) j.finrank_eq.symm
    have rank_ker : Module.finrank ℂ φ.ker = Module.finrank ℂ (BallBase n) := by
      simpa -dsimp using h_rank
    exact ⟨j.trans (.prodCongr (.refl ℂ ℂ) (.ofFinrankEq rank_ker)), by simp -dsimp [j, φ, hu.ne']⟩
  refine ⟨e, fun b hb s t hs ht hst ↦ ?_, he, he₀⟩
  -- Put `x = e.symm (1, b)`. As `(x - star u) ⬝ᵥ H *ᵥ u = 0`, the cross terms vanish and the value
  -- of the form at `t • b` is `a + t ^ 2 * (x ⬝ᵥ H *ᵥ star x - a)`. Its real part is a convex
  -- combination of two positive numbers.
  set x : n → ℂ := e.symm (1, b) with hx
  have point_eq : e.symm (1, (t : ℂ) • b) = star u + t • (x - star u) :=
    e.injective (by simp [hx, ← he₀, ← Complex.coe_smul])
  have x_u : x ⬝ᵥ H *ᵥ u = a := by simp [hx, ← he]
  have u_x : star u ⬝ᵥ H *ᵥ star x = star a := by
    rw [← star_dotProduct_mulVec_comm hH (star x), star_star, x_u]
  have ha_re : 0 < a.re := (Complex.lt_def.1 hu).1
  have convex : 0 < a.re + t ^ 2 * ((x ⬝ᵥ H *ᵥ star x).re - a.re) :=
    (convex_Ioi 0).add_smul_sub_mem ha_re hb ⟨sq_nonneg t, by bound⟩
  simp [point_eq, ha, x_u, u_x, ← Complex.coe_smul, mulVec_add, mulVec_smul, mulVec_sub]
  linarith

/-- Let `f` be an analytic family whose frame `f.frame` has the sign condition for the matrix `β`
and some complex matrix `ℓ` (only `β` is used afterwards) (`hβ`), let `H = Φ_{v₀}(β)` be negative
definite on the vectors `y ≠ 0` with `(e (star y)).fst = 0` (`hneg`), let the domain of `f` be
`positiveBall e H` (`hU`), and let its reflection at `b` be the reflection for `H` in
`star (e.symm (1, b))` (`hℓ`). Then every moduli point `a` with frame `f.frame` is the point
`f.ballPoint 0 p` for some `p` whose first coordinate lies in the domain. -/
lemma AnalyticFamily.exists_ballPoint_eq {ν : ℕ} (f : AnalyticFamily D)
    (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index) {ℓ : Matrix D.Index D.Index ℂ}
    {β : Matrix D.Index D.Index E} (hβ : IsSignedFrameFor f.frame ℓ β)
    (hneg : ∀ y ≠ (0 : D.Index → ℂ), (e (star y)).fst = 0 → star y ⬝ᵥ β.map (Φ v₀) *ᵥ y < 0)
    (hU : f.domain.carrier = positiveBall e (β.map (Φ v₀)))
    (hℓ : ∀ b ∈ f.domain, f.reflection b = formReflection (β.map (Φ v₀)) (star (e.symm (1, b))))
    (a : ModuliPoint E D.Index ν) (ha : a.frame = f.frame) :
    ∃ p ∈ f.domain.carrier ×ˢ .univ, f.ballPoint 0 p = a := by
  -- The point has the same form `β`; its involution is the reflection in a positive vector `u`,
  -- and `e (star u)` scales to some `(1, b)`.
  obtain ⟨x, J, P, ⟨β', hβ'⟩, hJ⟩ := a
  cases ha
  obtain rfl : β = β' := by simpa using hβ'.conjTranspose_mul_mul_eq_smul hβ (y := 1)
                              ⟨one_pos, 1, by simp⟩
  have hdef : (β.map (Φ v₀) * J).PosDef := by simpa using hβ'.right v₀
  obtain ⟨u, hu, rfl⟩ := exists_eq_formReflection hβ.left.isHermitian_map hdef hJ
  have hu_ne_zero : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hu_ne : (e (star u)).fst ≠ 0 := mt (hneg u hu_ne_zero) hu.not_gt
  obtain ⟨b, hb⟩ : ∃ b : BallBase D.Index, (1, b) = (e (star u)).fst⁻¹ • e (star u) := by
    simp [hu_ne, Prod.ext_iff]
  have hb_ball : b ∈ positiveBall e (β.map (Φ v₀)) := by
    simpa [hb, hu_ne, inv_mul_eq_div, div_div, mul_conj, mulVec_smul] using (Complex.lt_def.1 hu).1
  have hbU : b ∈ f.domain := hU.ge hb_ball
  refine ⟨(b, (f.torus b).realEquiv ∘ P), ?_⟩
  -- Scaling `u` does not change the reflection.
  have hu_conj : starRingEnd ℂ (e (star u)).fst ≠ 0 := by simpa using hu_ne
  simp [hℓ b hbU, hbU, hb, formReflection, ext_iff_mulVec, funext_iff, field, mulVec_smul,
    smul_mulVec, vecMulVec_mulVec, ← dotProduct_mulVec]

/-- Every moduli point `o` (a finite adelic frame, a reflection `J` and marked vectors) has a ball
family: an analytic family of theta tori `f` whose point at parameter 0, with the marked vectors of
`o`, is `o`. The family passes through every moduli point having the same frame as `o`, and an
isomorphism from a translate of `o` to `o` acts linearly on its parameters near 0
(`New.Variety.IsBallFamily`). -/
theorem exists_isBallFamily {ν : ℕ} (o : ModuliPoint E D.Index ν) :
    ∃ f : AnalyticFamily D, IsBallFamily o f := by
  -- Let `β` be the form of the frame of `o`; the involution `o.reflection` is the reflection in a
  -- positive vector `u₀`. Positive lines form a ball, which carries the family of
  -- `exists_analyticFamily_positiveBall`. An automorphism `z` preserves the line of `u₀`, so it
  -- acts linearly on the coordinates of the ball and on the periods.
  obtain ⟨x₀, J₀, P₀, ⟨β, hsig⟩, hJ₀⟩ := o
  have hH : (β.map (Φ v₀)).IsHermitian := hsig.left.isHermitian_map
  have hdef : (β.map (Φ v₀) * J₀).PosDef := by simpa using hsig.right v₀
  obtain ⟨u₀, hu₀, rfl⟩ := exists_eq_formReflection hH hdef hJ₀
  obtain ⟨e, hstar, he, he₀⟩ := exists_ball_chart hH rfl hu₀
  have h0 : 0 ∈ positiveBall e (β.map (Φ v₀)) := by simpa [he₀] using (Complex.lt_def.1 hu₀).1
  -- The form is negative definite on the orthogonal complement of `u₀`, where `J₀ = -1`.
  have hneg (y : D.Index → ℂ) (hy : y ≠ 0) (hy_first : (e (star y)).fst = 0) :
      star y ⬝ᵥ β.map (Φ v₀) *ᵥ y < 0 := by
    simpa [← he (star y), hy_first, sub_mulVec, mulVec_smul, smul_mulVec, ← mulVec_mulVec,
      vecMulVec_mulVec, mulVec_sub] using hdef.dotProduct_mulVec_pos (x := y) hy
  obtain ⟨f, hU, rfl, hf⟩ :=
    exists_analyticFamily_positiveBall e (hstar.isPathConnected h0).isConnected hneg hsig rfl
  replace h0 : 0 ∈ f.domain := hU.ge h0
  refine ⟨f, h0, by simp [hf _ h0, he₀],
    f.exists_ballPoint_eq e hsig hneg hU fun b hb ↦ (hf b hb).left,
    fun {g α z j} hz h_refl h_iso ↦ ?_⟩
  -- The automorphism `z` is a similitude of `β`, `zᴴ β z = c • β` (`hsim`), and all its
  -- eigenvalues at all places have square norm `c` (`hnorm`).
  obtain ⟨c, hc⟩ := div_mem g.property.left h_iso.mem_level.left
  have h_frame : IsScalarFrame (f.frame⁻¹ * toFinGL z * f.frame)⁻¹ c := by
    simpa [← mul_assoc, ModuliPoint.act] using hc
  obtain ⟨hsim, hnorm⟩ := hsig.similitude_and_root_norm h_frame h_iso.reflection_eq
  -- `u₀` is an eigenvector of `z` at `v₀`, for the root `μ` with index `j`.
  obtain ⟨i, heig, hi⟩ := (isReflection_markedReflection_and_exists_eq_iff hz).2 _ hJ₀
    h_iso.reflection_eq
  obtain rfl : j = i := ((hi j).1 h_refl).symm
  set μ : ℂ := numberedRoots (Ψ.Φ v₀) z.val.charpoly j
  have hμ : z.val.map (Φ v₀) *ᵥ u₀ = μ • u₀ := by
    simpa [hu₀.ne', smul_comm μ, mulVec_smul, smul_mulVec, -vecMulVec_smul, ← mulVec_mulVec,
      vecMulVec_mulVec, ← dotProduct_mulVec] using
      congrArg (fun M : Matrix D.Index D.Index ℂ ↦ M *ᵥ u₀) heig
  have hμ_norm : μ * star μ = c := hnorm v₀ μ (by simp [μ, roots_eq_map_numberedRoots hz])
  have hc_ne : (c : ℂ) ≠ 0 := by aesop
  have hμ_ne : μ ≠ 0 := left_ne_zero_of_mul (hμ_norm.trans_ne hc_ne)
  have hform (x w : D.Index → ℂ) :
      x ᵥ* (z.val.map (Φ v₀))ᴴ ⬝ᵥ β.map (Φ v₀) *ᵥ z.val.map (Φ v₀) *ᵥ w =
        c * x ⬝ᵥ β.map (Φ v₀) *ᵥ w := by
    simpa [↓map_conjTranspose_mul_mul, dotProduct_mulVec _ _ᴴ, smul_mulVec, ← mulVec_mulVec,
      map_smul'] using congrArg (fun M : Matrix D.Index D.Index E ↦ x ⬝ᵥ M.map (Φ v₀) *ᵥ w) hsim
  -- In the chart `e` the complex conjugate of `z` preserves both factors (the second by `hform`),
  -- so it is `star μ ⊕ N`; the eigenvalues of `N` are the conjugates of the other roots.
  have h_first : e.conj (z.val.map (Φ v₀))ᴴᵀ.toLin' (1, 0) = (star μ, 0) := by
    simp [hμ, he₀, ← star_mulVec, ← e.symm_apply_eq.1 he₀, mulVec_transpose]
  have h_second (w : BallBase D.Index) : (e.conj (z.val.map (Φ v₀))ᴴᵀ.toLin' (0, w)).fst = 0 := by
    simpa [hμ, ← he (_ ᵥ* _), ← he (e.symm _), hu₀.ne', hμ_ne, mulVec_smul, mulVec_transpose] using
      hform (e.symm (0, w)) u₀
  obtain ⟨N, hN, hN_roots⟩ := exists_charpoly_roots_eq_erase (star μ) _ h_first h_second
  -- `erw`: `ᴴᵀ` is the entrywise conjugate only after unfolding, which `rw` does not do.
  have h_roots : N.charpoly.roots = (z.val.charpoly.map (star (Φ v₀))).roots.erase (star μ) := by
    erw [hN_roots, e.charpoly_conj, charpoly_toLin', z.val.charpoly_map (star _)]
  -- `fibreEnd μ N z a` is the action of `a • z` on periods; `ballEnd μ N z α` moves the base
  -- point by `(star μ)⁻¹ • N`.
  refine ⟨ballEnd μ N z α, ?_, eval_localTerm_eq_mul_det hz rfl hμ_ne
    (fun r hr ↦ (hnorm v₀ r hr).trans hμ_norm.symm) h_roots⟩
  have hnear : ∀ᶠ p in 𝓝 0, (ballEnd μ N z α p).fst ∈ f.domain ∧ p.fst ∈ f.domain :=
    ((f.domain.isOpen.prod f.domain.isOpen).preimage (f := fun p ↦ ((ballEnd μ N z α p).fst, p.fst))
      (by fun_prop)).mem_nhds (by simpa)
  filter_upwards [hnear] with p ⟨hKp, hp⟩
  -- The periods intertwine `a • z` and `fibreEnd μ N z a`: in the first coordinate this is
  -- `hform`.
  have h_Q_smul (a : E) (w : RealVectors E D.Index) :
      (f.torus (ballEnd μ N z α p).fst).realEquiv (cmEmbedding a • z.val.map cmEmbedding *ᵥ w) =
        fibreEnd μ N z a ((f.torus p.fst).realEquiv w) := by
    have hconj (y : D.Index → ℂ) :
        y ᵥ* (z.val.map (Φ v₀))ᴴ = e.symm (star μ * (e y).fst, N *ᵥ (e y).snd) := by
      simpa [← e.eq_symm_apply, mulVec_transpose] using hN (e y)
    simp [hf _ hp, hf _ hKp, mulVec_smul, -smul_eq_mul, ← Pi.smul_def, smul_smul, Prod.ext_iff,
      -mulVec_mulVec]
    simpa [fibreEnd, ballEnd, star_mulVec, hconj, funext_iff, hμ_ne, ← hμ_norm, field,
      mulVec_smul, mulVec_sub] using Or.inl (hform (star μ⁻¹ • e.symm (1, p.fst)) _)
  -- `IsPeriodMap.ratConj_eq`: a complex linear map of periods induced by `z` makes `z` conjugate
  -- the reflections
  refine ⟨h_iso.mem_level, (f.torus _).isPeriodMap.ratConj_eq (f.torus _).isPeriodMap
    (fibreEnd μ N z 1) (by simp [← h_Q_smul]), ?_⟩
  simpa [ballEnd, (f.torus _).realEquiv.eq_symm_apply.2 (h_Q_smul ..), mulVec_smul, mulVec_add,
    ModuliPoint.act] using h_iso.sub_mem_lattice

end New.Variety

end BallModel

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.TorusModel
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Objects modelled on complex tori and their homomorphisms as rational matrices

This file models the objects of a PEL family `X` (`New.ThetaFamily`) over a valuation ring with
fraction field ℂ on complex tori `V` modulo a lattice given by a polarised period map. It then
describes homomorphisms of modelled objects by matrices `z ∈ GL_n(E)`.

## Main definitions and results

* `New.ThetaObject.TorusModel`: `y.groupScheme` is uniformised by `V` modulo that lattice, with
  theta coordinates.
* `New.ThetaTori.PeriodMap.exists_uniformisation_of_isSeparatingFamily`: a dense map given by theta
  functions is a uniformisation.
* `New.ThetaObject.TorusModel.fullStructure`: a model trivialises all torsion, compatibly with the
  Weil pairing. `New.ThetaObject.TorusModel.exists_unit_on_roots_of_unity` supplies the unit of Ẑ
  through which a ring homomorphism `O → ℂ` acts on roots of unity.
* `New.ThetaObject.TorusModel.exists_isTranslationLift_of_dualLattice` (with its parts
  `New.ThetaObject.TorusModel.card_nsmul_mem_of_mem_dualLattice` and
  `New.ThetaObject.TorusModel.exists_isTranslationLift_of_mem_dualLattice`),
  `New.ThetaObject.TorusModel.multiplier_eq_canonicalMultiplier`: translations by the dual lattice
  lift to `y.lineBundle`, and the multiplier of the theta coordinates is the canonical one.
* `New.ThetaObject.TorusModel.exists_matrix_of_hom`: a linear `ψ` of multiplier `μ ≠ 0` comes from a
  `z`.
* `New.ThetaObject.TorusModel.exists_isIsogenyOfMatrix`,
  `New.ThetaObject.TorusModel.exists_isogeny`: a `z` with `z ℓ z⁻¹ = ℓ'` and `g'⁻¹ z g` an integral
  similitude of multiplier `μ` gives an isogeny (`New.ThetaObject.TorusModel.IsIsogenyOfMatrix`);
  objects with models have the same map from `𝓞 E`
  (`New.ThetaObject.TorusModel.baseHom_eq_baseHom`).

Notions from other files:
* `New.ThetaTori.PeriodMap`: the linear part of a model: a real isomorphism Q from (E ⊗ ℝ)ⁿ onto V,
  a form β with frame g, and a form B on V whose Riemann form pulls back to
  `New.Variety.polarisationForm`.
* `New.Variety.frameCoords`: the map y ↦ g⁻¹y from Eⁿ to n-tuples of finite adeles.
* `New.Variety.realVecAction`: the action of a matrix A over E on (E ⊗ ℝ)ⁿ, through Φ_v(A) at the
  infinite place v.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` and `Lib.Shimura.ThetaModuli.UniversalFamily`
for sources.
-/

/-!
## Theta uniformisation, Weil pairing and canonical multiplier

Complex tori as models of the objects of a PEL family `X` (`New.ThetaFamily`). An object `y` over a
valuation ring `O` with fraction field ℂ (`New.ValuativeArc`) is an `O`-point of the base of `X`. It
carries an abelian scheme `y.groupScheme`, a linear system `y.lineBundle` and level points
`y.levelPoints`. A polarised period map (`New.ThetaTori.PeriodMap`) is an isomorphism
`Q : (E ⊗ ℝ)ⁿ ≃ V` with a form `B`. Its lattice consists of the `Q (toRealVectors z)` for `z ∈ Eⁿ`
with `g⁻¹ z` integral.
-/

namespace New.ThetaObject.TorusModel

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Complex _root_.LinearMap _root_.Submodule _root_.NumberField _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.Variety _root_.GRHReadable.New.ThetaTori _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.AlgebraicGeometry _root_.GRHReadable.Polynomial _root_.Polynomial _root_.AlgebraicGeometry.Polynomial _root_.GRHReadable.AddChar _root_.AddChar _root_.IsIntegrallyClosed

variable {E : Type} [Field E] [CMBase E]
  {D : PEL E} {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O] {y : ThetaObject X (Spec ⟨O⟩)}
  {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} {V : Type} [FinComplexSpace V]
  {Y : PeriodMap D g ℓ V} (m : y.TorusModel Y)

/-! ### The full structure of a model -/

/-- The torsion point of a class under `New.ThetaObject.TorusModel.fullStructure` is the section at
the period of its chosen rational lift `ratLift g`. -/
lemma fullStructure_torsionPoint_apply (s : AdelicTorsion E D.Index) :
    m.fullStructure.torsionPoint s = m.uniformisation.expMap (Y.periodPoint (ratLift g s)) :=
  rfl

/-- `New.ThetaObject.TorusModel.fullStructure` sends the class of g⁻¹z to the section at the period
of z for every z in Eⁿ, not only for the chosen representative of the class. -/
lemma torsionPoint_frameTorsionClass (z : D.Index → E) :
    m.fullStructure.torsionPoint (Variety.frameTorsionClass g z) =
      m.uniformisation.expMap (Y.periodPoint z) := by
  rw [fullStructure_torsionPoint_apply, m.expMap_periodPoint_eq_iff, frameTorsionClass_ratLift]

/-! ### The dual lattice and the multiplier of a model -/

/-- Let `S` be the `O`-span of the coordinates of `y.lineBundle` and `b` a vector of the lattice
dual to `m.uniformisation.lattice` for the Riemann form. Then the translation by the section
`m.uniformisation.expMap b` has a lift `Φ` to the sections of `y.lineBundle` with `Φ S ⊆ S`. -/
lemma exists_isTranslationLift_of_mem_dualLattice :
    ∀ b ∈ Y.automorphyForm.dualLattice (L := m.uniformisation.lattice), ∃ Φ :
      Module.End O ↥(y.lineBundle.H0 O),
      IsTranslationLift y.lineBundle (m.uniformisation.expMap b) Φ ∧
      span O (Set.range (coordSection y.isProjEmbedding.isLinearSystem)) ∈ Φ.invtSubmodule := by
  -- The dual lattice consists of the periods of the vectors `w` whose class lies in
  -- `D.dualTorsion`.
  rw [m.lattice_eq, Y.dualLattice_periodLattice]
  rintro _ ⟨w, hw, rfl⟩
  -- The theta structure lifts translation by the level point of that class; the lift permutes
  -- the coordinates up to scalars, the cocycle chosen inside the theta structure.
  obtain ⟨Φ, h_lift, h_coord⟩ := y.isThetaStructure.theta_law 1 ⟨frameTorsionClass g w, hw⟩
  have h_point :
      y.levelPoints (AddSubgroup.inclusion D.dualTorsion_le_levelTorsion
        ⟨frameTorsionClass g w, hw⟩) =
        m.uniformisation.expMap (Y.periodPoint w) :=
    (m.fullStructure.levelPoints_eq _).trans (m.torsionPoint_frameTorsionClass w)
  refine ⟨Φ, by simpa [← h_point] using h_lift, span_le.mpr ?_⟩
  simp [h_coord, range_subset_iff, smul_mem, mem_span_of_mem]

/-- Let `S` be the `O`-span of the coordinates of `y.lineBundle` and `b` a vector of the lattice
dual to `m.uniformisation.lattice` for the Riemann form. Then `|D.dualTorsion| • b` lies in
`m.uniformisation.lattice`, and the translation by the section `m.uniformisation.expMap b` has a
lift `Φ` to the sections of `y.lineBundle` with `Φ S ⊆ S`. -/
lemma exists_isTranslationLift_of_dualLattice :
    ∀ b ∈ Y.automorphyForm.dualLattice (L := m.uniformisation.lattice),
      Nat.card D.dualTorsion • b ∈ m.uniformisation.lattice ∧
      ∃ Φ : Module.End O ↥(y.lineBundle.H0 O),
        IsTranslationLift y.lineBundle (m.uniformisation.expMap b) Φ ∧
        span O (Set.range (coordSection y.isProjEmbedding.isLinearSystem)) ∈ Φ.invtSubmodule :=
  fun b hb ↦
    ⟨m.card_nsmul_mem_of_mem_dualLattice b hb, m.exists_isTranslationLift_of_mem_dualLattice b hb⟩

end New.ThetaObject.TorusModel

/-!
## Homomorphisms of modelled objects and rational matrices

Objects `x`, `x'` over a valuation ring `O` with fraction field `ℂ` are modelled on the tori of
`(g, ℓ)` and `(g', ℓ')`, with `g`, `g'` adelic frames and `ℓ`, `ℓ'` complex matrices.
-/

namespace New.ThetaObject.TorusModel

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.CategoryTheory.Category _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.ThetaTori _root_.GRHReadable.New.Variety _root_.LinearMap _root_.GRHReadable.Function _root_.Function

variable {E : Type} [Field E] [CMBase E]
  {V V' : Type} [FinComplexSpace V] [FinComplexSpace V']
  {D : PEL E} {g g' : GL D.Index (𝔸f E)} {ℓ ℓ' : Matrix D.Index D.Index ℂ} {Z : Scheme}
  {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O]
  {x x' : ThetaObject X (Spec ⟨O⟩)} {Y : PeriodMap D g ℓ V} {Y' : PeriodMap D g' ℓ' V'}

/-- If `ψ` carries `m.π w` to `m'.π (z w)` for all `w`, then it carries the torsion point of the
class of `y` in (𝔸_f / Ô)ⁿ to the torsion point of the class of `g'⁻¹ z g y` (with `toFinGL z` the
image of `z` over 𝔸_f), for every finite adelic vector `y`. -/
lemma torsionPoint_comp (m : x.TorusModel Y) (m' : x'.TorusModel Y') {z : GL D.Index E}
    {ψ : x.groupScheme ⟶ x'.groupScheme}
    (h_periods : ∀ w : RealVectors E D.Index, m.π w ≫ ψ = m'.π (realVecAction z.val w))
    (y : D.Index → 𝔸f E) :
    m.fullStructure.torsionPoint (torsionClass y) ≫ ψ =
      m'.fullStructure.torsionPoint (torsionClass ((g'⁻¹ * toFinGL z * g).val *ᵥ y)) := by
  -- Both sides are locally constant in `y`, so the set of good `y` is closed; by `h_periods` it
  -- contains the dense range of `frameCoords g`.
  refine denseRange_frameCoords (g := g).induction_on y ⟨?_⟩ fun w ↦ ?_
  · exact IsLocallyConstant.comp₂ isOpen_preimage_torsionClass
      (.comp_continuous isOpen_preimage_torsionClass (by fun_prop))
      (fun t t' ↦ m.fullStructure.torsionPoint t ≫ ψ = m'.fullStructure.torsionPoint t') Not
  · simpa [← torsionPoint_frameTorsionClass, frameTorsionClass_apply, frameCoords,
      LinearMap.compLeft, comp_def, RingHom.map_mulVec, π] using h_periods (toRealVectors w)

/-- `ψ` is an `𝓞 E`-linear isogeny from `x` to `x'` of multiplier `μ` that acts on torsion by
the adelic matrix `k` and on periods by the rational matrix `z`. -/
structure IsIsogenyOfMatrix (m : x.TorusModel Y) (m' : x'.TorusModel Y') (z : GL D.Index E)
    (k : GL D.Index (𝔸f E)) (μ : ℕ) (ψ : x.groupScheme ⟶ x'.groupScheme) : Prop where
  /-- `ψ` is an isogeny. -/
  isIsogeny : IsIsogeny ψ
  /-- `ψ` commutes with the action of `𝓞 E`. -/
  isLinear : IsLinear ψ
  /-- `ψ` pulls the class of `x'.lineBundle` back to `μ` times that of `x.lineBundle`. -/
  pull_picClass : x'.lineBundle.picClass.pull ψ.left = μ • x.lineBundle.picClass
  /-- `ψ` sends the torsion point of the class of `y` to that of `k y`. -/
  torsionPoint_comp (y : D.Index → 𝔸f E) :
    m.fullStructure.torsionPoint (torsionClass y) ≫ ψ =
      m'.fullStructure.torsionPoint (torsionClass (k.val *ᵥ y))
  /-- `ψ` sends `m.π w` to `m'.π (z w)`. -/
  π_comp (w : RealVectors E D.Index) : m.π w ≫ ψ = m'.π (realVecAction z w)

/-- Let `x`, `x'` be objects over `O` with torus models `m`, `m'` on the polarised period maps `Y`
(frame `g`, matrix `ℓ`) and `Y'` (frame `g'`, matrix `ℓ'`). Let `z ∈ GL_n(E)` satisfy `z ℓ z⁻¹ = ℓ'`
(conjugation through `Φ v₀`), and let `k = g'⁻¹ z g` have entries in `Ô E` (the integral finite
adeles of `E`) with `IsScalarFrame k⁻¹ μ`, i.e. `μ > 0` and `μ (k⁻¹)ᴴ k⁻¹ = ε·1` for a unit `ε` of
`Ẑ`. Then some `ψ : x.groupScheme ⟶ x'.groupScheme` is an `𝓞 E`-linear isogeny from `x` to `x'` of
multiplier `μ`, acting by `k` on torsion and by `z` on periods. -/
lemma exists_isIsogenyOfMatrix (z : GL D.Index E) (hz : ratConj z ℓ = ℓ')
    (m : x.TorusModel Y) (m' : x'.TorusModel Y') {k : GL D.Index (𝔸f E)} {μ : ℕ}
    (hk : g'⁻¹ * toFinGL z * g = k) (hk_int : ∀ i j : D.Index, k i j ∈ Ô E)
    (hμ : IsScalarFrame k⁻¹ μ) :
    ∃ ψ : x.groupScheme ⟶ x'.groupScheme, IsIsogenyOfMatrix m m' z k μ ψ := by
  -- `z` defines a complex linear map `F` of the universal covers that respects the lattices and
  -- multiplies the type of the theta functions by `μ`; `exists_hom_of_hasThetaCoords` makes it a
  -- homomorphism `ψ`.
  subst hk
  have hQ : Function.Surjective Y.realEquiv := Y.realEquiv.surjective
  -- `F` is complex linear because `z` carries `ℓ` to `ℓ'`.
  have h_conj : z.map (Φ v₀) * ℓ = ℓ' * z.map (Φ v₀) := (z.map _).mul_inv_eq_iff_eq_mul.mp hz
  let F : V →L[ℂ] V' :=
    { Y.realEquiv.arrowCongr Y'.realEquiv (realVecAction z.val).toContinuousLinearMap with
      map_smul' a := by
        -- `↓`: the quantifier is moved to `Y.realEquiv` before `simp_all` rewrites under it;
        -- without it the goal is left with a spurious disjunction.
        simp_all [↓hQ.forall, ← Y'.realEquiv.symm.injective.eq_iff, smul_eq_re_smul_add_im_smul a,
          ← PeriodMap.isPeriodMap _ _, funext_iff, mulVec_add, mulVec_smul] }
  -- `F` maps lattice to lattice because `g'⁻¹ z g` is integral.
  have h_lat : ∀ l ∈ m.uniformisation.lattice, F l ∈ m'.uniformisation.lattice := by
    simpa [lattice_eq, F, frameLattice, mem_classLattice] using fun P ↦
      realVecAction_mem_frameLattice hk_int (P := P)
  -- `z` pulls the form `Y'.formMatrix` back to `μ • Y.formMatrix`, by positivity and `hμ`
  -- (`conjTranspose_mul_mul_eq_smul`).
  have hF_Q (w : RealVectors E D.Index) :
    F (Y.realEquiv w) = Y'.realEquiv (realVecAction z.val w) := by simp [F]
  have h_riem :
      RealComplexForm.riemannForm (Y'.automorphyForm.pullForm F) = RealComplexForm.riemannForm
        (μ • Y.automorphyForm) := by
    -- At `Y.realEquiv y`, `Y.realEquiv w` the left side is the polarisation form of `Y'.formMatrix`
    -- at `z y`, `z w`.
    refine LinearMap.ext₂ (hQ.forall.mpr fun y ↦ hQ.forall.mpr fun w ↦ ?_)
    rw [riemannForm_pullForm, hF_Q, hF_Q, Y'.riemannForm_eq]
    -- The sums over the infinite places after `conjTranspose_mul_mul_eq_smul` are matched by
    -- `grind`.
    simp [PeriodMap.riemannForm_eq, ← map_conjTranspose_mul_mul, vecMul_smul, map_smul',
      Finset.mul_sum, Y.isSignedFrameFor.conjTranspose_mul_mul_eq_smul Y'.isSignedFrameFor hμ,
        polarisationForm,
      dotProduct_mulVec, star_mulVec]
    grind
  -- Both multipliers are canonical, `χ l = exp (π i e(β l, l))` with `e` the Riemann form and
  -- `β = D.β`, so `h_riem` compares them.
  have h_char : ∀ l ∈ m.uniformisation.lattice, (m'.χ ∘ F) l = (m.χ ^ μ) l := by
    simp_all [multiplier_eq_canonicalMultiplier, canonicalMultiplier, mul_left_comm, hQ.forall, F,
      ← Complex.exp_nat_mul, ← mulVec_smul, ext_iff₂, riemannForm_pullForm, PeriodMap.intAction]
  -- Pull the theta coordinates of `x'` back along `F`.
  have h_pull :
      HasThetaCoords m.uniformisation.lattice (fun v : V ↦ atGeneric m'.uniformisation.expMap (F v))
        (x'.lineBundle.pull (𝟙 x'.groupScheme.left)) (Y'.automorphyForm.pullForm F) (m'.χ ∘ F)
          (m'.θ ∘ F) :=
    m'.hasThetaCoords.pull F (fun _ ↦ .symm (comp_id _)) h_lat
  -- Corrected by an exponential factor, they are theta coordinates of `x'.lineBundle` of type
  -- `(μ • Y.automorphyForm, m.χ ^ μ)`.
  obtain ⟨θ₀, h_coords⟩ : ∃ θ₀ : V → D.dualTorsion → ℂ, HasThetaCoords m.uniformisation.lattice
      (atGeneric (m'.uniformisation.expMap.comp F.toAddMonoidHom)) x'.lineBundle
        (μ • Y.automorphyForm) (m.χ ^ μ)
      θ₀ :=
    have h_AH : IsAppellHumbert (L := m.uniformisation.lattice) (μ • Y.automorphyForm) (m.χ ^ μ) :=
      m.hasThetaCoords.isAppellHumbert.nsmul μ
    ⟨_, h_pull.isLinearSystem, h_AH,
      fun i ↦ h_pull.isAppellHumbert.exp_mul_mem_thetaSpace h_AH h_riem h_char
        (h_pull.mem_thetaSpace i),
      fun w ↦ (m'.hasThetaCoords.hasFieldCoords (F w)).smul (by simp)⟩
  -- `F` sends the lattice of `m` into that of `m'`, which the uniformisation of `x'` kills.
  have h_kill : ∀ l ∈ m.uniformisation.lattice, m'.uniformisation.expMap (F l) = 0 :=
    fun l hl ↦ (m'.uniformisation.eq_zero_iff (F l)).mp (h_lat l hl)
  -- Translations by the dual lattice lift to `x.lineBundle`, so the theta coordinates give `ψ`.
  obtain ⟨ψ, h_add, hψ, h_cls⟩ :
      ∃ ψ : x.groupScheme ⟶ x'.groupScheme,
        IsAdditive ψ ∧
        (∀ v : V, m.uniformisation.expMap v ≫ ψ = m'.uniformisation.expMap (F v)) ∧
        x'.lineBundle.picClass.pull ψ.left = μ • x.lineBundle.picClass :=
    exists_hom_of_hasThetaCoords _ m.hasThetaCoords h_kill x.isThetaStructure.isUnit_card
      (by grind [exists_isTranslationLift_of_dualLattice]) x'.isProjEmbedding
      x.isProjEmbedding x.hasClassLaws.1 x'.hasClassLaws.1 h_coords
  have hψ_π (w : RealVectors E D.Index) : m.π w ≫ ψ = m'.π (realVecAction z w) := by simp [F, hψ, π]
  -- The image of `ψ` contains the dense set of sections of `x'`.
  have h_surj : AlgebraicGeometry.Surjective ψ.left :=
    (isSeparatingFamily_atGeneric_of_surjective m'.uniformisation.surjective).2.surjective _
      (atGeneric m.π ∘ realVecAction z⁻¹ ∘ Y'.realEquiv.symm)
      (by simp [atGeneric, ← Over.comp_left, F, hψ, π])
  have h_isog : IsIsogeny ψ := isIsogeny_of_locallyQuasiFinite ψ
    (locallyQuasiFinite_of_pull_picClass x.isProjEmbedding (Nat.cast_pos.mp hμ.left).ne' h_cls)
    h_surj
  -- Linearity is tested on the dense set of sections of `x`.
  have h_lin : IsLinear ψ := by
    refine ⟨fun c ↦ (isSeparatingFamily_atGeneric_of_surjective
      (m.uniformisation.surjective.comp hQ)).hom_ext ?_⟩
    simp [← assoc (m.uniformisation.expMap _), ← equivariant, F, hψ]
  exact ⟨ψ, h_isog, h_lin, h_cls, m.torsionPoint_comp m' hψ_π, hψ_π⟩

/-- Let `z ∈ GL_n(E)` satisfy `z ℓ z⁻¹ = ℓ'` (`hz`), and let `k = g'⁻¹ z g` have integral entries
with `IsScalarFrame k⁻¹ μ` (μ > 0 and `k⁻¹` is a frame for the scalar matrix μ). Then `x` and `x'`
have the same map from `𝓞 E`, and there is an `𝓞 E`-linear isogeny `ψ` that pulls the class of
`x'.lineBundle` back to `μ` times that of `x.lineBundle` and satisfies `ψ π = π' z`. It sends the
torsion point of the class of `y` to that of `k y`, for every finite adelic vector `y`. -/
lemma exists_isogeny (z : GL D.Index E) (hz : ratConj z ℓ = ℓ') (m : x.TorusModel Y)
    (m' : x'.TorusModel Y') {k : GL D.Index (𝔸f E)} {μ : ℕ} (hk : g'⁻¹ * toFinGL z * g = k)
    (hk_int : ∀ i j : D.Index, k i j ∈ Ô E) (hμ : IsScalarFrame k⁻¹ μ) :
    x'.baseHom = x.baseHom ∧
    ∃ ψ : x.groupScheme ⟶ x'.groupScheme,
      IsIsogeny ψ ∧ IsLinear ψ ∧
      -- (a) the multiplier is `μ`
      x'.lineBundle.picClass.pull ψ.left = μ • x.lineBundle.picClass ∧
      -- (b) `ψ` acts on torsion by `k`
      (∀ y : D.Index → 𝔸f E,
        m.fullStructure.torsionPoint (torsionClass y) ≫ ψ =
          m'.fullStructure.torsionPoint (torsionClass (k.val *ᵥ y))) ∧
      -- (c) `ψ` acts on periods by `z`
      ∀ w : RealVectors E D.Index, m.π w ≫ ψ = m'.π (realVecAction z w) := by
  obtain ⟨ψ, hψ⟩ := exists_isIsogenyOfMatrix z hz m m' hk hk_int hμ
  exact ⟨baseHom_eq_baseHom m m', ψ, hψ.isIsogeny, hψ.isLinear, hψ.pull_picClass,
    hψ.torsionPoint_comp, hψ.π_comp⟩

end New.ThetaObject.TorusModel
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.IntegralModel.UniversalFamily
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.ThetaFamily end GRHReadable.New.ThetaFamily
namespace GRHReadable.New.ThetaObject end GRHReadable.New.ThetaObject
namespace GRHReadable.New.ThetaObject.TorusModel end GRHReadable.New.ThetaObject.TorusModel
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.ValuativeArc end GRHReadable.New.ValuativeArc
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.ModuliPoint end GRHReadable.New.Variety.ModuliPoint
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The universal family: models along arcs, rigid fibres and points of linear data

This file studies the universal abelian scheme 𝒜 → S of PEL data D and describes its complex points
by linear algebra. Over an arc `O` (`New.ValuativeArc`, a valuation ring with fraction field `ℂ`), a
description of the generic fibre as a complex torus (`New.ThetaObject.TorusModel`) is also a
description of the object over `O`. The geometric fibres of such a modelled object are rigid
(`New.ThetaObject.HasSpanningCoords`): on each of their pull-backs to a noetherian local ring `B`,
global functions come from the base (`New.HasConstFunctions`), and the coordinates span the sections
of the line bundle `N` of the object over `B`. A linear datum a = (x, ℓ, P)
(`New.Variety.ModuliPoint`) consists of an adelic frame x, a reflection ℓ of ℂⁿ (1 on a line, −1 on
a complement), and vectors P_i.

## Main definitions and results

* `New.Variety.UniversalFamily`: the universal object, with the standing hypotheses.
* `New.ThetaFamily.IsPointOf`, `New.Variety.UniversalFamily.datumPoint`: the point of a fibre power
  of 𝒜 given by a fibre modelled on a, its non-zero 𝔪-torsion points and the images of the P_i.
* `New.ThetaFamily.IsPointOf.eq_iff`, `New.Variety.UniversalFamily.datumPoint_eq_iff`: two such
  points are equal exactly when the data are isomorphic (`New.Variety.ModuliPoint.IsLevelIso`) at
  level K(𝔑) ∩ K(𝔪), where K is the principal level `New.Variety.levelGU` and 𝔑 the level of D. Here
  a ≅ b via z in GL_n(E) means: b.x⁻¹ z a.x lies in the level group, z conjugates a's reflection to
  b's, and z P_i − b.P_i lies in the lattice of b.x.
* `New.Variety.UniversalFamily.GraphClosure`: the closure of the graph of finitely many translations
  a ↦ a·(g_j, 1).
* `New.Variety.UniversalFamily.smooth_and_isDenseFamily_and_exists_comp_eq_act`: at level 1 the
  fibre power is smooth over R, and the points of linear data are dense in it.

Notions from other files:
* `New.ThetaObject`: an object of the family X over a scheme T: a morphism from T to the base of X;
  `x.IsPullbackAlong f y` means x = f ≫ y, the pull-back of y along f.
* `New.Variety.ModuliPoint.act`: a·(g, α) = (x g, ℓ, α_i P_i) for a = (x, ℓ, P), an adelic
  similitude g and integers α_i of E.
* `New.ThetaObject.TorusModel.π`: for a model m, the map from (E ⊗ ℝ)ⁿ to the sections of the
  object; `m.fullStructure.torsionPoint` labels the torsion sections by `New.AdelicTorsion`.
* `New.Variety.NonzeroTorsion`: for a non-zero element 𝔪 of O_E, the set of non-zero elements of
  (𝔸_f / Ô)ⁿ ≅ (E / O_E)ⁿ killed by 𝔪.

## Relation to the literature

Known result: the sections of an ample line bundle on an abelian variety are spanned by theta
functions. Here it is stated for the coordinates of an object with a torus model, on the pull-backs
of its geometric fibres to noetherian local rings (`hasSpanningCoords_of_specMap_comp_eq`). Spanning
of the sections is proved by reduction from the complex numbers rather than by Riemann–Roch, and the
only consequence drawn is that a map of such objects respecting the pairing and the level points
lies over the family, which gives the criterion for equal points (`IsPointOf.eq_iff`). Source: D.
Mumford, On the equations defining abelian varieties I, Invent. Math. 1 (1966), §§1–2; S. W. Shin,
Abelian varieties and Weil representations, Algebra Number Theory 6 (2012), Prop. 2.12 (over a
base); M. Bolognesi, A. Massarenti, Comment. Math. Helv. 91 (2016), Lemma 4.1 (odd type).

See also `Lib.Shimura.ArcExtension` and `Lib.Shimura.IntegralModel.TowerExistence`.
-/

noncomputable section

/-! ## Models of the generic fibre as models along the arc -/

/-!
## Rigidity of the geometric fibres of a modelled object

The idea: Serre's theorem `New.Variety.eventually_span_coordSection` gives the sections of
`[c]^* N ≅ N ^ (c ^ 2)` for large `c`, and the trace over the `c`-torsion brings them down to `N`.
-/

section RigidFibres

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Submodule _root_.GRHReadable.New _root_.GRHReadable.New.Variety _root_.GRHReadable.New.LineBundle _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.IsLocalRing _root_.AlgebraicGeometry.Spec
open scoped _root_.CategoryTheory.MonoidalCategory

variable {E O W : Type} [Field E] [CMBase E] [CommRing O] [ValuativeArc O] [FinComplexSpace W]
  {D : PEL E} {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} {y : ThetaObject X (Spec (CommRingCat.of O))}
  {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} {Y : ThetaTori.PeriodMap D g ℓ W}
  {B : Type} [CommRing B] {x : ThetaObject X (Spec (CommRingCat.of B))}
  {b : CommRingCat.of O ⟶ CommRingCat.of B}

/-- Let `v z = expMap (z / c)` for a model `a` and `c ≠ 0`. Then multiplication by `c` sends the
complex point of `v z` to that of `expMap z`. -/
lemma atGeneric_comp_nsmul (a : y.TorusModel Y) {c : ℕ} (hc0 : c ≠ 0)
    (v : W → (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
    (hv_eq : ∀ z : W, v z = a.uniformisation.expMap ((c : ℂ)⁻¹ • z)) (z : W) :
    atGeneric v z ≫ (c • 𝟙 y.groupScheme).left = atGeneric a.uniformisation.expMap z := by
  have hv : c • v z = a.uniformisation.expMap z := by
    simp [hv_eq, ← cast_smul_eq_nsmul ℂ, hc0, ← map_nsmul]
  simp [atGeneric, ← hv, ← Over.comp_left, comp_nsmul]

/-- Let `a` model `y` over `O` on a complex torus (uniformisation `expMap : W → y.groupScheme` with
lattice `L`, theta coordinates `a.θ z i` indexed by `i : D.dualTorsion`), `c ≠ 0` and
`v z = expMap (z / c)`. A section `ω` of `[c]^* N`, `N = y.lineBundle`, whose values along `v` are
`L`-periodic is a theta function along `v`: `ω_i (v z) = f z / θ_i z` where `θ_i z ≠ 0`, for a theta
function `f` for the Hermitian form `Y.automorphyForm` of the period map and the multiplier
`a.χ`. -/
lemma New.ThetaObject.TorusModel.exists_mem_thetaSpace_of_periodic (a : y.TorusModel Y) {c : ℕ}
    (hc0 : c ≠ 0) (v : W → (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
    (hv_eq : ∀ z : W, v z = a.uniformisation.expMap ((c : ℂ)⁻¹ • z))
    (ω : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O)
    (h_per : ∀ l ∈ a.uniformisation.lattice, ∀ (z : W) (i : D.dualTorsion),
      ω.val i (CommRingCat.of ℂ) (atGeneric v (z + l)) =
        ω.val i (CommRingCat.of ℂ) (atGeneric v z)) :
    ∃ f ∈ Y.automorphyForm.thetaSpace (L := a.uniformisation.lattice) a.χ,
      ∀ (i : D.dualTorsion) (z : W), a.θ z i ≠ 0 →
      ω.val i (CommRingCat.of ℂ) (atGeneric v z) = f z / a.θ z i := by
  -- Along `v` the bundle `[c]^* N` has the theta coordinates that `N` has along `expMap`.
  have hθv : HasThetaCoords a.uniformisation.lattice (atGeneric v)
      (y.lineBundle.pull (c • 𝟙 y.groupScheme).left) Y.automorphyForm a.χ a.θ :=
    a.hasThetaCoords.pull 1 (fun z ↦ (atGeneric_comp_nsmul a hc0 v hv_eq z).symm) fun l hl ↦ hl
  have hv_hol (z : W) : HolomorphicAt (atGeneric v) z := by
    rw [funext hv_eq]
    exact (a.uniformisation.holomorphicAt _).comp (by fun_prop)
  have hω_sec : ((y.lineBundle.pull (c • 𝟙 y.groupScheme).left).mul
      (((y.lineBundle.pull (c • 𝟙 y.groupScheme).left).pow 0).inv)).IsSection
        fun q : D.dualTorsion × (Fin 0 → D.dualTorsion) ↦ ω.val q.fst := by
    simpa [IsSection, LineBundle.pow, inf_of_le_left] using ω.prop.left
  -- Compare `[c]^* N` with its power `0`, the trivial bundle with the coordinate `1`: the
  -- theta function of `ω` relative to it is `f`, and `simpa` removes the trivial factor.
  simpa using hθv.exists_theta_of_isSection (hθv.pow 0) hω_sec hv_hol
    fun l hl z q ↦ h_per l hl z q.fst

/-- In the setting of `New.ThetaObject.TorusModel.exists_mem_thetaSpace_of_periodic`, let `ω` be
given by `f` along `v`, that is, `ω_i (v z) = f z / θ_i z` where `θ_i z ≠ 0`. If a section `w` of
`N` is given by `β • f` along `expMap`, for some `β` in `O`, then its pull-back along multiplication
by `c` is `β • ω`: the two agree at the points `v z`, which are dense. -/
lemma New.ThetaObject.TorusModel.pullSections_eq_smul_of_theta (a : y.TorusModel Y) {c : ℕ}
    (hc0 : c ≠ 0) (v : W → (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
    (hv_eq : ∀ z : W, v z = a.uniformisation.expMap ((c : ℂ)⁻¹ • z))
    (ω : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O)
    {f : W → ℂ} (hωf : ∀ (i : D.dualTorsion) (z : W), a.θ z i ≠ 0 →
      ω.val i (CommRingCat.of ℂ) (atGeneric v z) = f z / a.θ z i)
    (w : y.lineBundle.H0 O) (β : O)
    (hw : ∀ (i : D.dualTorsion) (z : W), a.θ z i ≠ 0 →
      w.val i (CommRingCat.of ℂ) (atGeneric a.uniformisation.expMap z) =
        algebraMap O ℂ β * f z / a.θ z i) :
    (pullSections (RingHom.id O) (by simp) rfl :
      y.lineBundle.H0 O →ₗ[O] (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O) w = β • ω := by
  -- Along `v` the bundle `[c]^* N` has the theta coordinates that `N` has along `expMap`.
  have hθv : HasThetaCoords a.uniformisation.lattice (atGeneric v)
      (y.lineBundle.pull (c • 𝟙 y.groupScheme).left) Y.automorphyForm a.χ a.θ :=
    a.hasThetaCoords.pull 1 (fun z ↦ (atGeneric_comp_nsmul a hc0 v hv_eq z).symm) fun l hl ↦ hl
  have hv_surj : Function.Surjective v := by
    rw [funext hv_eq]
    exact a.uniformisation.surjective.comp (MulAction.surjective₀ (by simpa using hc0))
  -- compare the two sides at the dense points `atGeneric v z` that land in the chart `i`
  have h_dense : IsSeparatingFamily (atGeneric v) :=
    isSeparatingFamily_atGeneric_of_surjective hv_surj
  refine H0_ext fun {i} h_reg h_reg' ↦ h_dense.pointFn_ext h_reg h_reg' fun z hz_lands ↦ ?_
  have hθ_ne : a.θ z i ≠ 0 := ((hθv.hasFieldCoords z i).left.mp hz_lands).ne_zero
  calc (pullSections (RingHom.id O) (by simp) rfl w :
          (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O).val i (.of ℂ) (atGeneric v z)
      = w.val i (CommRingCat.of ℂ) (atGeneric a.uniformisation.expMap z) := by
        simp [atGeneric_comp_nsmul a hc0 v hv_eq]
    _ = algebraMap O ℂ β * (f z / a.θ z i) := by rw [hw i z hθ_ne, mul_div_assoc]
    _ = algebraMap O ℂ β * ω.val i (CommRingCat.of ℂ) (atGeneric v z) := by rw [hωf i z hθ_ne]
    _ = (β • ω).val i (CommRingCat.of ℂ) (atGeneric v z) := by
        simp [H0_smul, atGeneric, ValuativeArc.genericPt_eq]

/-- Let `O` be a valuation ring with fraction field `ℂ` (`ValuativeArc`), and `a` a model of `y`
over `O` on a complex torus (uniformisation `expMap` with lattice `L`, line bundle
`N = y.lineBundle`). Let `c ≠ 0`, `v z = expMap (z / c)`, and `Λ` the pull-back of sections along
multiplication `[c]`. A section `ω` of `[c]^* N` whose components `ω_i`, `i : D.dualTorsion`,
evaluated at the generic ℂ-points `v z` are `L`-periodic in `z` lies in the image under `Λ` of the
`O`-span of the coordinate sections of `N`. -/
lemma New.ThetaObject.TorusModel.mem_map_span_of_periodic {E O W : Type} [Field E] [CMBase E]
    [CommRing O] [ValuativeArc O] [FinComplexSpace W] {D : PEL E} {Z : Scheme}
    {τ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))} {X : ThetaFamily D Z τ}
    {y : ThetaObject X (Spec (CommRingCat.of O))} {g : GL D.Index (𝔸f E)}
    {ℓ : Matrix D.Index D.Index ℂ} {Y : ThetaTori.PeriodMap D g ℓ W} (a : y.TorusModel Y) {c : ℕ}
    (hc0 : c ≠ 0) (v : W → (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
    (hv_eq : ∀ z : W, v z = a.uniformisation.expMap ((c : ℂ)⁻¹ • z))
    (ω : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O)
    (h_per : ∀ l ∈ a.uniformisation.lattice, ∀ (z : W) (i : D.dualTorsion),
      ω.val i (CommRingCat.of ℂ) (atGeneric v (z + l)) =
        ω.val i (CommRingCat.of ℂ) (atGeneric v z)) :
    ω ∈ Submodule.map (pullSections (RingHom.id O) (by simp) rfl :
      y.lineBundle.H0 O →ₗ[O] (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O)
        (span O (range (coordSection y.isProjEmbedding.isLinearSystem))) := by
  -- Suppose not. The periodic section `ω` is a theta function `f` along `v`, and for some `γ ≠ 0`
  -- the theta function `γ • f` comes from a section `w` of the span. As `O` is a valuation ring,
  -- `γ` or `γ⁻¹` is some `β` in `O`. If `γ = β`, then `Λ w = β • ω` by density, so `β` is no unit
  -- of `O`; if `γ⁻¹ = β`, then `Λ (β • w) = ω`. Either case is absurd.
  set Λ : y.lineBundle.H0 O →ₗ[O] (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O :=
    pullSections (RingHom.id O) (by simp) rfl
  by_contra hω
  have hv (z : W) : c • v z = a.uniformisation.expMap z := by
    simp [hv_eq, ← cast_smul_eq_nsmul ℂ, hc0, ← map_nsmul]
  obtain ⟨f, hf, hωf⟩ : ∃ f ∈ Y.automorphyForm.thetaSpace (L := a.uniformisation.lattice) a.χ,
      ∀ (i : D.dualTorsion) (z : W), a.θ z i ≠ 0 → ω.val i (.of ℂ) (atGeneric v z) = f z / a.θ z
        i :=
    a.exists_mem_thetaSpace_of_periodic hc0 v hv_eq ω h_per
  -- A section `w` of the span whose theta function is `β • f` has `Λ w = β • ω`
  -- (`pullSections_eq_smul_of_theta`), so `β` is no unit.
  have h_nonunit (w : span O (range (coordSection a.hasThetaCoords.isLinearSystem))) (β : O)
      (h_eq : Λ w = β • ω) : ¬IsUnit β := fun hβ ↦
    hω ((smul_mem_iff_of_isUnit _ hβ).mp ⟨w, w.prop, h_eq⟩)
  -- `f ≠ 0`: otherwise `0` has the theta function `1 • f`
  have hf0 : f ≠ 0 := fun hf_zero ↦ h_nonunit 0 1
    (a.pullSections_eq_smul_of_theta hc0 v hv_eq ω hωf 0 1 (by simp [hf_zero])) isUnit_one
  -- By `exists_sections_of_translation_stable`, some `γ • f` comes from a `w` in the span of the
  -- coordinates that vanishes on no orbit of a field-valued point under the dual lattice.
  -- (`hw`: `w` has the theta function `γ • f`; `h_orbit`: it vanishes on no such orbit)
  obtain ⟨γ, hγ, w, hw, h_orbit⟩ := exists_sections_of_translation_stable a.uniformisation
    a.hasThetaCoords y.isThetaStructure.isUnit_card
    (fun b hb ↦ (a.exists_isTranslationLift_of_dualLattice b hb).left)
    (fun b hb ↦ (a.exists_isTranslationLift_of_dualLattice b hb).right)
    (fun j ↦ subset_span ⟨j, rfl⟩) (f := fun _ : Unit ↦ f) (fun _ ↦ hf) () hf0
  -- The valuation ring `O` contains `γ` or `γ⁻¹`.
  obtain ⟨β, hβ⟩ | ⟨β, hβ⟩ : IsLocalization.IsInteger O γ ∨ IsLocalization.IsInteger O γ⁻¹ :=
    ValuationRing.isInteger_or_isInteger O γ
  · -- `γ = β` lies in the maximal ideal, so `w` vanishes at the reductions of all the `expMap z`,
    -- in particular on the orbit of the reduction of `expMap 0`.
    have hw_β (i : D.dualTorsion) (z : W) (hz : a.θ z i ≠ 0) :
        (w () : y.lineBundle.H0 O).val i (.of ℂ) (atGeneric a.uniformisation.expMap z) =
          algebraMap O ℂ β * f z / a.θ z i := by rw [hw () i z hz, hβ]
    have h_eq : Λ (w ()) = β • ω :=
      a.pullSections_eq_smul_of_theta hc0 v hv_eq ω hωf (w ()) β hw_β
    obtain ⟨b, -, _j, i, h_ne⟩ := h_orbit _ (specMap (residue O) ≫ (a.uniformisation.expMap 0).left)
    refine h_ne ?_
    -- the translate of the reduction of `expMap 0 = 0` by `expMap b` is `[c]` of that of `v b`
    have h_point : (specMap (residue O) ≫ (a.uniformisation.expMap 0).left) ≫
          (translation (a.uniformisation.expMap b)).left =
        (specMap (residue O) ≫ (v b).left) ≫ (c • 𝟙 y.groupScheme).left := by
      simp [hv, ← Over.comp_left, comp_add, comp_nsmul]
    -- `β` reduces to `0` in the residue field
    have h_smul_zero :
        (β • ω).val i (CommRingCat.of (ResidueField O)) (specMap (residue O) ≫ (v b).left) = 0 := by
      simp [H0_smul, (residue_eq_zero_iff β).mpr (h_nonunit (w ()) β h_eq)]
    rw [h_point, ← h_smul_zero, ← h_eq]
    simp [Λ]
  · -- `γ⁻¹ = β`: then `β • w` has theta function `1 • f`, so `1` would be no unit.
    have hw_one (i : D.dualTorsion) (z : W) (hz : a.θ z i ≠ 0) :
        (β • w () : y.lineBundle.H0 O).val i (.of ℂ) (atGeneric a.uniformisation.expMap z) =
          algebraMap O ℂ 1 * f z / a.θ z i :=
      calc _ = algebraMap O ℂ β * (γ * f z / a.θ z i) := by
            simp [← hw () i z hz, H0_smul, atGeneric, ValuativeArc.genericPt_eq]
        _ = algebraMap O ℂ 1 * f z / a.θ z i := by
            rw [hβ, map_one, one_mul, ← mul_div_assoc, inv_mul_cancel_left₀ hγ]
    exact h_nonunit (β • w ()) 1
      (a.pullSections_eq_smul_of_theta hc0 v hv_eq ω hωf (β • w ()) 1 hw_one) isUnit_one

/-- Let `a` model `y` over `O` on a complex torus, `c ≠ 0`, `F` an enumeration of the sections
`z` with `c • z = 0`, and `M = [c]^* N` (`N = y.lineBundle`), which `h_transl` identifies with its
pull-backs along the translations by these sections. The trace of a section of `M`, the sum of these
pull-backs, is the pull-back along `[c]` of an `O`-linear combination of the coordinates of `N`. -/
lemma New.ThetaObject.TorusModel.sum_pullSections_translation_mem_map_span
    (a : y.TorusModel Y) {c : ℕ} (hc0 : c ≠ 0) {n : ℕ}
    (F : Fin n ≃ {z : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme // c • z = 0})
    (h_transl : ∀ i : Fin n, y.lineBundle.pull (c • 𝟙 y.groupScheme).left =
      (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).pull (translation (F i).val).left)
    (s : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O) :
    (∑ i : Fin n, pullSections (RingHom.id O) (by simp) (h_transl i)) s ∈
      Submodule.map (pullSections (RingHom.id O) (by simp) rfl)
        (span O (range (coordSection y.isProjEmbedding.isLinearSystem))) := by
  -- The trace is periodic along `z ↦ expMap (z / c)`: adding a period `l` there adds the
  -- `c`-torsion section `expMap (l / c)`, which permutes the terms of the sum.
  refine a.mem_map_span_of_periodic hc0 (fun z ↦ a.uniformisation.expMap ((c : ℂ)⁻¹ • z))
    (fun _ ↦ rfl) _ fun l hl z i ↦ ?_
  have hl_tors : c • a.uniformisation.expMap ((c : ℂ)⁻¹ • l) = 0 := by
    simpa [← cast_smul_eq_nsmul ℂ, hc0, a.uniformisation.eq_zero_iff, ← map_nsmul] using hl
  let shift : Equiv.Perm {t : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme // c • t = 0} :=
    (Equiv.addLeft (a.uniformisation.expMap ((c : ℂ)⁻¹ • l))).subtypeEquiv
      (by simp [smul_add, hl_tors])
  simp only [translation, LinearMap.coe_sum, Finset.sum_apply, AddSubmonoidClass.coe_finsetSum,
    pullSections_apply_coe]
  refine Fintype.sum_equiv (F.symm.permCongr shift) _ _ fun j ↦ ?_
  simp [atGeneric, add_assoc, shift, comp_add, ← Over.comp_left]

/-- Let `x` over `B` be the pull-back `hx` of `y`, with constant global functions on fibres, `M`
the pull-back of the line bundle along multiplication by `c`, and `Q` a lift of `hx` from sections
of `M` on `y` to those on `x`. If the pulled-back coordinates of `N ^ (c ^ 2)` span over `B`, a
`B`-linear map `T` that sends every `Q s` into a submodule `S` sends every section into `S`. -/
lemma apply_mem_of_forall_apply_sectionLift_mem (hx : x.IsPullbackAlong (Spec.map b) y)
    (h_cst : HasConstFunctions x.groupScheme.hom) (c : ℕ)
    (h_lin : (y.lineBundle.pow (c ^ 2)).IsLinearSystem)
    (h_span :
      span B (range (coordSection (X := x.groupScheme) (h_lin.pull hx.schemeMap.left))) = ⊤)
    (Q : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O →ₛₗ[b.hom]
      (x.lineBundle.pull (c • 𝟙 x.groupScheme).left).H0 B)
    (hQ : IsSectionLift (x.lineBundle.pull (c • 𝟙 x.groupScheme).left)
      (y.lineBundle.pull (c • 𝟙 y.groupScheme).left) hx.schemeMap.left Q)
    (T : (x.lineBundle.pull (c • 𝟙 x.groupScheme).left).H0 B →ₗ[B]
      (x.lineBundle.pull (c • 𝟙 x.groupScheme).left).H0 B)
    (S : Submodule B ((x.lineBundle.pull (c • 𝟙 x.groupScheme).left).H0 B))
    (hT : ∀ s : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O, T (Q s) ∈ S)
    (s : (x.lineBundle.pull (c • 𝟙 x.groupScheme).left).H0 B) : T s ∈ S := by
  -- Compare `M` with `N ^ (c ^ 2)`, which has the same class in `Pic`: by `Φ` over `O`, and back
  -- by `Θ` over `B`.
  have h_class : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).picClass =
      (y.lineBundle.pow (c ^ 2)).picClass.pull (Over.Hom.left (𝟙 y.groupScheme)) := by
    have h_parallelogram : y.lineBundle.picClass.ParallelogramLaw := y.hasClassLaws.1
    rw [Over.id_left, Pic.pull_id, picClass_pow, ← pull_nsmul_eq_sq_smul h_parallelogram c,
      Pic.pull_picClass]
  obtain ⟨Φ, hΦ⟩ := exists_isSectionLift (𝟙 y.groupScheme) h_class
  have hQΦ : IsSectionLift (x.lineBundle.pull (c • 𝟙 x.groupScheme).left)
      (y.lineBundle.pow (c ^ 2)) (hx.schemeMap.left ≫ Over.Hom.left (𝟙 y.groupScheme)) (Q ∘ Φ) :=
    hQ.comp hΦ
  obtain ⟨Θ, hΘ⟩ := exists_isSectionLift (𝟙 x.groupScheme)
    (L := x.lineBundle.pull (c • 𝟙 x.groupScheme).left) hQΦ.picClass_eq.symm
  -- Plain base change is `u • Θ ∘ Q ∘ Φ` for some `u`, so the monomials of degree `c ^ 2` on `x`,
  -- which span by `h_span`, lie in the image under `Θ` of the sections that `T` sends into `S`.
  obtain ⟨u, hu⟩ :=
    (isSectionLift_pullSections _ hx.schemeMap.w rfl).exists_eq_smul h_cst (hΘ.comp hQΦ)
  have h_coord_mem (j : Fin (c ^ 2) → D.dualTorsion) :
      coordSection (X := x.groupScheme) (h_lin.pull hx.schemeMap.left) j ∈ map Θ (comap T S) :=
    mem_of_eq_of_mem (hu (coordSection h_lin j))
      (smul_mem _ _ ⟨Q (Φ (coordSection h_lin j)), hT (Φ (coordSection h_lin j)), rfl⟩)
  have h_le : span B (range (coordSection (X := x.groupScheme) (h_lin.pull hx.schemeMap.left))) ≤
      map Θ (comap T S) :=
    span_le.mpr (range_subset_iff.mpr h_coord_mem)
  obtain ⟨t, ht, h_eq⟩ : Θ s ∈ map Θ (comap T S) := h_le (eq_top_iff'.mp h_span (Θ s))
  rwa [← hΘ.injective h_eq]

/-- Let `y` over `O` be modelled by `a` on a complex torus, and let `x` over a local ring `B` be the
pull-back of `y` along `b`, with global functions on `x.groupScheme` constant on fibres. Let `c ≠ 0`
be a unit in `B`, and suppose that the coordinates of the pull-back to `x` of `N ^ (c ^ 2)` span its
sections, where `N` is the line bundle of `y`. Then the coordinates of `x` span its sections over
`B`. -/
lemma New.ThetaObject.TorusModel.span_coordSection_eq_top_of_isPullbackAlong
    (a : y.TorusModel Y) [IsLocalRing B] (hx : x.IsPullbackAlong (Spec.map b) y)
    (h_cst : HasConstFunctions x.groupScheme.hom) {c : ℕ} (hc0 : c ≠ 0) (hc_unit : IsUnit (c : B))
    (h_span : span B (range (coordSection (X := x.groupScheme)
      ((a.hasThetaCoords.pow (c ^ 2)).isLinearSystem.pull hx.schemeMap.left))) = ⊤) :
    span B (range (coordSection x.isProjEmbedding.isLinearSystem)) = ⊤ := by
  -- The trace over the `c`-torsion sends the sections of `M x = [c]^* N` into `S x`, the image
  -- under `Λ x` (pull-back along `[c]`) of the span of the coordinates, and multiplies `Λ x σ` by
  -- the unit `c ^ (2 dim W)`; `Q` is the base change of sections from `y` to `x`.
  let M {T : Scheme} (x : ThetaObject X T) : LineBundle x.groupScheme.left D.dualTorsion :=
    x.lineBundle.pull (c • 𝟙 x.groupScheme).left
  let Λ {R : Type} [CommRing R] (x : ThetaObject X (Spec (CommRingCat.of R))) :
      x.lineBundle.H0 R →ₗ[R] (M x).H0 R := pullSections (.id R) (by simp) (refl (M x))
  let S {R : Type} [CommRing R] (x : ThetaObject X (Spec (CommRingCat.of R))) :
      Submodule R ((M x).H0 R) :=
    map (Λ x) (span R (range (coordSection x.isProjEmbedding.isLinearSystem)))
  have hM_pull : M x = (M y).pull hx.schemeMap.left := by
    simp [M, hx.lineBundle_eq_pull, ← pull_comp _, hx.isGroupBaseChange.nsmul_id_comp,
      ← Over.comp_left]
  let Q : (M y).H0 O →ₛₗ[b.hom] (M x).H0 B := pullSections _ hx.schemeMap.w hM_pull
  -- Enumerate the `c`-torsion sections over `O` by `F`. The trace `trace j` is the sum of the
  -- translations by their images under a homomorphism `j`.
  let Tors : Type := {z : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme // c • z = 0}
  have h_card : Nat.card Tors = c ^ (Module.finrank ℂ W * 2) := a.uniformisation.card_torsion hc0
  obtain ⟨F⟩ : Nonempty (Fin (Nat.card Tors) ≃ Tors) :=
    ⟨(equivFinOfCardPos (h_card.trans_ne (pow_ne_zero _ hc0))).symm⟩
  -- `M x` is invariant under translation by the image of a `c`-torsion section.
  have h_transl {R : Type} [CommRing R] {x : ThetaObject X (Spec (CommRingCat.of R))}
      (j : (𝟙_ _ ⟶ y.groupScheme) →+ (𝟙_ _ ⟶ x.groupScheme)) (i : Fin (Nat.card Tors)) :
      M x = (M x).pull (translation (j (F i).val)).left := by
    simp [M, ← pull_comp _, ← comp_nsmul _, (F i).prop, ← Over.comp_left, comp_nsmul, ← map_nsmul]
  let trace {R : Type} [CommRing R] {x : ThetaObject X (Spec (CommRingCat.of R))}
      (j : (𝟙_ _ ⟶ y.groupScheme) →+ (𝟙_ _ ⟶ x.groupScheme)) : (M x).H0 R →ₗ[R] (M x).H0 R :=
    ∑ i, pullSections (.id R) (by simp) (h_transl j i)
  -- Over `O`, a trace lies in `S y`; base change along `hx.schemeMap` maps `S y` into `S x` and
  -- commutes with the trace.
  have h_trace (s : (M y).H0 O) : trace (AddMonoidHom.id _) s ∈ S y :=
    a.sum_pullSections_translation_mem_map_span hc0 F (h_transl (AddMonoidHom.id _)) s
  have hQS : S y ≤ comap Q (S x) := by
    refine (map_span_le ..).mpr (forall_mem_range.mpr fun j ↦
      ⟨coordSection x.isProjEmbedding.isLinearSystem j, subset_span ⟨j, rfl⟩, ?_⟩)
    ext
    simp [Λ, Q, hx.isGroupBaseChange.nsmul_id_comp, coordSection, hx.lineBundle_eq_pull]
  have h_comm (s : (M y).H0 O) :
      trace hx.isGroupBaseChange.pullSection (Q s) = Q (trace (AddMonoidHom.id _) s) := by
    ext
    simp [Q, trace, hx.isGroupBaseChange.translation_comp]
  refine eq_top_iff'.mpr fun σ ↦ ?_
  -- By `h_span` (with `h_cst`, `h_comm`, `hQS`, `h_trace`), every trace over `B` lies in `S x`;
  -- take that of `Λ x σ`.
  obtain ⟨w, hw, hws⟩ : trace hx.isGroupBaseChange.pullSection (Λ x σ) ∈ S x :=
    apply_mem_of_forall_apply_sectionLift_mem hx h_cst c
      (a.hasThetaCoords.pow (c ^ 2)).isLinearSystem h_span Q
      (isSectionLift_pullSections _ hx.schemeMap.w hM_pull) _ (S x)
      (fun s ↦ mem_of_eq_of_mem (h_comm s) (hQS (h_trace s))) (Λ x σ)
  -- `Λ x σ` is invariant under `c`-torsion translations, and `Λ x` is injective because `[c]` is
  -- an isogeny (finite, flat, surjective). Hence `w = c ^ (2 dim W) • σ`, a unit multiple of `σ`.
  have h_isog : IsIsogeny (c • 𝟙 x.groupScheme) :=
    mod_cast x.isIsogeny_smul_id (cast_ne_zero.mpr hc0)
  have hΛ_lift : IsSectionLift (M x) x.lineBundle (c • 𝟙 x.groupScheme).left (Λ x) :=
    isSectionLift_pullSections ..
  have hwσ : w = (c : B) ^ (Module.finrank ℂ W * 2) • σ := by
    refine hΛ_lift.injective (hws.trans ?_)
    ext
    simp [trace, Λ, ← comp_nsmul _, (F _).prop, h_card, ← Over.comp_left, comp_nsmul, ← map_nsmul,
      H0_smul]
  rwa [hwσ, SetLike.mem_coe, smul_mem_iff_of_isUnit _ (hc_unit.pow _)] at hw

/-- Rigidity of geometric fibres: let `O` be a valuation ring with fraction field ℂ, and `a` a model
of the `O`-point `y` on the complex torus of `Y` (a uniformisation of its group scheme compatible
with the `𝓞 E`-action, level points and theta coordinates). The pull-back `x₀` of `y` along
`χ : O →+* k`, `k` algebraically closed, satisfies `HasSpanningCoords`: on its pull-backs to
noetherian local rings, global functions are constant on fibres and the coordinates span the
sections. A case of the spanning of the sections of an ample bundle by theta functions. -/
lemma New.ThetaObject.TorusModel.hasSpanningCoords_of_specMap_comp_eq {E O W : Type} [Field E]
    [CMBase E] [CommRing O] [ValuativeArc O] [FinComplexSpace W] {D : PEL E} {Z : Scheme}
    {τ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))} {X : ThetaFamily D Z τ}
    {y : ThetaObject X (Spec ⟨O⟩)} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ}
    {Y : ThetaTori.PeriodMap D g ℓ W} (a : y.TorusModel Y) {k : Type}
    [Field k] [IsAlgClosed k] (χ : O →+* k) {x₀ : ThetaObject X (Spec (CommRingCat.of k))}
    (hχ : specMap χ ≫ y = x₀) : x₀.HasSpanningCoords := by
  -- Let `x` over `B` be a pull-back of the fibre `x₀` over `k`. Global functions on `x` are
  -- constant on fibres because `x₀` lives over a field. Take `c` large and non-zero in `k`; by
  -- Serre's theorem the coordinates of `N ^ (c ^ 2)` span on `x`, and the trace over the
  -- `c`-torsion then shows that the coordinates of `N` span.
  intro B inst_ring inst_local inst_noetherian x b hx₀
  obtain ⟨ϕ, rfl⟩ : ∃ ϕ : CommRingCat.of k ⟶ CommRingCat.of B, Spec.map ϕ = b := map_surjective b
  have hx : x.IsPullbackAlong (Spec.map (CommRingCat.ofHom χ ≫ ϕ)) y := by
    change Spec.map (CommRingCat.ofHom χ ≫ ϕ) ≫ y = x
    rwa [Spec.map_comp_assoc, hχ]
  have h_cst : HasConstFunctions x.groupScheme.hom :=
    hasConstFunctions_of_isPullback hx₀.isGroupBaseChange.isPullback
  -- Serre's theorem: for `n ≥ m` the monomials of degree `n` in the coordinates span `H⁰(N ^ n)`
  obtain ⟨m, h_serre⟩ :
      ∃ m : ℕ, ∀ n ≥ m, ∀ h : ((x₀.lineBundle.pull hx₀.schemeMap.left).pow n).IsLinearSystem,
        span B (range (coordSection (X := x.groupScheme) h)) = ⊤ :=
    (eventually_span_coordSection x.groupScheme x₀.isProjEmbedding
      hx₀.isGroupBaseChange.isPullback).exists_forall_of_atTop
  -- `m + 1` and `m + 2` differ by `1`, so they are not both zero in `k`
  obtain ⟨c, hmc, hc⟩ : ∃ c > m, (c : k) ≠ 0 := by
    by_cases h_succ : ((m + 1 : ℕ) : k) = 0
    · refine ⟨m + 2, by omega, fun h_two ↦ one_ne_zero (α := k) ?_⟩
      push_cast at h_two h_succ
      linear_combination h_two - h_succ
    · exact ⟨m + 1, by omega, h_succ⟩
  -- the bundle `N ^ (c ^ 2)` of `y`, pulled back to `x`, is the one in Serre's theorem
  have h_pow_eq : (x₀.lineBundle.pull hx₀.schemeMap.left).pow (c ^ 2) =
      (y.lineBundle.pow (c ^ 2)).pull hx.schemeMap.left := by
    rw [← hx₀.lineBundle_eq_pull, hx.lineBundle_pow_eq_pull]
  have h_span : ∀ h : ((y.lineBundle.pow (c ^ 2)).pull hx.schemeMap.left).IsLinearSystem,
      span B (range (coordSection (X := x.groupScheme) h)) = ⊤ := by
    rw [← h_pow_eq]
    exact h_serre (c ^ 2) (by nlinarith)
  -- `c` is a unit in `k`, hence in `B`
  have hc_unit : IsUnit (c : B) := by simpa using hc.isUnit.map ϕ.hom
  exact ⟨h_cst, a.span_coordSection_eq_top_of_isPullbackAlong hx h_cst hmc.ne_zero hc_unit
    (h_span ((a.hasThetaCoords.pow (c ^ 2)).isLinearSystem.pull hx.schemeMap.left))⟩

end RigidFibres

/-! ## The universal family, its fibre powers and points of linear data -/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.NumberField _root_.GRHReadable.New.Variety _root_.GRHReadable.New.ThetaFamily _root_.Submodule _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.ThetaObject _root_.CategoryTheory.Obj _root_.CategoryTheory.Over _root_.Fintype _root_.nonZeroDivisors _root_.GRHReadable.New.ThetaObject.TorusModel _root_.GRHReadable.New.ValuativeArc _root_.GRHReadable.New.ThetaTori _root_.GRHReadable.New.Variety.ModuliPoint _root_.GRHReadable.Function _root_.Function

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMBase E]

variable {D : PEL E} {R : Subalgebra (𝓞 E) E} {κ : Sort _} {ν : ℕ} [Finite κ]
  {T Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O] {U : UniversalFamily D R} {𝔪 : (𝓞 E)⁰}
  {y : ThetaObject X T} {Q : κ → (𝟙_ (Over T) ⟶ y.groupScheme)} {a : ModuliPoint E D.Index ν}

/-! ### Fibre powers and the points of linear data -/

/-- Two T-points of the κ-fold fibre power of `X.total` are equal if and only if they have the same
image in the base Z and the same projection to `X.total` for every i in κ. -/
lemma fibrePower_ext_iff {t t' : T ⟶ (X.fibrePower κ).left} :
    t = t' ↔
      t ≫ (X.fibrePower κ).hom = t' ≫ (X.fibrePower κ).hom ∧ ∀ i : κ, t ≫ proj i = t' ≫ proj i := by
  refine ⟨fun h ↦ by simp [h], ?_⟩
  rintro ⟨h_hom, h_proj⟩
  -- Maps with the same base point are maps over the base into a product, which agree when all
  -- their projections agree.
  have h_over :
      (homMk t h_hom : Over.mk (t' ≫ (X.fibrePower κ).hom) ⟶ X.fibrePower κ) = homMk t' :=
    Pi.hom_ext _ _ fun i ↦ OverMorphism.ext (by simpa using h_proj i)
  exact congrArg (fun f ↦ f.left) h_over

variable {t : Spec ⟨O⟩ ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}
  {b : ModuliPoint E D.Index ν} {J : Sort _} [Finite J] {γ : J → (𝓞 E)⁰ × GUPlus E D.Index}
  {s : Spec (CommRingCat.of ℂ) ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}
  {u : Spec (CommRingCat.of ℂ) ⟶ (U.family.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}

/-- A matrix over the finite adeles that sends every vector with entries in Ô to a vector with
entries in Ô has its entries in Ô. Vectors with entries in Ô are those whose class in the torsion
module (𝔸f / Ô)ⁿ is zero. -/
lemma mem_Ô_of_torsionClass_mulVec_eq_zero {n : Type} [Fintype n] [DecidableEq n]
    {l : Matrix n n (𝔸f E)}
    (h_zero : ∀ y : n → 𝔸f E, torsionClass y = 0 → torsionClass (l *ᵥ y) = 0) (i j : n) :
    l i j ∈ Ô E := by
  -- Apply `l` to the `j`-th standard basis vector.
  simpa using torsionClass_eq_zero.mp (h_zero (Pi.single j 1)
    (torsionClass_eq_zero.mpr fun k ↦ by simp [Pi.single_apply, ite_mem])) i

/-- Let `k` be an adelic similitude (a member of `GU`) with integral entries and integral inverse,
and `𝔞` a non-zero integer of E. If `k` fixes the class in (𝔸f / Ô)ⁿ of every vector whose class is
killed by `𝔞`, then `k` is congruent to 1 modulo `𝔞`: it lies in the level group `levelGU n 𝔞`. -/
lemma mem_levelGU_of_torsionClass_mulVec_eq {n : Type} [Fintype n] [DecidableEq n]
    {k : GL n (𝔸f E)} {𝔞 : 𝓞 E} (h𝔞 : 𝔞 ≠ 0) (h_sim : k ∈ GU E n) (h_int : k ∈ intGL n (Ô E))
    (h_fix : ∀ y : n → 𝔸f E, 𝔞 • torsionClass y = 0 → torsionClass (k.val *ᵥ y) = torsionClass y) :
    k ∈ levelGU n 𝔞 := by
  refine ⟨h_sim, h_int, fun i j ↦ mem_span_singleton_iff_exists_mul.mpr ?_⟩
  -- Test `h_fix` on the vector `y = 𝔞⁻¹ e_j`, whose class is killed by `𝔞`: the difference
  -- `k y - y = 𝔞⁻¹ (k - 1) e_j` is integral.
  let y : n → 𝔸f E := Pi.single j ((isUnit_algebraMap_finAdele h𝔞).unit⁻¹ : (𝔸f E)ˣ)
  have hy : 𝔞 • torsionClass y = 0 := by
    rw [← map_smul, torsionClass_eq_zero]
    simp [y, ite_mem, Algebra.smul_def, Pi.single_apply]
  refine ⟨(k.val *ᵥ y) i - y i, torsionClass_eq_iff.mp (h_fix y hy) i, ?_⟩
  simp [y, mul_sub, mul_left_comm, Matrix.one_apply, Pi.single_apply]

/-- A matrix `k` in the level group `levelGU n 𝔞`, congruent to 1 modulo `𝔞`, fixes the class in
(𝔸f / Ô)ⁿ of every vector whose class is killed by `𝔞`. -/
lemma torsionClass_mulVec_eq_of_mem_levelGU {n : Type} [Fintype n] [DecidableEq n]
    {k : GL n (𝔸f E)} {𝔞 : 𝓞 E} (hk : k ∈ levelGU n 𝔞) {y : n → 𝔸f E}
    (hy : 𝔞 • torsionClass y = 0) :
    torsionClass (k.val *ᵥ y) = torsionClass y := by
  obtain ⟨-, -, hk_cong⟩ := hk
  -- Write `k = 𝔞 • M + 1` with `M` integral; then `k y = M (𝔞 • y) + y`, and `𝔞 • y` is integral.
  have h_entry : ∀ i j : n, ∃ c ∈ Ô E, (k.val - 1) i j = algebraMap (𝓞 E) (𝔸f E) 𝔞 * c :=
    fun i j ↦ mem_span_singleton_iff_exists_mul.mp (hk_cong i j)
  choose M hM_int hM_eq using h_entry
  have hk_eq : k.val = 𝔞 • Matrix.of M + 1 := eq_add_of_sub_eq (Matrix.ext hM_eq)
  have hy_int : torsionClass (𝔞 • y) = 0 := by rwa [map_smul]
  rw [hk_eq, add_mulVec, smul_mulVec, ← mulVec_smul, map_add,
    torsionClass_mulVec_eq_zero (h := Matrix.of M) hM_int hy_int, zero_add, one_mulVec]

/-- The polarisation form of the PEL data D determines its matrix: matrices β, β' over E with the
same polarisation form are equal. The proof compares the forms on the vectors c eⱼ and (ξ⁻¹)* eᵢ,
and uses that the trace form of E is non-degenerate and that ξ ≠ 0. -/
lemma eq_of_polarisationForm_eq {β β' : Matrix D.Index D.Index E}
    (h_form : ∀ y w : RealVectors E D.Index,
      polarisationForm D β y w = polarisationForm D β' y w) :
    β = β' := by
  have hξ : D.ξ ≠ 0 := fun hξ_zero ↦ by
    simpa [hξ_zero] using D.xi_im_pos_and_re_eq_zero v₀
  ext i j
  refine sub_eq_zero.mp ((traceForm_nondegenerate ℚ E).1 (β i j - β' i j) fun c ↦ ?_)
  simpa [hξ, mul_assoc, mul_comm c, sub_eq_zero] using
    h_form (toRealVectors (Pi.single j c)) (toRealVectors (Pi.single i (star D.ξ⁻¹)))

/-- One direction of `New.ThetaFamily.IsPointOf.eq_iff`: if z in GL_n(E) is an isomorphism of level
K(𝔑) ∩ K(𝔪) from a to b (`b.frame⁻¹ * toFinGL z * a.frame` in both level groups, `ratConj z` taking
a's reflection to b's, `m'.π` equal on z·(a.markedPoint i) and b.markedPoint i) for the torus models
m of x and m' of x', then x = x' and the two models give the same points of the family at the
𝔪-torsion classes and at the marked vectors. -/
lemma ThetaObject.TorusModel.eq_and_comp_toFamily_eq_of_mem_levelGU
    {x x' : ThetaObject X (Spec (CommRingCat.of ℂ))} {V V' : Type} [FinComplexSpace V]
    [FinComplexSpace V'] {Y : PeriodMap D a.frame a.reflection V}
    {Y' : PeriodMap D b.frame b.reflection V'} (m : TorusModel x Y) (m' : TorusModel x' Y')
    {z : GL D.Index E} (h𝔑 : b.frame⁻¹ * toFinGL z * a.frame ∈ levelGU D.Index D.level)
    (h𝔪 : b.frame⁻¹ * toFinGL z * a.frame ∈ levelGU D.Index 𝔪)
      (hz : ratConj z a.reflection = b.reflection)
    (hP : ∀ i : Fin ν, m'.π (realVecAction z (a.markedPoint i)) = m'.π (b.markedPoint i)) :
    x = x' ∧
      (∀ s : AdelicTorsion E D.Index, (𝔪 : 𝓞 E) • s = 0 →
        (m.fullStructure.torsionPoint s).left ≫ x.toFamily.left =
          (m'.fullStructure.torsionPoint s).left ≫ x'.toFamily.left) ∧
      ∀ i : Fin ν,
        (m.π (a.markedPoint i)).left ≫ x.toFamily.left = (m'.π (b.markedPoint i)).left ≫
          x'.toFamily.left := by
  -- An isomorphism z of level K(𝔑) gives a map ψ of multiplier 1 that acts on torsion classes by
  -- the matrix `b.frame⁻¹ z a.frame`.
  have ⟨_, hk_intGL, _⟩ := h𝔑
  obtain ⟨h_base, ψ, hψ_isog, hψ_lin, h_cls, h_ev, hπ⟩ :=
    exists_isogeny z hz m m' rfl hk_intGL.isIntMatrix (levelGU.isScalarFrame_inv_one h𝔑)
  -- A matrix congruent to 1 modulo 𝔞 acts trivially on the 𝔞-torsion.
  have h_tors {𝔞 : 𝓞 E} (hk : b.frame⁻¹ * toFinGL z * a.frame ∈ levelGU D.Index 𝔞) :
      ∀ s ∈ torsionBy (𝓞 E) (AdelicTorsion E D.Index) 𝔞,
        m.fullStructure.torsionPoint s ≫ ψ = m'.fullStructure.torsionPoint s := by
    rintro ⟨y⟩ (hy : 𝔞 • torsionClass y = 0)
    change m.fullStructure.torsionPoint (torsionClass y) ≫ ψ =
      m'.fullStructure.torsionPoint (torsionClass y)
    rw [h_ev, torsionClass_mulVec_eq_of_mem_levelGU hk hy]
  -- ψ respects the pairing (its multiplier is 1) and the level points, so by rigidity it lies
  -- over the family.
  have h_pair : ∀ ⦃S : Over (Spec (CommRingCat.of ℂ))⦄ (y w : S ⟶ x.groupScheme),
      x.lineBundle.picClass.pairing y w = x'.lineBundle.picClass.pairing (y ≫ ψ) (w ≫ ψ) := by
    simp [← pairing_comp, h_cls]
  have h_level_pts : ∀ l : D.levelTorsion, x.levelPoints l ≫ ψ = x'.levelPoints l := fun l ↦ by
    rw [m.fullStructure.levelPoints_eq, m'.fullStructure.levelPoints_eq, h_tors h𝔑 _ l.prop]
  obtain ⟨hx, hp⟩ : x = x' ∧ ψ.left ≫ x'.toFamily.left = x.toFamily.left :=
    (m.hasSpanningCoords_of_specMap_comp_eq (RingHom.id ℂ)
      (by simp [specMap])).eq_and_comp_toFamily_eq_of_hom (Category.id_comp _)
      h_base.symm ψ h_pair h_level_pts
  -- The torsion points and the marked points of the two models now agree in the family.
  exact ⟨hx, fun s hs ↦ by rw [← hp, ← comp_left_assoc, h_tors h𝔪 s hs],
    fun i ↦ by rw [← hp, ← comp_left_assoc, hπ, hP]⟩

namespace Variety.UniversalFamily

/-! ### Closures of graphs, smoothness and density -/

/-- The abelian scheme of a theta family is projective over the base, by its embedding. -/
instance instHasProjEmbeddingHomSchemeTotal : HasProjEmbedding X.total.hom := ⟨X.embeds⟩

end Variety.UniversalFamily


end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.IntegralModel.BallImmersion
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.IsGroupBaseChange end GRHReadable.New.IsGroupBaseChange
namespace GRHReadable.New.ThetaObject end GRHReadable.New.ThetaObject
namespace GRHReadable.New.ThetaObject.TorusModel end GRHReadable.New.ThetaObject.TorusModel
namespace GRHReadable.New.Variety.ModuliPoint end GRHReadable.New.Variety.ModuliPoint
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Balls immerse; holomorphy, arcs and complex points of the covers

This file gives a local and global description of the covers
`New.Variety.UniversalFamily.GraphClosure`. These are reduced closures `C.scheme` of the complex
points `C.point a`. Here `a = (x, ℓ, P)` (`New.Variety.ModuliPoint`) is an adelic frame, a
reflection (1 on a line, −1 on a complement) and marked vectors.

* `New.Variety.AnalyticFamily.isHolomorphicImmersionAt_of_holomorphicAt`: let the objects `x b'`
  have models of the tori of an analytic family. Let `b` be in its domain. Suppose the uniformised
  points are holomorphic at `(b, z)` for every `z`. Then `x` is a holomorphic immersion at `b`.
* `New.Variety.ModuliPoint.exists_finite_analyticFamily_isLevelIso`: at each nonzero level, finitely
  many analytic families reach every point up to isomorphism.
* `New.Variety.UniversalFamily.isHolomorphicImmersionAt_datumPoint`,
  `New.Variety.UniversalFamily.GraphClosure.holomorphicAt_point`: the points of an analytic family
  depend holomorphically, and immersively, on the parameter.
* `New.Variety.UniversalFamily.GraphClosure.exists_arc`,
  `New.Variety.UniversalFamily.GraphClosure.exists_arc_centre_eq`: every point of `C.scheme`, and
  every complex point, is the centre of an arc of objects.
* `New.Variety.UniversalFamily.GraphClosure.point_surjective`: suppose some map `c` sends each
  `C.point a` to `U.datumPoint 1 a`. Then every complex point of `C.scheme` is some `C.point a`.

`New.HolomorphicAt φ w` says that regular functions pull back along `φ` to functions analytic at
`w`.

Notions from other files:
* `New.Variety.AnalyticFamily`: tori with a fixed frame over a domain `f.domain` in ℂⁿ⁻¹, with
  period maps `Q_b` analytic in `b`; the derivative of `Q` along `v` is ℂ-linear for the complex
  structure given by `Q_b` only if `v = 0` (`eq_zero_of_linear`).
* `New.Variety.ModuliPoint.act`: `a.act g α = (x g, ℓ, α i • P i)` for `a = (x, ℓ, P)`.
* `New.Variety.UniversalFamily.datumPoint`: for `a = (x, ℓ, P)`, a chosen complex point over `R` of
  the fibre power of the family: an object modelled on `(x, ℓ)`, with its non-zero `𝔪`-torsion
  points and the points `P`.

## Relation to the literature

Known; see `Lib.Shimura.IntegralModel.TowerExistence` and `Lib.Shimura.ThetaModuli.UniversalFamily`
for sources.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Over _root_.CategoryTheory.Over.OverMorphism _root_.AlgebraicGeometry _root_.NumberField _root_.IsLocalRing _root_.GRHReadable.New.ThetaObject _root_.CategoryTheory.Obj _root_.GRHReadable.New.ThetaObject.TorusModel _root_.Filter _root_.Cardinal _root_.GRHReadable.New.IsGroupBaseChange _root_.AlgebraicGeometry.LocallyOfFiniteType _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Submodule _root_.GRHReadable.New.Variety.ModuliPoint

variable {E : Type} [Field E] [CMBase E] {D : PEL E}
  {R : Subalgebra (𝓞 E) E} {ν : ℕ} [NeZero ν] {U : UniversalFamily D R} {J : Type} [Finite J]
  {γ : J → nonZeroDivisors (𝓞 E) × GUPlus E D.Index}

/-- For `𝔪 ≠ 0` there are finitely many analytic families `f k`, `k : κ`, with this property: every
point `a : ModuliPoint E D.Index ν` is isomorphic at level `levelGU D.Index 𝔪`, by some
`z : GL D.Index E`, to a point `(f k).ballPoint 0 p` (the member of `f k` at `p.1`, with marked
points `p.2`) with `p.1` in the domain of `f k`. -/
lemma ModuliPoint.exists_finite_analyticFamily_isLevelIso (D : PEL E) (ν : ℕ) {𝔪 : 𝓞 E}
    (h𝔪 : 𝔪 ≠ 0) :
    ∃ (κ : Type) (f : κ → AnalyticFamily D),
      Finite κ ∧
      ∀ a : ModuliPoint E D.Index ν, ∃ k : κ, ∃ p ∈ (f k).domain.1 ×ˢ .univ, ∃ z : GL D.Index E,
        a.IsLevelIso (levelGU D.Index 𝔪) z ((f k).ballPoint 0 p) := by
  -- Index by the double cosets of the frames `a.frame`, and take the ball at a chosen point of
  -- each.
  let φ (a : ModuliPoint E D.Index ν) :
      DoubleCoset.Quotient
        ((toFinGL : GL D.Index E →* GL D.Index (𝔸f E)).range : Set (GL D.Index (𝔸f E)))
        (levelGU D.Index 𝔪 : Set (GL D.Index (𝔸f E))) :=
    DoubleCoset.mk toFinGL.range (levelGU D.Index 𝔪) a.frame
  -- For each coset `c`, a family through its chosen point meets every point with that frame.
  choose f hf using fun c : range φ ↦ exists_isBallFamily (rangeSplitting φ c)
  -- Signed frames meet finitely many double cosets.
  have h_finite : (range φ).Finite := by
    exact (finite_isSignedFrame_classes (isOpen_congruenceGL_span h𝔪)).subset <|
      range_subset_iff.mpr fun a ↦ ⟨a.frame, ⟨a.reflection, a.isSignedFrame⟩, rfl⟩
  refine ⟨range φ, f, h_finite, fun a ↦ ?_⟩
  -- The chosen point of the coset of `a` has the frame `toFinGL z * a.frame * k`; move `a` there.
  let c : range φ := ⟨φ a, a, rfl⟩
  obtain ⟨-, ⟨z, rfl⟩, k, hk, hz⟩ := (DoubleCoset.eq ..).mp (apply_rangeSplitting φ c).symm
  obtain ⟨hk_GU, -⟩ := Subgroup.mem_inf.mp hk
  let a' : ModuliPoint E D.Index ν :=
    { frame := toFinGL z * a.frame * k
      reflection := ratConj z a.reflection
      markedPoint := realVecAction z ∘ a.markedPoint
      isSignedFrame := a.isSignedFrame.mul z hk_GU
      isReflection := a.isReflection.conj _ }
  obtain ⟨p, hp, h_pt⟩ := (hf c).exists_ballPoint_eq a' hz.symm
  refine ⟨c, p, hp, z, ?_⟩
  -- `z` carries `a` to `a'`, with level part `k⁻¹`.
  rw [h_pt]
  simpa [a', isLevelIso_iff, mul_assoc]

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.UniversalFamily
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.ProjSpace end GRHReadable.New.ProjSpace
namespace GRHReadable.New.ThetaObject end GRHReadable.New.ThetaObject
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.ThetaTori.PeriodMap end GRHReadable.New.ThetaTori.PeriodMap
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Existence of the universal theta family over a smooth projective base

`New.Variety.ThetaNull.nonempty_universalFamily` shows, when `R` is a localization of `𝓞 E` at a
submonoid of non-zero-divisors and every maximal ideal of `R` lies over a good prime for `D`
(`IsGoodOver D R`), that the type `New.Variety.UniversalFamily D R` of universal objects is
nonempty. A universal object is a family of theta-embedded abelian schemes for the PEL data `D`
(`New.ThetaFamily`) over a projective `R`-scheme that is smooth of relative dimension
`card D.Index - 1`. Its fibres at a dense set of complex points are the theta tori
(`New.ThetaTori.ThetaTorus`) of all analytic families (`New.Variety.AnalyticFamily`). Its
uniformisations are holomorphic in the parameter and in the fibre.

The base is the reduced closure of the theta coordinates of the level points in a product of
projective spaces. `New.Variety.exists_thetaFamily_of_points` puts a family on it, using good
reduction at the level points. Smoothness comes from the immersion of the balls and the tangent
bound.

Notions from other files:
* `New.ThetaObject.TorusModel`: a model of a fibre of the family on the complex torus of a polarised
  period map, with its uniformisation and its theta functions `θ`.
* `LineBundle.IsHomogeneousCoords L t v`: `v` are homogeneous coordinates of the point `t` for `L`:
  `t` lies in the chart `j` of `L` exactly when `v j` is a unit, and there the transition function
  to the chart `k` is `v k / v j`. For a linear system (`IsLinearSystem`), the transition functions
  are regular on the charts and give homogeneous coordinates.
* `ReducedClosure`: the reduced Zariski closure `W` of a family of tuples of complex points in a
  product of schemes, with its complex points `point a`, which are dense.
* `PEL.IsGoodAt D w`: the prime `w` of `𝓞 E` is good for the data `D`: it contains neither
  `D.paddedNorm` nor the order of `D.dualTorsion`, and it contains a prime number `p` and `D.β - b`
  for an integer `b` with `D.β - b` coprime to `star D.β - b`, and two further conditions hold
  (see its definition).

## Relation to the literature

Known result: Moduli of abelian varieties by theta values via theta-null embedding and universal
family. Here the base is the closure of the theta values at the level points of PEL tori, not a
locus cut out by quartic relations; the family on it comes from
`New.Variety.exists_thetaFamily_of_points`. Source: D. Mumford, On the equations defining abelian
varieties II, Invent. Math. 3 (1967) 75-135; theta groups in part I, Invent. Math. 1 (1966) 287-354.
-/

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.NumberField _root_.IsLocalRing _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.New _root_.GRHReadable.New.ThetaObject _root_.CategoryTheory.Obj _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.ThetaTori _root_.CategoryTheory.Over _root_.GRHReadable.New.ProjSpace _root_.FaithfulSMul _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.NumberField.Ideal _root_.IsPrime _root_.Ideal.IsPrime _root_.GRHReadable.New.ThetaTori.PeriodMap _root_.And

noncomputable section

namespace New.Variety.ThetaNull

/-- The charts of the bundles `c l`, for `l` in `D.dualTorsion` seen inside the larger
`D.levelTorsion` that indexes the level points, cover the point `t` in the pattern of the largest
theta constants: for each `s` there is `o` such that `t` lands in the chart `k` of `c l` whenever
`l + k` is `o`, `-o` or `s - o`. -/
def HasPeakCharts {E : Type} [Field E] [CMBase E] {D : PEL E} {S : Scheme} {A : CommRingCat}
    (c : D.levelTorsion → LineBundle S D.dualTorsion) (t : Spec A ⟶ S) : Prop :=
  ∀ s : D.dualTorsion, ∃ o : D.dualTorsion, ∀ l k : D.dualTorsion,
    l + k ∈ [o, -o, s - o] → LandsIn t ((c ⟨l, D.dualTorsion_le_levelTorsion l.property⟩).opens k)

end New.Variety.ThetaNull

end
end GRHReadable
end


