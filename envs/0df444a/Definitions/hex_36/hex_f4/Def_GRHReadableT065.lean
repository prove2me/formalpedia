-- Prove2me | Definitions.hex_36.hex_f4.Def_GRHReadableT065
-- name    : GRHReadableT065
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:21:34.275854+00:00
-- url     : https://prove2.me/theorems/36f47941-07a9-5cfd-a21d-4a36635d853b
-- title:
--   Definitions bundle GRHReadableT065 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 125 declarations of that development: 33 definitions, 7 inductive types or structures, 4 instances and 81 theorems. The definitions and types are `GRHReadable.New.Filling.BesselCoord`, `GRHReadable.New.Filling.IsBoxPartitionOfUnity`, `GRHReadable.New.Filling.besselDegree`, `GRHReadable.New.Filling.besselFn`, `GRHReadable.New.Filling.besselKernel`, `GRHReadable.New.Filling.frameScaleProd`, `GRHReadable.New.Filling.reducedImage`, `GRHReadable.New.Floors.Gauge`, `GRHReadable.New.Floors.Gauge.closeMass`, `GRHReadable.New.Floors.Gauge.cutSquare`, `GRHReadable.New.Floors.Gauge.positionsOfSize`, `GRHReadable.New.Floors.PlaceData.IsNear`, `GRHReadable.New.Floors.PlaceData.IsPairingKernel`, `GRHReadable.New.Floors.PlaceData.IsStable`, `GRHReadable.New.Floors.PlaceData.deepModulus`, `GRHReadable.New.Floors.PlaceData.depth`, `GRHReadable.New.Floors.PlaceData.depthWeight`, `GRHReadable.New.Floors.PlaceData.floorModulus`, `GRHReadable.New.Floors.PlaceData.invDepthWeight`, `GRHReadable.New.Floors.PlaceData.partialCorrelation`, `GRHReadable.New.Floors.PlaceData.stableProducts`, `GRHReadable.New.Floors.PlaceData.weightedSquare`, `GRHReadable.New.Floors.PlaceData.weightedSquareSum`, `GRHReadable.New.Floors.RealPlaceSizes`, `GRHReadable.New.Floors.cellLaw`, `GRHReadable.New.Floors.complexBasis`, `GRHReadable.New.Floors.dualPoint`, `GRHReadable.New.Floors.frameCorrelation`, `GRHReadable.New.Floors.hyperboloidMeasure`, `GRHReadable.New.Floors.hyperboloidPoint`, `GRHReadable.New.Floors.sectionPoint`, `GRHReadable.New.Floors.skewOfLevel`, `GRHReadable.New.IsDetectingFamily`, `GRHReadable.New.IsKInvariantForm`, `GRHReadable.New.OscillatorPair`, `GRHReadable.New.OscillatorRep`, `GRHReadable.New.TestFunction`, `GRHReadable.New.TestFunction.translate`, `GRHReadable.New.heckePolyEval`, `GRHReadable.New.wordWeight`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Reduction.FirstMinimumShortBases`, `Lib.Adelic.TraceFormula.TestFunction`, `Lib.DiscreteSeries.Bruhat.ComplexPlace`, `Lib.DiscreteSeries.Bruhat.FloorFibre`, `Lib.DiscreteSeries.Bruhat.FloorMeasures`, `Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction`, `Lib.DiscreteSeries.FlenstedJensen.RightDerivatives`, `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension`, `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`, `Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs`, `Lib.DiscreteSeries.Theta.FockDualPair`, `Lib.GaloisRep.Main.SelmerModules`, `Lib.Weil.Fock.OscillatorPair`, `Lib.Weil.Fock.PolynomialVectors`, `Lib.Weil.Unramified.SplitHecke`, `New.Spanning.Frames.Correlations`, `New.Spanning.Frames.Densities`, `New.Spanning.Frames.Depth`, `New.Spanning.Frames.Gains`, `New.Spanning.Frames.Levels`, `New.Spanning.Frames.OneFrame`, `New.Spanning.Frames.QuadricVolumes`, `New.Spanning.Frames.RealPlaceGauge`, `New.Spanning.RemainingTerms.Box`, `New.Spanning.Unfolding.Setup`.
--
--   **Imports.** It imports the bundles `GRHReadableT044`, `GRHReadableT045`, `GRHReadableT046`, `GRHReadableT047`, `GRHReadableT048`, `GRHReadableT049`, `GRHReadableT050` and `GRHReadableT051` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT079`, `GRHReadableT080`, `GRHReadableT081`, `GRHReadableT082`, `GRHReadableT083`, `GRHReadableT085`, `GRHReadableT086`, `GRHReadableT087`, `GRHReadableT088`, `GRHReadableT089` and `GRHReadableT090`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_f3.hex_db.Def_GRHReadableT044
import Definitions.hex_86.hex_4e.Def_GRHReadableT045
import Definitions.hex_2b.hex_8e.Def_GRHReadableT046
import Definitions.hex_94.hex_34.Def_GRHReadableT047
import Definitions.hex_28.hex_83.Def_GRHReadableT048
import Definitions.hex_e7.hex_88.Def_GRHReadableT049
import Definitions.hex_8d.hex_a4.Def_GRHReadableT050
import Definitions.hex_c4.hex_46.Def_GRHReadableT051

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.FirstMinimumShortBases
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Space end GRHReadable.New.Space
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

/-!
## The first minimum: bounds, positivity, orthogonality of short vectors

A space `V` (`New.Space`) with point `x` gives a lattice `New.Space.baseLattice` in `E ^ n` and a
length `‖V.archCoords y‖` (`New.Space.archCoords`), from the finite and the infinite part of the
coordinates `x⁻¹ y` (`New.Space.vecAtPoint`) respectively.

* `New.Space.form_eq_zero_of_norm_mul_lt_one`: lattice vectors with product of lengths below `1` are
  orthogonal, as the value of the form is an algebraic integer (`New.Space.isIntegral_form`) that
  is small at every infinite place (`New.Space.norm_form_le_norm_archCoords_mul`).
-/

/-!
## Short bases of lattices by transference

The lattice `L` of a hermitian space `V` contains a basis of `E ^ n` whose lengths are bounded by a
constant over the first minimum. For a nonzero `d` in the different, the dual of `2 d⁻¹ L` has no
nonzero vector shorter than the first minimum, as `L` is unimodular. So transference applies to
`2 d⁻¹ L`.
-/

/-! ## The first minimum of the lattice of an orthogonal sum of spaces -/

section FirstMinimumSum

open _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New _root_.GRHReadable.New.Space _root_.EuclideanSpace

/-- The shortest vector length, cut off at 1 (`New.Space.firstMinimum`), of the lattice of V ⊕ W
(`New.Space.sum`) moved by the block sum `G.sum (g, h)` is at least the minimum of those of V moved
by g and W moved by h. -/
lemma New.Rows.inf_le_firstMinimum_sum {E n n' : Type*} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {g : G E s}
    {h : G E s'} {V : Space E n s} {W : Space E n' s'} :
    (V.move g).firstMinimum ⊓ (W.move h).firstMinimum ≤
      ((V.sum W).move (G.sum (g, h))).firstMinimum := by
  refine le_firstMinimum_iff.2 ⟨by simp [firstMinimum_le_one], fun y hy hy₀ ↦ ?_⟩
  -- both components of `y` are lattice vectors, and their squared lengths add up
  obtain ⟨h_inl, h_inr⟩ :
      y ∘ .inl ∈ (V.move g).baseLattice ∧ y ∘ .inr ∈ (W.move h).baseLattice := by
    simpa [baseLattice, ↓vecAtPoint_move, vecAtPoint, sum, comp_def, ← map_inv,
      Matrix.fromBlocks_mulVec] using hy
  have h_sq : ‖((V.sum W).move (.sum (g, h))).archCoords y‖ ^ 2 =
      ‖(V.move g).archCoords (y ∘ .inl)‖ ^ 2 + ‖(W.move h).archCoords (y ∘ .inr)‖ ^ 2 := by
    simp [norm_sq_eq, archCoords, ↓vecAtPoint_move, vecAtPoint, sum, comp_def, ← map_inv,
      Fintype.sum_prod_type, Matrix.fromBlocks_mulVec, Finset.sum_add_distrib]
  -- one of the components is nonzero, and it is not longer than `y`
  obtain h_left | h_right := Sum.exists.1 (ne_iff.1 hy₀)
  · exact inf_le_left.trans <| (firstMinimum_le h_inl (ne_iff.2 h_left)).trans <|
      le_of_sq_le_sq (by simp [h_sq]) (norm_nonneg _)
  · exact inf_le_right.trans <| (firstMinimum_le h_inr (ne_iff.2 h_right)).trans <|
      le_of_sq_le_sq (by simp [h_sq]) (norm_nonneg _)

end FirstMinimumSum

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.TestFunction
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

section Group

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- The space of test functions on `G`: the locally constant complex functions of compact
support. -/
abbrev TestFunction (G : Type) [TopologicalSpace G] : Submodule ℂ (G → ℂ) :=
  schwartzBruhat (Set.univ : Set G)

/-- The composite of a test function with `x ↦ a⁻¹ * x * b` is again a test function. -/
lemma TestFunction.comp_mul_mem {f : G → ℂ} (hf : f ∈ TestFunction G) (a b : G) :
    (f ∘ fun x : G ↦ a⁻¹ * x * b) ∈ TestFunction G :=
  schwartzBruhat.comp hf (fun x : G ↦ a * (x * b⁻¹)) (fun x ↦ by group) (Set.mapsTo_univ _ _)

/-- Left and right translation of test functions: `(a, b)` takes `f` to `x ↦ f (a⁻¹ * x * b)`. -/
def TestFunction.translate : Representation ℂ (G × G) (TestFunction G) where
  toFun g := (LinearMap.funLeft ℂ ℂ fun x : G ↦ g.1⁻¹ * x * g.2).restrict
    fun _ hf ↦ TestFunction.comp_mul_mem hf g.1 g.2
  map_one' := by
    ext f x
    simp
  map_mul' g h := by
    ext f x
    simp [mul_assoc]

/-- The translate of `f` by the pair `g = (a, b)` takes `x` to `f (a⁻¹ * x * b)`. -/
@[simp] lemma TestFunction.translate_apply (g : G × G) (f : TestFunction G) (x : G) :
    (translate g f : G → ℂ) x = (f : G → ℂ) (g.1⁻¹ * x * g.2) := rfl

end Group

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.FloorMeasures
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Heisenberg elements, measures of the floors, hyperbolic bases and Plancherel at a place

Algebra and measure theory on the unitary group `G` of the form `New.Shape.Form.splitGram T`, first
over a ring with involution and a `τ` of trace one, then over a place `A` (`New.Floors.Place`),
along its floors. The basis is `e_a`, a middle block, `e*_a` (`a < ϱ`). `V_l` is spanned by the
basis vectors of floor at least `l`: for `l ≤ ϱ`, the middle block and the pairs with `l ≤ a`. `h`
is the form. The frame `f_0, …, f_ϱ` (`New.Shape.besselFrame`) is `e_0, …, e_(ϱ-1)` followed by
the last vector `z` of the middle block.

In `New.Floors.FloorGroups`, the groups `floorGroup`, `unipotentBelow`, `floorUnipotent` and
`partialUnitriangularGroup` are `G_l = U(V_l)`, `N_(<l)`, `N_l = G_l ∩ N_(<l+1)` and `Q_l`. The
group `Q_l` consists of the elements unitriangular on the first `l` frame vectors, for `l ≤ ϱ + 1`.

`∗ₘ` is convolution of measures, so `μ ∗ₘ dirac s` is the right translate of `μ` by `s`.

* `New.Floors.TraceOne.heisenbergElem`, `New.Floors.FloorGroups.exists_eq_heisenbergElem_of_mem`:
  `N_a` is a Heisenberg group, given by Eichler maps.
* `New.Floors.FloorGroups.bijOn_mulVec_eStar`: `u ↦ u e*_a` maps `N_a` bijectively onto the
  isotropic vectors `y` of `V_a` with `h(e_a, y) = 1`.
* `New.Floors.FloorGroups.existsUnique_prod_of_mem_besselU`: an element of `N_(<ϱ)` is a product in
  `N_0 ⋯ N_(ϱ-1)` with unique factors.
* `New.Floors.Place.heisenbergMeasure`, `New.Floors.ascConv`: invariant measures on `N_l` and, by
  convolution, on `N_(<j)`.
* `New.Floors.HyperbolicBasis`, `New.Floors.HyperbolicBasis.floorQuadricMeasure`: hyperbolic bases
  of `V_ϱ` and `V_b`, and measures on quadrics in `V_b`, which disintegrate the Haar measure
  (`New.Floors.HyperbolicBasis.isDisintegration_floorVolume`).
* `New.Floors.Place.plancherel_inequality`: Plancherel's inequality on `A ^ ι`.

Notions from other files:
* `New.SplitIndex`: The index set made of ϱ indices, a middle set μ, and ϱ further indices, as a
  disjoint union.
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.
* `New.Floors.FloorGroups.floorOf`: The floor of a basis index: `a` for `e_a` and `e*_a`, `ϱ` for
  `z`, `ϱ + 1` for the other middle indices.
* `New.inclMatrix`: For a map u: m → n of index sets, the n×m matrix whose j-th column is the
  standard basis vector e_{u(j)}.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Sum _root_.GRHReadable.Function _root_.Function _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.Filter _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.U _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {l : ℕ}

variable [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  (ι : Type) [Fintype ι] [DecidableEq ι] (T : 𝔰.Form A) (m : ℕ)
  {n k Z : Type} [Fintype n] [Fintype k] [DecidableEq k]

/-! ### The Haar measure of `V_l` -/

/-! ### Hyperbolic bases, Weyl elements and changes of coordinates -/

variable {ι T m} (F : HyperbolicBasis ι T m) (b : Fin 𝔰.n) [MeasurableSpace Z] {ζ : Measure Z}

/-- The Gram matrix of `F.floorBasis b` consists of a hyperbolic plane for the first pair, one for
each pair indexed by `FloorPairs b m`, and an orthonormal part indexed by `ι`. -/
lemma HyperbolicBasis.gram_floorBasis :
    (F.floorBasis b)ᴴ * T.splitGram * F.floorBasis b =
      planeSumGram (hyperbolicGram (FloorPairs b m) (1 : Matrix ι ι A)) := by
  -- on the basis vectors of `V_b` the form is `T` plus hyperbolic planes; `F.gram_eq` handles `T`
  let S : Type := {i : Fin 𝔰.ϱ // b.val ≤ i}
  let incl : 𝔰.MiddleIndex ⊕ S ⊕ S → 𝔰.BesselIndex := inr ∘ inl ⊕ᵥ Sum.map (↑) (inr ∘ (↑))
  have block : T.splitGram.submatrix incl incl = T.fromBlocks 0 0 (fromBlocks 0 1 1 0) := by
    simp [incl, S, splitGram, ← ext_iff, Matrix.one_apply]
  rw [floorBasis, gram_mul, gram_inclMatrix, gram_mul, gram_inclMatrix, block]
  simp [F.gram_eq, fromBlocks_conjTranspose, fromBlocks_multiply, ← ext_iff, Matrix.one_apply]

/-- Multiplication by `F.basisMatrix`, the matrix of the hyperbolic basis `F` of `V_ϱ`, preserves
the volume of coordinate vectors. -/
lemma HyperbolicBasis.measurePreserving_mulVec : MeasurePreserving (F.basisMatrix *ᵥ ·) := by
  -- Reindex the columns by `e` to get a square matrix `M`. Its Gram matrix has square one.
  let e : 𝔰.MiddleIndex ≃ Fin 2 ⊕ SplitIndex m ι := equivOfCardEq (by simp +arith [F.card_eq])
  let M : Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex A := F.basisMatrix * inclMatrix A e
  have gram_sq : (Mᴴ * T * M) ^ 2 = 1 := by
    rw [gram_mul]
    simp [sq, gram_inclMatrix, F.gram_eq, ↓reindex_equiv e.symm, fromBlocks_multiply,
      fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, ← ext_iff,
      Matrix.one_apply]
  have h_left : Mᴴ * T * M * (Mᴴ * T) * M = 1 := by rw [Matrix.mul_assoc _ _ M, ← sq, gram_sq]
  have h_unit : IsUnit M.det := isUnit_det_of_left_inverse h_left
  -- Taking determinants, `modulus M.det ^ 4 = 1`, since `modulus T.det = 1`.
  have h_md : P.modulus M.det = 1 := by
    have h_det : P.modulus ((Mᴴ * T * M) ^ 2).det = 1 := by simp [gram_sq]
    simpa [F.modulus_det, ← sq, toNNReal_eq_one_iff] using congrArg ENNReal.toNNReal h_det
  have h_vol : volume.map (M *ᵥ ·) = volume := by simp [P.map_mulVec_volume _ M h_unit, h_md]
  refine ⟨by fun_prop, ?_⟩
  simpa (disch :=
    fun_prop) [← (measurePreserving_inclMatrix e).map_eq, Measure.map_map, ↓ comp_def] using h_vol

/-- The basis `F.floorBasis b` carries the volume of its coordinates to the Haar measure of
`V_b`. -/
lemma HyperbolicBasis.map_floorBasis_volume :
    volume.map (F.floorBasis b *ᵥ ·) = FloorGroups.floorVolume b := by
  let S : Type := {i : Fin 𝔰.ϱ // b.val ≤ i}
  let incl : 𝔰.MiddleIndex ⊕ S ⊕ S → 𝔰.BesselIndex := inr ∘ inl ⊕ᵥ Sum.map (↑) (inr ∘ (↑))
  let order : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → (Fin 2 ⊕ SplitIndex m ι) ⊕ S ⊕ S :=
    inl ∘ inl ⊕ᵥ
      (Sum.map (inr ∘ inl) inl ⊕ᵥ (inl ∘ inr ∘ inr ∘ inl ⊕ᵥ Sum.map (inr ∘ inr ∘ inr) inr))
  have h_incl : volume.map (inclMatrix A incl *ᵥ ·) = FloorGroups.floorVolume b :=
    map_inclMatrix_eq_floorVolume incl (by simp [incl, S, Injective]) (by simp [incl, S, b.is_le])
  have h_order : Bijective order := by simp [order, S, Bijective, Injective, Surjective]
  simp only [floorBasis, diagonal_one', ← mulVec_mulVec, fromBlocks_mulVec, zero_mulVec, add_zero,
    one_mulVec, zero_add]
  -- The map permutes the coordinates, splits off those of the pairs `e_a`, `e*_a` with `b ≤ a`,
  -- applies `F.basisMatrix` to the others, and includes the result as `V_b`. Each step preserves
  -- volume.
  exact (MeasurePreserving.comp ⟨by fun_prop, h_incl⟩
    (measurePreserving_sumElim.comp
      ((F.measurePreserving_mulVec.prod (.id _)).comp
        ((measurePreserving_sumPiEquivProdPi _).comp
          (measurePreserving_inclMatrix (.ofBijective order h_order)))))).map_eq

variable {μ ν : Measure T.G} [SFinite μ] [SFinite ν]
  (σ : ℕ → Measure T.G) [∀ l, SFinite (σ l)]
  {i j : ℕ} {s : T.G} {S : Subgroup T.G} {f : T.G → ℝ≥0∞}

/-- The measure `η_l = heisenbergMeasure l` is carried by `N_l`. -/
lemma ae_mem_floorUnipotent [H : IsHermitianUnit T.splitGram] :
    ∀ᵐ x : T.G ∂heisenbergMeasure l, x ∈ floorUnipotent l := by
  fun_cases heisenbergMeasure
  · exact (ae_map_iff (by fun_prop) (measurableSet_floorGroup.inter
      (isClosed_of_entries_eq_one mem_unipotentBelow).measurableSet)).2
      (.of_forall (heisenbergElem_mem_floorUnipotent _))
  · simp

/-! ### Convolutions along the floors, quadric measures and Plancherel -/

instance instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv (a i : ℕ) : SFinite (descConv σ a i) := by fun_induction descConv <;> infer_instance

variable {σ}

/-- Let `V_b` be the span of the basis vectors of floor at least `b`, with Haar measure
`floorVolume b` (the volume on those coordinates, extended by zero). The measures
`F.floorQuadricMeasure b β`, images under the basis `F.floorBasis b` of the quadric measures with
skew parameter `β`, disintegrate this Haar measure along `h(x, x)`, where `h = T.splitGram`. -/
lemma HyperbolicBasis.isDisintegration_floorVolume [H : IsHermitianUnit T.splitGram]
    {μ : Measure (𝔰.BesselIndex → A)} (hμ : μ = FloorGroups.floorVolume b) :
    IsDisintegration μ T.splitGram (F.floorQuadricMeasure b ·) := by
  -- Transport `isDisintegration_quadricMeasure` along `F.floorBasis b`. Its Gram matrix has square
  -- one, which gives a left inverse of `F.floorBasis b`.
  have gram : (F.floorBasis b)ᴴ * T.splitGram * F.floorBasis b =
      planeSumGram (hyperbolicGram (FloorPairs b m) (1 : Matrix ι ι A)) := F.gram_floorBasis b
  have left_inv :
      (F.floorBasis b)ᴴ * T.splitGram * F.floorBasis b * ((F.floorBasis b)ᴴ * T.splitGram) *
        F.floorBasis b = 1 := by
    rw [Matrix.mul_assoc _ _ (F.floorBasis b), gram]
    simp [fromBlocks_multiply, fromCols_mul_fromRows, fromCols_mul_fromBlocks,
      fromBlocks_mul_fromRows, ← ext_iff, Matrix.one_apply]
  rw [hμ, ← F.map_floorBasis_volume b]
  exact (isDisintegration_quadricMeasure (by simp [fromBlocks_conjTranspose,
    conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_fromCols_eq_fromRows_conjTranspose])).map gram left_inv

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.kTypeNormSq_pos _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# gl_n-modules, unitary representations of U(J) and a Casimir bound on K-highest vectors

This file treats representations of the unitary group `New.U J` (the matrices g with gᴴJg = J) and
modules over `gl n` (`New.GlModule`), where `E_ab` acts by `New.GlModule.E`. Signs `ε : n → ℤˣ` fix
the compact subgroup `K`. They split `gl n` into 𝔨, spanned by the `E_ab` with `ε_a = ε_b`, and 𝔭,
spanned by the others. An integer vector `l` (a `New.HCParam ε`, read as 2λ) orders the indices, and
`E_ab` raises when `l_b < l_a`. For a symmetric relation r on the indices, `New.twoRho l r` is the
sum of the roots e_a − e_b with r(a, b) that are positive for this order. `New.GlModule.casimirK` is
the sum of `E_ab E_ba` over the pairs with `ε_a = ε_b`. For the constant sign it is the full Casimir
operator of `gl n`. κ_λ = |λ|² − |ρ|² is `New.HCParam.casimirValue l`, where ρ in this formula is
the half sum of the positive roots.

## Main definitions and results

* `New.GlModule`: a module over the Lie algebra of complex matrices; `New.GlModule.E` is the action
  of an elementary matrix, `New.GlModule.casimir` and `New.GlModule.casimirK` are Casimir operators.
* `New.IsUnitaryRep`: a representation on a normed space that is strongly continuous, of polynomial
  growth, and preserves a positive definite hermitian form.
* `New.IsDerivedAction`, `New.GlModule.IsCoeffMap`: the module is the derivative of a
  representation, or of a family of linear maps indexed by the group, along `New.expU` (the matrix
  exponential).
* `New.IsUnitaryCasimirGe`: the inner product is invariant, ⟨E_ab v, w⟩ = ε_a ε_b ⟨v, E_ba w⟩, and
  the full Casimir operator is bounded below by κ_λ.
* `New.HCParam.IsKHighest.casimirK_eq_smul`: if `l.HasGap g`, the Casimir operator of 𝔨 acts on a
  K-highest vector by `New.HCParam.casimirKValue`.
* `New.HCParam.IsKHighest.sum_card_sq_add_mul_nonneg`: if `l.HasGap g`, the inner product is
  invariant and the full Casimir operator is bounded below by κ_λ, a nonzero K-highest vector of
  weight Λ + ν gives Σ_a (n² + ν_a(ν_a + l_a)) ≥ 0, that is, |ν|² + 2⟨ν, λ⟩ ≥ −n³.

## Relation to the literature

Lowest K-type and Casimir value are known to determine a discrete series coefficient, via analytic
vectors. See `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`.
-/

noncomputable section

/-!
## Modules over gl_n and unitary representations of unitary groups

* `New.HCParam.IsKHighest`, `New.HCParam.rootCone`: `K`-highest vectors and the cone of positive
  roots.
-/

/-!
## Invariant inner products, twists and the filtration M_s

* `New.HCParam.casimirKValue`: the number |ν + ρ_c|² − |ρ_c|², with 2ρ_c given by `New.twoRho`.
-/

/-!
## Commutation relations and Casimir operators on the filtration

* `New.GlModule.casimirK_one_adTwist`: the full Casimir operator is unchanged by the twist
  `New.GlModule.adTwist`.
-/

namespace New.GlModule

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Submodule _root_.SetLike _root_.Module _root_.Matrix.Module

variable {n : Type} [Fintype n] [DecidableEq n]
  {M : Type*} [AddCommGroup M] [Module ℂ M]
  {ε : n → ℤˣ} {ρ : GlModule n M} {x y : M} {s : ℕ} {a b : n} {c : ℂ}

/-- If ε_a = ε_b and E_ab commutes with D, then E_ab commutes with the sum over all c, d of
f(ε_c, ε_d) E_cd D E_dc, for any coefficients f that depend only on the signs. -/
theorem commute_E_sum_E_mul_mul_E (f : ℤˣ → ℤˣ → ℂ) {D : End ℂ M} (hab : ε a = ε b)
    (hD : Commute (ρ.E a b) D) :
    Commute (ρ.E a b) (∑ c : n, ∑ d : n, f (ε c) (ε d) • (ρ.E c d * D * ρ.E d c)) := by
  -- The commutator with `ρ.E a b` is a derivation that kills `D`. Its values on the matrix units
  -- cancel in the double sum, as the coefficients only see the signs and `ε a = ε b`.
  let δ (c d : n) : End ℂ M := (if b = c then ρ.E a d else 0) - if d = a then ρ.E c b else 0
  have h_bracket (c d : n) : ρ.E a b * ρ.E c d - ρ.E c d * ρ.E a b = δ c d := by
    rw [← ρ.map_bracket, map_sub, map_single_mul_single, map_single_mul_single]
  have h_term (c d : n) : ρ.E a b * (ρ.E c d * D * ρ.E d c) - ρ.E c d * D * ρ.E d c * ρ.E a b =
      δ c d * D * ρ.E d c + ρ.E c d * D * δ d c := by
    simp [← h_bracket, sub_mul, mul_sub, mul_assoc, hD.left_comm]
  have h_cancel :
      ∑ c : n, ∑ d : n, f (ε c) (ε d) • (δ c d * D * ρ.E d c + ρ.E c d * D * δ d c) = 0 := by
    simp [δ, hab, sub_mul, mul_sub, smul_sub, sum_add_distrib]
  rw [commute_iff_eq, ← sub_eq_zero, ← h_cancel]
  simp only [mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, ← sum_sub_distrib, ← smul_sub, h_term]

theorem commute_E_casimirK (hab : ε a = ε b) : Commute (ρ.E a b) (ρ.casimirK ε) := by
  -- Take `D = 1` and the coefficients that keep the pairs of equal signs.
  simpa [casimir, sum_filter, one_apply] using
    ρ.commute_E_sum_E_mul_mul_E (fun s t ↦ if s = t then (1 : ℂ) else 0) hab (Commute.one_right _)

/-! ### The filtration generated by a vector -/

/-- If the Casimir operator of 𝔨 acts on x by the scalar c, it acts by c on every y in U(𝔨)x. -/
theorem casimirK_eq_smul_of_mem_filtration (hy : y ∈ ρ.filtration ε x 0)
    (hx : ρ.casimirK ε x = c • x) : ρ.casimirK ε y = c • y := by
  -- The eigenspace of `casimirK` contains `x` and is stable under the `E a b` with `ε a = ε b`.
  let W : Submodule ℂ M := LinearMap.eqLocus (ρ.casimirK ε) (c • 1)
  have h_stable (a b : n) (hab : ε a = ε b) : W ∈ (ρ.E a b).invtSubmodule := by
    intro v (hv : ρ.casimirK ε v = c • v)
    change (ρ.casimirK ε * ρ.E a b) v = c • ρ.E a b v
    rw [← (commute_E_casimirK hab).eq, End.mul_apply, hv, map_smul]
  exact mem_sInf.1 hy W ⟨hx, h_stable⟩

end New.GlModule

/-!
## Casimir values on K-highest vectors and the bound for weights Λ + ν

The Casimir operators evaluated on K-highest vectors (`New.HCParam.IsKHighest`: E_aa x = ν_a x, and
E_ab x = 0 when ε_a = ε_b and l_b < l_a).
-/

namespace New

open _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.InnerProductSpace _root_.GRHReadable.New.GlModule

variable {n : Type} [Fintype n] [DecidableEq n]
  {H M : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup M] [Module ℂ M]
  {ε : n → ℤˣ} {ν : n → ℤ} {g : ℕ} {l : HCParam ε} {ρ : GlModule n H} {σ : GlModule n M}

/-- A vector x of the gl_n-module σ is K-highest of weight ν if E_ab acts on it by ν_a for a = b,
and by 0 for a ≠ b with ε_a = ε_b and l_b ≤ l_a. -/
theorem HCParam.IsKHighest.of_E_eq_smul {x : M}
    (h_act : ∀ a b : n, ε a = ε b → l b ≤ l a → σ.E a b x = (if a = b then (ν a : ℂ) else 0) • x) :
    l.IsKHighest σ ν x :=
  ⟨fun a ↦ by simp [h_act a a], fun a b h_sign h_lt ↦ by
    simp [h_act a b h_sign h_lt.le, ne_of_apply_ne l h_lt.ne']⟩

/-- If `l.HasGap g` (the entries of l are distinct, of the parity of n − 1, and at least 2g apart
where the signs differ; only distinctness is used here), the Casimir operator of 𝔨 acts on a
K-highest vector of weight ν by |ν + ρ_c|² − |ρ_c|² (`New.HCParam.casimirKValue`). -/
theorem HCParam.IsKHighest.casimirK_eq_smul {x : M} [hg : l.HasGap g] (hx : l.IsKHighest σ ν x) :
    σ.casimirK ε x = (l.casimirKValue ν : ℂ) • x := by
  -- Order the sum by `casimir_eq_diag_add_twoRho_add`: its last part kills `x`, and the diagonal
  -- terms act by scalars.
  obtain ⟨h_weight, h_primitive⟩ := hx
  have h_raising : σ.casimir (fun a b : n ↦ ε a = ε b ∧ l a < l b) x = 0 := by
    simp only [casimir, LinearMap.sum_apply, Module.End.mul_apply]
    refine sum_eq_zero fun a _ ↦ sum_eq_zero fun b hb ↦ ?_
    rw [h_primitive b a (by grind) (by grind), map_zero]
  rw [GlModule.casimirK, σ.casimir_eq_diag_add_twoRho_add hg.injective _ ⟨fun _ _ ↦ Eq.symm⟩]
  simp [h_raising, h_weight, casimirKValue, mul_add, add_smul, mul_comm, smul_smul,
    sum_add_distrib, sum_smul]

/-- Casimir bound. Let l = 2λ satisfy `l.HasGap g`: distinct entries of the parity of n − 1, at
least 2g apart where the signs differ. Let ρ be a module with an invariant inner product such that
Re⟨y, Ωy⟩ ≥ κ_λ‖y‖² for all y (together these are `New.IsUnitaryCasimirGe`); Ω is the full
Casimir operator and κ_λ = |λ|² − |ρ_G|², with ρ_G the half sum of the roots positive for l. Let
x ≠ 0 be K-highest of weight Λ + ν, with Λ = `l.lowestKType` = λ + ρ_G − 2ρ_c. Then
Σ_a (n² + ν_a(ν_a + l_a)) ≥ 0, that is, |ν|² + 2⟨ν, λ⟩ ≥ −n³. -/
theorem HCParam.IsKHighest.sum_card_sq_add_mul_nonneg {x : H} (h_unitary : IsUnitaryCasimirGe l ρ)
    [hg : l.HasGap g] (hx_high : l.IsKHighest ρ (l.lowestKType + ν) x) (hx_ne : x ≠ 0) :
    0 ≤ ∑ a : n, (Fintype.card n ^ 2 + ν a * (ν a + l a)) := by
  -- Write Ω = Ω_𝔭 + Ω_K and order Ω_𝔭 by `casimir_eq_diag_add_twoRho_add` for −l. On x this is
  -- ∑ c a plus a remainder with Re⟨x, remainder x⟩ ≤ 0, so κ_λ ≤ ∑ c a. Compare entry by entry.
  let μ (a : n) : ℤ := l.lowestKType a + ν a
  let c (a : n) : ℤ := twoRho (-l) (ε · ≠ ε ·) a * μ a + μ a * (μ a + twoRho l (ε · = ε ·) a)
  let remainder : Module.End ℂ H := ρ.casimir fun a b : n ↦ ε a ≠ ε b ∧ l b < l a
  have h_split : ρ.casimirK 1 = ρ.casimir (ε · ≠ ε ·) + ρ.casimirK ε := by
    simp [casimir, ← sum_add_distrib, sum_filter_not_add_sum_filter]
  have h_noncompact : ρ.casimir (ε · ≠ ε ·) =
      ∑ a : n, (twoRho (-l) (ε · ≠ ε ·) a : ℂ) • ρ.E a a + 2 * remainder := by
    simp [remainder,
      ρ.casimir_eq_diag_add_twoRho_add hg.neg.injective (ε · ≠ ε ·) ⟨fun _ _ ↦ Ne.symm⟩]
  have h_casimir : ρ.casimirK 1 x = (∑ a : n, c a : ℂ) • x + (remainder x + remainder x) := by
    simp [h_split, h_noncompact, hx_high.casimirK_eq_smul, two_mul, c, μ, hx_high.1, casimirKValue,
      ← add_smul, smul_smul, ← sum_smul, sum_add_distrib, add_right_comm]
  have h_remainder_nonpos : re ⟪x, remainder x⟫_ℂ ≤ 0 := by
    rw [h_unitary.inner_casimir, ofReal_re]
    refine sum_nonpos fun a _ ↦ sum_nonpos fun b hb ↦ ?_
    have h_sign : ε a = -ε b := Int.units_ne_iff_eq_neg.1 (by grind)
    simp [h_sign]
  have h_value_le : l.casimirValue ≤ ∑ a : n, (c a : ℝ) := by
    have h_lower : l.casimirValue * ‖x‖ ^ 2 ≤
        (∑ a : n, c a : ℝ) * ‖x‖ ^ 2 + (re ⟪x, remainder x⟫_ℂ + re ⟪x, remainder x⟫_ℂ) := by
      simpa [h_casimir, ← ofReal_pow] using h_unitary.casimirValue_mul_le x
    exact le_of_mul_le_mul_right (a := ‖x‖ ^ 2) (by linarith) (by positivity)
  -- As 2ρ_c − 2ρ_n = l − 2Λ (`two_mul_lowestKType`), we have c = ν(ν + l) + Λ(l − Λ);
  -- also 4Λ(l − Λ) ≤ l² and each entry of 2ρ has absolute value at most n.
  have h_entry_le (a : n) : 4 * c a - (l a ^ 2 - twoRho l ⊤ a ^ 2) ≤
      4 * (Fintype.card n ^ 2 + ν a * (ν a + l a)) := by
    have h_c_eq : c a = ν a * (ν a + l a) + l.lowestKType a * (l a - l.lowestKType a) := by
      simp only [c, μ, twoRho_neg]
      linear_combination (l.lowestKType a + ν a) * two_mul_lowestKType hg a
    have h_twoRho_sq : twoRho l ⊤ a ^ 2 ≤ Fintype.card n ^ 2 := by
      grw [(sq_abs _).ge, abs_twoRho_le]
    nlinarith [sq_nonneg (l a - 2 * l.lowestKType a), sq_nonneg (Fintype.card n : ℤ)]
  rify at h_entry_le ⊢
  calc (0 : ℝ) ≤ ∑ a : n, (c a : ℝ) - l.casimirValue := sub_nonneg.2 h_value_le
    _ ≤ ∑ a : n, ((Fintype.card n : ℝ) ^ 2 + ν a * (ν a + l a)) := by
      rw [casimirValue, ← sum_sub_distrib]
      exact sum_le_sum fun a _ ↦ by linarith [h_entry_le a]

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.RightDerivatives
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.IsHermitianInvolution end GRHReadable.New.IsHermitianInvolution
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.New.smoothMatrixFunctions end GRHReadable.New.smoothMatrixFunctions
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Right derivatives and bump convolution for smooth functions on U(p,q)

The file develops differential calculus on `U(p,q) = New.USign ε = U(diag ε)`. A smooth function on
the group is by definition the restriction of a smooth function on the matrix space, so no manifold
structure is needed. Continuous functions are convolved with compactly supported smooth functions
(bumps).

## Main definitions and results

* `New.smoothMatrixFunctions`, `New.SmoothU`: smooth `E`-valued functions on matrices, and their
  restrictions.
* `New.rightDerivMatrix`, `New.rightDeriv`: `gl_n(ℂ)` acts on them by right derivatives. An element
  `Y` of the real Lie algebra `New.unitaryLie J` acts by `f ↦ (x ↦ df_x(x Y))`, and the action
  extends `ℂ`-linearly through the splitting `X = Y₁ + i Y₂` of `New.eq_unitaryLiePart_add_I_smul`.
* `New.DiscreteSeries.Bumps`, `New.DiscreteSeries.bumpDeriv`: the smooth compactly supported
  functions, and the action on them of `gl n` by right derivatives.
* `New.DiscreteSeries.smear`: for continuous `F`, the linear map `α ↦ (g ↦ ∫ y, α y⁻¹ • F (g * y))`.
* `New.DiscreteSeries.hasDerivAt_smear`, `New.DiscreteSeries.rightDeriv_smear`: a right derivative
  of the convolution falls on `α`.

Notions from other files:
* `New.USign`: for a vector of signs `ε`, the unitary group `U J` of the diagonal matrix
  `J = diag ε`, which is `New.signMatrix ε`. For `g` in the group, `g.val.val` is its matrix.
* `New.unitaryLie`: the Lie algebra of `U J`, the real vector space of complex matrices `X` with
  `Xᴴ * J + J * X = 0`.
* `New.expU`: for `X` in `New.unitaryLie J`, the matrix exponential of `X` as an element of `U J`.
* `New.GlModule`: a `gl_n(ℂ)`-module structure on a complex vector space `M`, that is, a linear map
  from `n × n` matrices to endomorphisms of `M` that respects commutators.

## Relation to the literature

They are used for the function of Flensted-Jensen, the coefficient of the lowest K-type of a
discrete series (see `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes`), and for two known results:
Schur orthogonality, and the fact that coefficients of integrable discrete series are cusp forms
(see `Lib.DiscreteSeries.CuspKernel`).
-/

noncomputable section

/-! ## Right derivatives of smooth functions as a gl_n-module -/

namespace New

open _root_.Complex _root_.GRHReadable.Matrix _root_.Matrix _root_.NormedSpace _root_.Topology _root_.GRHReadable.New.U _root_.Matrix.Norms.L2Operator _root_.VectorField _root_.ContDiff _root_.Ring _root_.Module _root_.Matrix.Module

section

/-! ### Smooth functions and the exponential map -/

open _root_.GRHReadable.New.smoothMatrixFunctions _root_.GRHReadable.New.IsHermitianInvolution _root_.ContinuousLinearMap

attribute [local instance] LieRing.ofAssociativeRing

section Action

variable {n : Type} [Fintype n] [DecidableEq n] (ε : n → ℤˣ)
  (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### The action induced on the range of a linear map -/

section Range

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {N : Type*} [AddCommGroup N] [Module ℂ N]

omit [DecidableEq n] in
/-- If the kernel of a linear map `ι` on a `gl_n`-module `ρ` is stable under the action, the action
descends to the range of `ι`: there is a `gl_n`-module structure `σ` on the range for which `ι`
commutes with the action of every matrix. -/
theorem GlModule.exists_action_on_range (ρ : GlModule n M) (ι : M →ₗ[ℂ] N)
    (h_ker : ∀ (X : Matrix n n ℂ) (x : M), ι x = 0 → ι (ρ X x) = 0) :
    ∃ σ : GlModule n ι.range, ∀ (X : Matrix n n ℂ) (x : M),
      σ X (ι.rangeRestrict x) = ι.rangeRestrict (ρ X x) :=
  ⟨ρ.onRange ι h_ker, ρ.onRange_apply ι h_ker⟩

end Range

/-! ### The splitting of `gl_n(ℂ)` and derivatives along linear vector fields -/

/-! ### The action of `gl_n(ℂ)` by right derivatives -/

end Action

section Properties

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If a smooth function `f` on the group `USign ε = U(diag ε)` is the restriction of a function `F`
on matrices with complex derivative `D` at `g`, then the right derivative `rightDeriv ε E X f` of
`f` along a complex matrix `X` has the value `D (g X)` at `g`. -/
theorem rightDeriv_apply_eq_of_hasFDerivAt {f : SmoothU ε E} {F : Matrix n n ℂ → E} {g : USign ε}
    {D : Matrix n n ℂ →L[ℂ] E} (hF : HasFDerivAt F D g.val.val)
    (h_restrict : ∀ x : USign ε, F x.val.val = f.val x) (X : Matrix n n ℂ) :
    (rightDeriv ε E X f).val g = D (g.val.val * X) := by
  -- For `Y` in the real form, both sides are the derivative of `t ↦ F (g * expU (t • Y))` at `0`.
  have h_real (Y : unitaryLie (signMatrix ε)) : (rightDeriv ε E Y f).val g = D (g.val.val * Y) := by
    have h_chain : HasDerivAt (fun s : ℝ ↦ f.val (g * expU (s • Y))) (D (g.val.val * Y)) 0 := by
      simpa [Function.comp_def, ← h_restrict] using
        (hF.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 (hasDerivAt_expU Y g 0) (by simp)
    simpa using (hasDerivAt_rightDeriv_expU f g Y 0).unique h_chain
  -- Both sides are complex linear in `X`.
  rw [eq_unitaryLiePart_add_I_smul ε X]
  simp [h_real, mul_add]

end Properties

end

end New

/-! ## Convolution with bump functions and its right derivatives -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.ComplexPlace
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- For the fixed index k₀ of κ (`𝔰.k₀`), the basis of V_ϱ = X₀ ⊕ ℂz made of the hyperbolic pair
(1+i)/2·(x_{k₀} ± z) and the orthonormal vectors x_i, i ≠ k₀. -/
def complexBasis (𝔰 : Shape) : HyperbolicBasis {i // i ≠ 𝔰.k₀} (𝔰.middleGram (1 : ℂ)) 0 :=
  { basisMatrix :=
      of fun i ↦
        (fun a ↦
          (1 + I) / 2 *
            (Pi.single 𝔰.k₀ 1 ⊕ᵥ ![1, -1] a) i) ⊕ᵥ (0 ⊕ᵥ (inclMatrix ℂ (inl ·.1) i ⊕ᵥ 0))
    gram_eq := by
      -- entry by entry, the products of the columns are those of a plane and an orthonormal family
      simp [← ext_iff, middleGram, map_ofNat, inclMatrix, Matrix.mul_apply, Pi.single_apply,
        Matrix.one_apply]
      grind [I_sq]
    card_eq := by
      simp
      grind [card_pos_iff.2 ⟨𝔰.k₀⟩]
    modulus_det := by simp [middleGram] }

/-- Polar coordinates on `ℂ^κ`, with `m = |κ|`: for an index `k` in `κ` and measurable
`g : ℂ^κ → [0, ∞]`, `∫ g(ω) dω = ∫₀^∞ π^m r^(m-1) / (m-1)! ∫_{U(m)} g(h (√r x)) dh dr`, where `x` is
the basis vector of index `k`, `r` is the squared norm and `dh` is the Haar probability measure. -/
lemma lintegral_eq_polar (k : κ) {g : (κ → ℂ) → ENNReal} (hg : Measurable g) :
    ∫⁻ ω : κ → ℂ, g ω =
      ∫⁻ r : ℝ in Ioi 0,
        ENNReal.ofReal (sphereDensity (card κ) r / 2) *
          ∫⁻ h : U 1, g (h.val.val *ᵥ √r • Pi.single k 1) := by
  -- Average `g` over the unitary group, which preserves the volume; the average depends only on
  -- `r = |ω|²`, whose law is given by `measurePreserving_normSq_sphereDensity`.
  have : Nonempty κ := ⟨k⟩
  have rot (h : U 1) : ∫⁻ ω : κ → ℂ, g (h.val.val *ᵥ ω) = ∫⁻ ω : κ → ℂ, g ω :=
    (complexPlace.measurePreserving_mulVec _ (U.det (by simp) h).2.1).lintegral_comp hg
  calc ∫⁻ ω, g ω = ∫⁻ h : U 1, ∫⁻ ω, g (h.val.val *ᵥ ω) := by simp [rot]
    _ = ∫⁻ ω, ∫⁻ h : U 1, g (h.1.1 *ᵥ ω) := lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ ω : κ → ℂ, ∫⁻ h : U 1, g (h.1.1 *ᵥ √‖star ω ⬝ᵥ ω‖ • Pi.single k 1) := by
      -- a unitary `u` takes `ω` to the multiple of the basis vector with the same norm
      refine lintegral_congr fun ω ↦ ?_
      obtain ⟨u, hu⟩ := exists_unitary_mulVec_eq ω (v := √‖star ω ⬝ᵥ ω‖ • Pi.single k 1)
        (by simp (disch :=
          positivity) [← ofReal_mul, norm_of_nonneg', dotProduct, conj_mul', Pi.single_apply])
      rw [← lintegral_mul_right_eq_self _ u]
      simp [← mulVec_mulVec, hu]
    _ = _ := by
      -- pass from `ω` to `r = |ω|²` (`erw`: the integrand is a product and a composite up to defeq)
      erw [← lintegral_withDensity_eq_lintegral_mul,
          ← measurePreserving_normSq_sphereDensity.lintegral_comp] <;>
        fun_prop

variable {𝔰 : Shape}

/-- The measure on G₁ that is the image of the density `New.Floors.cellDensity` of floor l times dc
on ℂ under c ↦ w_l(c)⁻¹ (`New.Floors.cellChart`). -/
abbrev cellLaw (l : ℕ) : Measure 𝔰.G₁ :=
  (volume.withDensity (cellDensity 𝔰 l)).map fun c ↦ (cellChart 𝔰 l c)⁻¹

/-- On the top floor and for 1 ≤ |c|, the chart is the boost at c. -/
lemma cellChart_top_of_one_le {c : ℂ} (hc : 1 ≤ ‖c‖) :
    cellChart 𝔰 𝔰.ϱ c = cellBoost 𝔰 c hc := by
  simp [cellChart, norm_pos_iff.1 (one_pos.trans_le hc), min_eq_left hc]

/-- For 1 ≤ |c| the boost at c fixes the basis vectors of the floors below the top, that is, it
lies in `floorGroup ϱ`. -/
lemma cellBoost_mem_floorGroup {c : ℂ} (hc : 1 ≤ ‖c‖) : cellBoost 𝔰 c hc ∈ floorGroup 𝔰.ϱ := by
  simp +contextual [cellBoost, mem_floorGroup, Matrix.one_apply]

/-- The chart of floor l takes its values in the group of floor l, which fixes the basis vectors
of the floors below l. -/
lemma cellChart_mem_floorGroup {l : ℕ} {c : ℂ} : cellChart 𝔰 l c ∈ floorGroup l := by
  unfold cellChart
  split_ifs with h
  · obtain ⟨rfl, hc⟩ := h
    exact cellBoost_mem_floorGroup (one_le_norm_div_min hc)
  · exact floorWeyl_mem_floorGroup

/-- The embedding of U(X₀) in G₁ takes its values in the group of the top floor, which fixes the
basis vectors of all floors below ϱ. -/
lemma embedH_mem_floorGroup (k : U 1) : embedH (𝔰 := 𝔰) k ∈ floorGroup 𝔰.ϱ := by
  simp [mem_floorGroup, val_toBesselH_apply_coe, Matrix.one_apply]

/-! ### The top floor: Cartan decomposition and the hyperboloid -/

/-- The point √(Γ + |c|²) h x + c z of X₀ ⊕ ℂz, in the coordinates `BesselIndex` of the whole space
(`definiteCols` puts X₀ into them), for a real level Γ and a pair (c, h), x being the basis vector
at k₀. For Γ + |c|² ≥ 0 it lies on the hyperboloid h(v, v) = Γ. -/
abbrev hyperboloidPoint (Γ : ℝ) (p : ℂ × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) : 𝔰.BesselIndex → ℂ :=
  update (𝔰.definiteCols *ᵥ (√(Γ + ‖p.1‖ ^ 2) * p.2.val.val · 𝔰.k₀)) 𝔰.z p.1

/-- The image of S((Γ + |c|²)⁺) dc dh under `hyperboloidPoint Γ`, where S is `sphereDensity k`,
S(r) = 2π^k r^(k−1)/(k−1)! with k = |κ|, and dh is the Haar probability measure of U(X₀). For k > 1
it is a measure on the hyperboloid h(v, v) = Γ of V_ϱ, written in polar coordinates. -/
abbrev hyperboloidMeasure (Γ : ℝ) : Measure (𝔰.BesselIndex → ℂ) :=
  map (hyperboloidPoint Γ)
    (volume.withDensity fun p : ℂ × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) ↦
      .ofReal (sphereDensity 𝔰.k (Γ + ‖p.1‖ ^ 2)⁺))

/-- An integral against `hyperboloidMeasure Γ` is the iterated integral over c and h of the
integrand at `hyperboloidPoint Γ (c, h)`, with the density S((Γ + |c|²)⁺). -/
lemma lintegral_hyperboloidMeasure (Γ : ℝ) {g : (𝔰.BesselIndex → ℂ) → ENNReal} (hg : Measurable g) :
    ∫⁻ v : 𝔰.BesselIndex → ℂ, g v ∂hyperboloidMeasure Γ =
      ∫⁻ c : ℂ, .ofReal (sphereDensity 𝔰.k (Γ + ‖c‖ ^ 2)⁺) *
        ∫⁻ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), g (hyperboloidPoint Γ (c, h)) := by
  simp (disch := with_unfolding_all fun_prop) only [lintegral_map, volume_eq_prod, lintegral_prod,
    lintegral_const_mul, lintegral_withDensity_eq_lintegral_mul, Pi.mul_apply]

instance instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume : IsProbabilityMeasure (volume.map (embedH (𝔰 := 𝔰))) :=
  (isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.FloorFibre
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Measures of a floor below fibre measures, at the place ℂ

The group `New.Shape.G₁` is the unitary group of the complex form `h` (Gram matrix `𝔰.J₁`) with
basis `e_a`, `x_i` (`i : κ`), `z`, `e*_a`: `ϱ` hyperbolic pairs `e_a, e*_a`, the `x_i` orthonormal
and `h(z, z) = -1`. The pair of index `a` has floor `a`, `z` has floor `ϱ` and the `x_i` have floor
`ϱ + 1` (`New.Floors.FloorGroups.floorOf`); `V_b`, for a floor `b : Fin 𝔰.n` (so `b ≤ ϱ`), is
spanned by the basis vectors of floor at least `b`; `oppositeIndex` exchanges the indices of `e_a`
and `e*_a`.

A vector `y` is chosen with given products with earlier basis vectors and with a given norm
`h(y, y)`. Here `New.LeFibreMeasure μ ν π b l` says that the measure `l` is at most the fibre
measure `dμ / dν` of the map `π` over the point `b`.

## Main definitions and results

* `New.Floors.leFibreMeasure_frameVector`: for the frame vector of a floor, half the quadric measure
  of the floor is at most the fibre measure.
* `New.Floors.leFibreMeasure_dualVector`: for the dual vector, half the measure of the Heisenberg
  group of the floor is at most the fibre measure.

The factor one half arises because these measures are quotients by `d(h(y, y) / 2)`. The last
section proves that the measures of the Heisenberg groups are invariant under inversion, as is the
Haar measure of the unitary group of the span of the `x_i`, carried into `G₁`.

Notions from other files:
* `New.Floors.HyperbolicBasis.floorQuadricMeasure`: The measure on a quadric in V_b: the image of
  `New.Floors.Place.quadricMeasure` with parameter β under the basis `F.floorBasis b`.
* `New.Floors.Place.heisenbergMeasure`: The measure on the Heisenberg group of floor `a`: the image
  of `dv` times the skew measure under the map that sends `(v, β)` to the isometry with
  `e*_a ↦ e*_a + v + (β - h(v, v) / 2) e_a`. For `a ≥ ϱ` it is the unit mass at `1`.
* `New.Shape.besselFrame`: The frame `(e_0, …, e_(ϱ-1), z)`, with one vector on each floor up to
  `ϱ`.
* `New.Floors.complexPlace`: The place `ℂ`: `τ = 1/2`, `δ = i/2`, `ν` the image of Lebesgue measure
  under `r ↦ r i`, modulus `‖x‖ ^ 2`, character `x ↦ exp (x - x̄)` and constant `c = π ^ 2`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.RealPlace _root_.GRHReadable.New.Floors.FloorGroups

variable {𝔰 : Shape}

/-! ### Linear conditions and quadrics -/

/-- The skew element `i t / 2`, which indexes the quadric `h(v, v) = t` at the place `ℂ`. -/
noncomputable def skewOfLevel (t : ℝ) : skewAdjoint ℂ :=
  ⟨(t / 2 : ℝ) * .I, by simp [skewAdjoint.mem_iff]⟩

@[fun_prop]
lemma continuous_skewOfLevel : Continuous skewOfLevel := by fun_prop [skewOfLevel]

/-- The vector `e*_a + v + μ e_a`, for `p = (μ, v)` with `v` in the span `V_(a+1)` of the basis
vectors of floor greater than `a`. -/
noncomputable def dualPoint (a : Fin 𝔰.ϱ)
    (p : ℂ × ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ)) : 𝔰.BesselIndex → ℂ :=
  Pi.single (eStar a) 1 + inclMatrix ℂ Subtype.val *ᵥ p.2 + p.1 • Pi.single (.inl a) 1

@[fun_prop]
lemma continuous_dualPoint (a : Fin 𝔰.ϱ) : Continuous (dualPoint a) := by fun_prop [dualPoint]

/-! ### Inversion -/

end New.Floors
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

/-- Let `D` be a continuous family of `ℂ`-linear maps from `E` to a Banach space `X`. If
`t ↦ f (t • Y)` has derivative `D (t • Y) Y` at every real `t`, for all `Y`, then `f` is complex
differentiable at `0` with derivative `D 0`. -/
theorem hasFDerivAt_of_rays [CompleteSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → X)
    (D : E → E →L[ℂ] X) (hD_cont : Continuous D)
    (h_ray : ∀ (Y : E) (t : ℝ), HasDerivAt (fun s : ℝ ↦ f (s • Y)) (D (t • Y) Y) t) :
    HasFDerivAt f (D 0) 0 := by
  -- `f Y - f 0` is the integral of the form `D` along the segment from `0` to `Y`.
  have ftc (Y : E) : ∫ t in (0 : ℝ)..1, D (t • Y) Y = f ((1 : ℝ) • Y) - f ((0 : ℝ) • Y) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ h_ray Y t)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have integral_eq (Y : E) : ∫ᶜ Z in .segment 0 Y, D Z = f Y - f 0 := by
    simp [curveIntegral_segment, AffineMap.lineMap, ftc]
  simpa [integral_eq] using HasFDerivAt.curveIntegral_segment_source (a := 0) hD_cont

/-- Let `x` be a highest vector of weight `u` in the `gl n`-module `ρ` for the blocks of `ε'` and
the order `-o`, with `o` injective: `E a a` acts on `x` by `u a`, and `E a b` kills it if
`ε' a = ε' b` and `o a < o b`. Then a matrix `Y` that is block diagonal for `ε'` and upper
triangular for `o` acts on `x` by the scalar `∑ a, u a * Y a a`. -/
theorem HCParam.IsKHighest.apply_triangular (ho : o.Injective) {ρ : GlModule n M} {u : n → ℤ}
    {x : M} (hx : (toHCParam ε' (-o)).IsKHighest ρ u x) (Y : Matrix n n ℂ)
    (hY_block : Y ∈ blockDiagAlg ε') (hY_tri : Y.BlockTriangular o) :
    ρ Y x = (∑ a : n, u a * Y a a) • x := by
  obtain ⟨h_weight, h_kill⟩ := hx
  have off_diag (a b : n) (hab : b ≠ a) : Y a b • ρ.E a b x = 0 := by
    by_cases h_sign : ε' a = ε' b
    · obtain h_lt | h_gt := (ho.ne hab).lt_or_gt
      · simp [hY_tri h_lt]
      · simp [h_kill a b h_sign (neg_lt_neg h_gt)]
    · simp [mem_blockDiagAlg.1 hY_block a b h_sign]
  have row (a : n) : ∑ b : n, Y a b • ρ.E a b x = (u a * Y a a) • x := by
    rw [Fintype.sum_eq_single a (off_diag a), h_weight, smul_smul, mul_comm]
  simp [ρ.apply_eq_sum Y, sum_smul, row]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Flensted-Jensen's integral, analyticity of c_λ and its Casimir eigenvalue

This file studies the coefficient c_λ = `New.HCParam.dsCoeff l`, with `l = 2λ`, on the group
`U(diag ε)`, where `K = U(diag ε) ∩ U(n)`. It proves that c_λ is complex analytic, so defines a
smooth function `New.HCParam.dsCoeffSmooth` in `New.SmoothU`. For a parameter with a gap
(`New.HCParam.HasGap`, assumed in all results listed below), Flensted-Jensen's integral over `K`,
which gives c_λ, does not depend on the admissible block diagonal factor, and c_λ is an
eigenfunction of the Casimir operator of `gl_n`.

## Main definitions and results

* `New.flenstedJensen_eq_of_accretive`, `New.dsCoeff_eq_flenstedJensen`: any block diagonal `a` with
  `a⁻¹ g` accretive (`Matrix.IsAccretive`: `z + zᴴ` positive definite) gives the same value. The
  integrand is a density on the flag variety of `K_ℂ`; polarization makes the integral locally
  constant, and the admissible `a` form a convex set.
* `New.flenstedJensen_eq_integral_of_eq_mul_mul_conjTranspose`,
  `New.dsCoeff_eq_integral_of_eq_mul_mul_conjTranspose`: the value as an integral over `K` for any
  splitting `g = p z qᴴ` with `p`, `q` block diagonal and `z` accretive.
* `New.DiscreteSeries.splitCoeff_triangular_mul_mul_triangular`,
  `New.DiscreteSeries.flenstedJensen_triangular_mul_mul_triangular`: block diagonal triangular
  factors, lower on the left and upper on the right, come out as characters.
* `New.casimir_dsCoeffSmooth`: the function c_λ (`New.HCParam.dsCoeffSmooth`, l = 2λ) on U(diag ε)
  is an eigenfunction of the Casimir operator Σ_{a,b} E_ab E_ba of gl_n, acting by right derivatives
  (`New.rightDeriv`), with eigenvalue `New.HCParam.casimirValue` l = |λ|² − |ρ|². Near a point c_λ
  is an average over k in K = `New.maxCompactU` of functions that are lowest weight vectors of
  weight λ + ρ (highest vectors for the roots positive for −l) in the basis k E_ab k⁻¹ of gl_n, and
  the Casimir operator does not depend on the basis.

Notions from other files:
* `New.USign`: For a vector of signs ε, the unitary group U(J) of the diagonal matrix J=diag(ε).
* `New.SmoothU`: Smooth functions on `U(diag ε)`: the restrictions of the smooth functions on all
  matrices.
* `New.HCParam.HasGap`: the entries of `l = 2λ` are distinct, of the parity of `card n - 1`, and
  those with different signs differ by at least `2h`.
* `New.blockDiagAlg ε`: the matrices that commute with `diag ε`, the block diagonal matrices.

## Relation to the literature

Known; see `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes` for sources.
-/

/-!
## Flensted-Jensen's integral and analyticity of the coefficient

Flensted-Jensen's integral `New.HCParam.flenstedJensen l a z` is the integral over
`K = U(diag ε) ∩ U(n)` of `m_Λ(a k) * conj m_Λ(k) / m_{-λ-ρ}(kᴴ z k)`, normalised by `∫ |m_Λ|²`,
where `m_w = New.weightMinors w` is a product of principal minors, `Λ = New.HCParam.lowestKType l`
and `λ + ρ = New.paramAddRho l`. The function `New.HCParam.dsCoeff l g` is its value at
`(a, a⁻¹ g)` with `a = New.blockDiagPart ε g` the block diagonal part of `g`.

For a parameter of some gap the value is the same for every block diagonal `a` with `a⁻¹ g`
accretive: these `a` form a convex set, so it is enough that the derivative in `a` vanishes. Up to
the normalising constant the integral is `I(a, 1)`, where `I = New.HCParam.splittingIntegral l g` is
analytic at each pair `(p, r)` with `r g⁻¹ p` accretive. For a parameter of some gap the integrand
of `I` is a density for the triangular subgroup of `K_ℂ`, so `I(p x, xᴴ r) = I(p, r)` for invertible
block diagonal `x`. Polarization of this invariance shows that the derivative of `I` in `p` vanishes
in the block diagonal directions.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.ComplexConjugate _root_.ComplexOrder _root_.GRHReadable.New.DiscreteSeries _root_.Matrix.Norms.L2Operator _root_.ContinuousMap _root_.MeasureTheory.ContinuousMap

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l : HCParam ε}

/-- The derivative of an equivariant function in an elementary direction. Let `f` have derivative
`D` at `s`. Suppose that `f (c b) = diagChar w b * f s`, with `diagChar w b = ∏ a, b a a ^ w a`,
whenever `c b` is near `s` and `b` is block diagonal, invertible and triangular for the order
`-o`. Suppose also that `c` maps the line `1 + t • single i j 1`, where `ε i = ε j` and
`o j ≤ o i`, to the line `s + t • v`. Then `D v` is `w i * f s` if `i = j`, and `0` otherwise. -/
theorem fderiv_eq_of_borel_equivariant (ε : n → ℤˣ) {s v : Matrix n n ℂ} {f : Matrix n n ℂ → ℂ}
    {o w : n → ℤ} {D : Matrix n n ℂ →L[ℂ] ℂ} {i j : n} (hf : HasFDerivAt f D s) (h_le : o j ≤ o i)
    (h_sign : ε i = ε j) (c : Matrix n n ℂ → Matrix n n ℂ)
    (h_equivariant : ∀ᶠ x : Matrix n n ℂ in nhds s, ∀ b ∈ blockDiagAlg ε,
      IsBorelMatrix (-o) b → x = c b → f x = diagChar w b * f s)
    (h_direction : ∀ t : ℂ, s + t • v = c (1 + t • single i j 1)) :
    D v = (if i = j then (w i : ℂ) else 0) * f s := by
  -- For small `t` the matrix `b t = 1 + t • single i j 1` is invertible and triangular, so along
  -- the line `s + t • v` the function is `∏ a, b t a a ^ w a * f s`. Differentiate at `t = 0`.
  let Y : Matrix n n ℂ := single i j 1
  have h_factor (a : n) : HasDerivAt (fun t : ℂ ↦ (1 + t * Y a a) ^ w a) (w a * Y a a) 0 := by
    simpa [Function.comp_def] using
      (hasDerivAt_zpow (w a) _ (by simp)).comp 0 ((hasDerivAt_mul_const (Y a a)).const_add 1)
  have h_prod : HasDerivAt (fun t : ℂ ↦ ∏ a, (1 + t * Y a a) ^ w a)
      (if i = j then (w i : ℂ) else 0) 0 := by
    simpa [Y, single, ite_and, comm] using
      HasDerivAt.fun_finsetProd (u := univ) fun a _ ↦ h_factor a
  have h_det : ∀ᶠ t : ℂ in nhds 0, (1 + t • Y).det ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp)
  refine (hf.hasLineDerivAt v).unique ((h_prod.mul_const (f s)).congr_of_eventuallyEq ?_)
  have h_line : Filter.Tendsto (fun t : ℂ ↦ s + t • v) (nhds 0) (nhds s) :=
    Continuous.tendsto' (by fun_prop) 0 s (by simp)
  filter_upwards [h_line.eventually h_equivariant, h_det] with t ht ht_det
  have h_entry (a b : n) : (1 + t • Y) a b = (if a = b then 1 else 0) +
      (if i = a ∧ j = b then t else 0) := by simp [Y, single, Matrix.one_apply]
  have h_mem : 1 + t • Y ∈ blockDiagAlg ε := mem_blockDiagAlg.2 fun a b hab ↦ by grind
  have h_tri : (1 + t • Y).BlockTriangular (-o) := fun a b (hab : -o b < -o a) ↦ by grind
  simpa [diagChar] using ht (1 + t • Y) h_mem ⟨h_tri, ht_det⟩ (h_direction t)

/-! ### Analyticity of the coefficient -/

/-! ### Dominance of the weights -/

/-! ### The splitting integral -/

/-! ### Independence of the splitting -/

/-! ### The coefficient as a holomorphic function on the set of products -/

/-- If `a⁻¹ g` is accretive, then so is `a⁻¹ x` for all `x` near `g`. -/
theorem eventually_isAccretive_inv_mul {a g : Matrix n n ℂ} (h_acc : (a⁻¹ * g).IsAccretive) :
    ∀ᶠ x : Matrix n n ℂ in nhds g, (a⁻¹ * x).IsAccretive :=
  (continuous_const_mul a⁻¹).continuousAt.eventually h_acc.setOf_mem_nhds

end New

/-! ## Triangular factors -/

/-! ## c_λ as a smooth function on U(diag ε) -/

/-! ## The Casimir eigenvalue of c_λ -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# K-highest vectors, norm bounds, Casimir growth on the filtration, and analytic vectors

The setting is a `gl_n`-module with an invariant inner product and a lower bound, depending on `l`,
for the Casimir operator (`New.IsUnitaryCasimirGe l ρ`). It is studied through the increasing
filtration `M_s = New.GlModule.filtration ρ ε x` generated by a `K`-highest vector `x`. Signs
`ε_a = ±1` define `𝔨`, spanned by the `E_ab` with `ε_a = ε_b`. `Ω_K = ρ.casimirK ε` is the Casimir
operator of `K`, and `c_K = New.HCParam.casimirKValue l` is its value on a highest vector. Take a
parameter with a large gap (`New.HCParam.HasLargeGap`) and `x` of weight `Λ`
(`New.HCParam.lowestKType`). Then the file shows that `Ω_K` grows along the filtration. With norm
bounds on the `M_s` it also shows that a bounded coefficient map is determined on `x` by its values
at `1` on the `M_s`.

## Main definitions and results

* `New.HCParam.exists_highest_vector`: a nonzero finite-dimensional 𝔨-stable subspace contains a
  highest weight vector.
* `New.HCParam.IsKHighest.finite_filtration`: for an invariant inner product, M_s has finite
  dimension.
* `New.HCParam.IsKHighest.norm_apply_le_of_mem_filtration`: a matrix `X` maps `M_s` into `M_{s+1}`
  (`New.GlModule.apply_mem_filtration_succ`), with an explicit bound for the norm of this action
  (`New.HCParam.IsKHighest.norm_apply_le_mul_norm`).
* `New.mem_orthogonal_filtration_of_casimirK`: an eigenvector of `Ω_K` of eigenvalue at most
  `c_K(Λ) + s` that is orthogonal to `M_s` is orthogonal to every `M_t`.
* `New.HCParam.IsKHighest.coeffMap_eq_zero`: let `l` be a parameter with a gap, and let `ρ` satisfy
  `New.IsUnitaryCasimirGe l ρ`. Then a bounded coefficient map that vanishes at `1` on the module
  generated by a `K`-highest vector `x` vanishes on `x` at every `g`.

Notions from other files:
* `New.HCParam.IsKHighest`: x has weight ν and is killed by the compact raising operators.
* `New.GlModule.filtration`: M_0 = U(𝔨)x and M_{s+1} = M_s + Σ E_ab M_s.
* `New.HCParam.casimirKValue`: the integer |ν + ρ_c|² − |ρ_c|², the value of the Casimir operator of
  𝔨.
* `New.IsUnitaryCasimirGe`: the inner product of the gl_n-module H satisfies ⟨E_ab v, w⟩ = ε_aε_b⟨v,
  E_ba w⟩, and Re⟨y, Ωy⟩ ≥ κ_λ‖y‖² for the full Casimir operator Ω, with
  κ_λ = `New.HCParam.casimirValue l`.
* `New.HCParam.HasGap`: the entries of l = 2λ are distinct, have the parity of n - 1, and those with
  different signs ε are at least twice the gap apart; `New.HCParam.HasLargeGap A` asks for a gap of
  at least `gapThreshold n A`, which puts such entries at least `1000 (card n)³` apart.

## Relation to the literature

Known result: Lowest K-type and Casimir value determine a discrete series coefficient, via analytic
vectors. Here the setting is U(p,q), and no irreducibility is assumed. Proved here are two parts: a
growth estimate for the compact Casimir operator along the filtration, for parameters with large
gaps, and a vanishing criterion for coefficient maps on a highest vector by explicit norm bounds in
place of analyticity.

Source: R. Parthasarathy, Classification of discrete series by minimal K-type, Represent. Theory 19
(2015) 167-185, Thm 1.1; earlier Hotta-Parthasarathy, Invent. Math. 26 (1974) 133-178; Schmid, Ann.
of Math. 102 (1975) 535-564; Vogan-Zuckerman, Compositio 53 (1984) Prop 6.1; Nelson, Analytic
vectors, Ann. of Math. 70 (1959) 572-615.
-/

namespace New

/-!
## Highest vectors, weights of words and finiteness of M_s

An integer vector `l` orders the indices, so that `E_ab` is raising if `l_b < l_a` and lowering if
`l_a < l_b`.
-/

section HighestVectors

open _root_.GRHReadable.Finset _root_.Finset _root_.Pi _root_.Finset.Pi _root_.Submodule _root_.Module _root_.GRHReadable.New.GlModule _root_.LinearMap _root_.Module.End

variable {n : Type} [Fintype n] [DecidableEq n]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ε : n → ℤˣ} {l : HCParam ε} {ρ : GlModule n H} {ν : n → ℤ} {x : H} {s g : ℕ}

/-- For a list of index pairs (a, b), the vector ν + Σ (e_a − e_b): the weight of the product of
the E_ab applied to a vector of weight ν. -/
noncomputable def wordWeight (ν : n → ℤ) (w : List (n × n)) : n → ℤ :=
  w.foldr (fun (a, b) μ ↦ μ + (Pi.single a 1 - Pi.single b 1)) ν

omit [Fintype n] in
/-- The coordinates of `wordWeight ν w` differ from those of ν by at most the length of w. -/
theorem abs_wordWeight_sub_le (ν : n → ℤ) (w : List (n × n)) (a : n) :
    |wordWeight ν w a - ν a| ≤ w.length := by
  induction w with
  | nil => simp [wordWeight]
  | cons p w ih =>
    obtain ⟨c, d⟩ := p
    have h_diff : wordWeight ν ((c, d) :: w) a - wordWeight ν w a =
        (if a = c then 1 else 0) - (if a = d then 1 else 0) := by
      simp [wordWeight, Pi.single_apply]
    calc |wordWeight ν ((c, d) :: w) a - ν a|
        ≤ |wordWeight ν ((c, d) :: w) a - wordWeight ν w a| + |wordWeight ν w a - ν a| :=
          abs_sub_le ..
      _ ≤ 1 + w.length := add_le_add (by grind) ih
      _ = ((c, d) :: w).length := by simp [add_comm]

end HighestVectors

/-!
## Norm bounds for the action of gl_n on M_s

* `New.IsKInvariantForm`: the form `∑ ⟪J_i u, J_i v⟫` is given by an operator that commutes with
  `𝔨`.
-/

section FiltrationNormBound

open _root_.GRHReadable.Finset _root_.Finset _root_.InnerProductSpace _root_.Complex _root_.Module _root_.ComplexOrder _root_.Fintype _root_.Submodule _root_.Int _root_.Finset.Int _root_.GRHReadable.New.GlModule _root_.Matrix.Norms.L2Operator _root_.Module.End

variable {n : Type} [Fintype n] [DecidableEq n]
  {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]
  {ε : n → ℤˣ} {ν : n → ℤ} {l : HCParam ε} {ρ : GlModule n H} {x y : H} {s A L : ℕ}
  {J : I → End ℂ H}

variable (ε ρ J) in
/-- A finite family of endomorphisms J_i of H has this property if Σ_i⟨J_i u, J_i v⟩ = ⟨u, Dv⟩ for
all u, v, for some operator D that commutes with every E_cd with ε_c = ε_d. -/
def IsKInvariantForm : Prop :=
  ∃ D : End ℂ H, (∀ c d : n, ε c = ε d → Commute (ρ.E c d) D) ∧
    ∀ u v : H, ∑ i : I, ⟪J i u, J i v⟫_ℂ = ⟪u, D v⟫_ℂ

/-- Under `New.IsUnitaryCasimirGe l ρ` (of which only the invariance of the inner product is used),
`New.IsKInvariantForm`, that is, `∑ ⟪J_i u, J_i v⟫ = ⟪u, D v⟫` with `D` commuting with `𝔨`, passes
from the family `J_i` to the family of all products `J_i E_qp`. -/
theorem IsKInvariantForm.mul_E (hρ : IsUnitaryCasimirGe l ρ) (hJ : IsKInvariantForm ε ρ J) :
    IsKInvariantForm ε ρ fun ((p, q, i) : n × n × I) ↦ J i * ρ.E q p := by
  -- The new operator is `∑ c d, ε c ε d • E c d * D * E d c`: move `E` across the inner product.
  obtain ⟨D, hD_comm, hD_form⟩ := hJ
  refine ⟨∑ c, ∑ d, ((ε c : ℂ) * ε d) • (ρ.E c d * D * ρ.E d c),
    fun a b hab ↦ ρ.commute_E_sum_E_mul_mul_E (· * ·) hab (hD_comm a b hab), fun u v ↦ ?_⟩
  suffices ∑ p : n, ∑ q : n, ⟪ρ.E q p u, D (ρ.E q p v)⟫_ℂ =
      ⟪u, (∑ c, ∑ d, ((ε c : ℂ) * ε d) • (ρ.E c d * D * ρ.E d c)) v⟫_ℂ by
    simpa [sum_prod_type, ← hD_form]
  simp [hρ.inner_E_left, mul_comm]

/-- Assume `New.IsUnitaryCasimirGe l ρ`, which gives `E_ab` the adjoint `ε_a ε_b E_ba`, and let `J`
satisfy `New.IsKInvariantForm`: its form is given by an operator commuting with `𝔨`. Then the
compact Casimir operator `Ω_K = ∑ E_cd E_dc` splits between the two arguments of the form
`∑ ⟪J_i u, J_i v⟫`. -/
theorem IsKInvariantForm.sum_inner_casimirK (hρ : IsUnitaryCasimirGe l ρ)
    (hJ : IsKInvariantForm ε ρ J) (u v : H) :
    ∑ i : I, ⟪J i u, J i (ρ.casimirK ε v)⟫_ℂ =
      ∑ i : I, ∑ c : n, ∑ d : n with ε c = ε d, ⟪J i (ρ.E d c u), J i (ρ.E d c v)⟫_ℂ := by
  obtain ⟨D, hD_comm, hD_form⟩ := hJ
  -- For a compact pair (c, d), `E c d` commutes with `D` and has adjoint `E d c`.
  have h_move (c d : n) (hcd : ε c = ε d) (z : H) :
      ⟪u, D (ρ.E c d z)⟫_ℂ = ⟪ρ.E d c u, D z⟫_ℂ := by
    simp [← End.mul_apply D, ← (hD_comm c d hcd).eq, hρ.inner_E_left, hcd]
  suffices h_sum : ∑ c : n, ∑ d : n with ε c = ε d, ⟪u, D (ρ.E c d (ρ.E d c v))⟫_ℂ =
      ∑ c : n, ∑ d : n with ε c = ε d, ⟪ρ.E d c u, D (ρ.E d c v)⟫_ℂ by
    simpa [sum_comm (γ := I), GlModule.casimir, hD_form] using h_sum
  exact sum_congr rfl fun c _ ↦ sum_congr rfl fun d hd ↦ h_move c d (by simpa using hd) _

/-- Every matrix `X` maps step `M_s` of the filtration generated by `x` into step `M_{s+1}`. -/
theorem GlModule.apply_mem_filtration_succ (hy : y ∈ ρ.filtration ε x s) (X : Matrix n n ℂ) :
    ρ X y ∈ ρ.filtration ε x (s + 1) := by
  simpa [ρ.apply_eq_sum X] using
    sum_mem fun a _ ↦ sum_mem fun b _ ↦ smul_mem _ (X a b) (E_mem_filtration_succ hy)

end FiltrationNormBound

end New

/-!
## Growth of Ω_K along the filtration

A large gap of the parameter (`New.HCParam.HasLargeGap`: the gap is at least `gapThreshold n A`) is
assumed where the growth is proved.

* `New.IsDetectingFamily`: a finite family of operators that kills `M_kᗮ`, detects step `k` of the
  filtration, and bounds `Ω_K` from below by `c_K(Λ) + 2 k`.
-/

section CasimirGrowth

open _root_.GRHReadable.Finset _root_.Finset _root_.InnerProductSpace _root_.Submodule _root_.Fintype _root_.Complex _root_.GRHReadable.New.GlModule _root_.Ring

/-- Under `New.IsUnitaryCasimirGe l ρ` (only the invariance of the inner product is used), every
operator `ρ X` maps the orthogonal complement of step `k + 1` of the filtration into that of step
`k`. -/
theorem New.map_mem_orthogonal_filtration {n : Type} [Fintype n] [DecidableEq n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : n → ℤˣ} {l : HCParam ε} {ρ : GlModule n H}
    {x : H} (h : IsUnitaryCasimirGe l ρ) {k : ℕ} {a : H} {X : Matrix n n ℂ}
    (ha : a ∈ (ρ.filtration ε x (k + 1))ᗮ) : ρ X a ∈ (ρ.filtration ε x k)ᗮ := by
  -- The adjoint of `ρ.E c d` is `± ρ.E d c`, which raises the filtration by one step.
  have h_unit (c d : n) : ρ.E c d a ∈ (ρ.filtration ε x k)ᗮ := (mem_orthogonal' _ _).2 fun u hu ↦ by
    rw [h.inner_E_left, inner_left_of_mem_orthogonal (E_mem_filtration_succ hu) ha, mul_zero]
  rw [ρ.apply_eq_sum X]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  exact sum_mem fun c _ ↦ sum_mem fun d _ ↦ smul_mem _ (X c d) (h_unit c d)

/-- A finite family `J` of operators detects step `k` of the filtration
`M_s = ρ.filtration ε x s`. Write `c_K(Λ)` for `l.casimirKValue l.lowestKType`. -/
structure New.IsDetectingFamily {n : Type} [Fintype n] [DecidableEq n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : n → ℤˣ} (l : HCParam ε)
    (ρ : GlModule n H) (x : H) (k : ℕ) {I : Type} [Fintype I] (J : I → Module.End ℂ H) :
    Prop where
  /-- The form `∑ ⟪J_i u, J_i v⟫` is given by an operator that commutes with `𝔨`. -/
  isKInvariantForm : IsKInvariantForm ε ρ J
  /-- Every `J_i` kills the orthogonal complement of `M_k`. -/
  apply_eq_zero : ∀ a ∈ (ρ.filtration ε x k)ᗮ, ∀ i : I, J i a = 0
  /-- On the orthogonal complement of `M_k`, the cross term between `J_i` and one further factor
  `E_qp` is at least `∑ ‖J_i E_qp a‖²`. -/
  cross_term_bound : ∀ a ∈ (ρ.filtration ε x k)ᗮ, ∀ i : I,
    ∑ p : n, ∑ q : n, 2 * ‖J i (ρ.E q p a)‖ ^ 2 ≤
      ∑ p : n, ∑ q : n, ∑ c : n, ∑ d : n with ε c = ε d,
        2 * re ⟪ρ.E d c (J i (ρ.E q p a)), J i (⁅ρ.E q p, ρ.E d c⁆ a)⟫_ℂ
  /-- A vector orthogonal to the earlier steps and killed by every `J_i` is orthogonal to `M_k`. -/
  mem_orthogonal : ∀ a : H, (∀ m < k, a ∈ (ρ.filtration ε x m)ᗮ) → (∀ i : I, J i a = 0) →
    a ∈ (ρ.filtration ε x k)ᗮ
  /-- On vectors orthogonal to the earlier steps, `c_K(Λ) + 2 k` bounds the form of `J` at `Ω_K`
  from below, even after the squares of the commutator terms are subtracted. -/
  casimirK_bound : ∀ a : H, (∀ m < k, a ∈ (ρ.filtration ε x m)ᗮ) →
    (l.casimirKValue l.lowestKType + 2 * k) * ∑ i : I, ‖J i a‖ ^ 2 ≤
      ∑ i : I, ∑ c : n, ∑ d : n with ε c = ε d,
        (‖J i (ρ.E d c a)‖ ^ 2 - ‖⁅ρ.E d c, J i⁆ a‖ ^ 2)

/-- Assume the inner product on `H` is invariant under 𝔲(diag ε) and the Casimir operator
`ρ.casimirK 1` is bounded below by `l.casimirValue` (`New.IsUnitaryCasimirGe l ρ`). If a finite
family `J i` detects step `k` of the filtration `ρ.filtration ε x` generated by `x`, in the sense of
`New.IsDetectingFamily`, then the family of all products `J i * ρ.E q p`, indexed by `(p, q, i)`,
detects step `k + 1`. -/
theorem New.IsDetectingFamily.mul_E {n : Type} [Fintype n] [DecidableEq n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : n → ℤˣ} {l : HCParam ε}
    {ρ : GlModule n H} {x : H} {k : ℕ} {I : Type} [Fintype I] {J : I → Module.End ℂ H}
    (h : IsUnitaryCasimirGe l ρ) (hJ : IsDetectingFamily l ρ x k J) :
    IsDetectingFamily l ρ x (k + 1) fun ((p, q, i) : n × n × I) ↦ J i * ρ.E q p := by
  -- Each `ρ.E q p` lowers orthogonality to the steps of the filtration by one step.
  have h_lower {a : H} (ha : ∀ m < k + 1, a ∈ (ρ.filtration ε x m)ᗮ) (p q : n) :
      ∀ m < k, ρ.E q p a ∈ (ρ.filtration ε x m)ᗮ :=
    fun m hm ↦ map_mem_orthogonal_filtration h (ha (m + 1) (by omega))
  refine { isKInvariantForm := hJ.isKInvariantForm.mul_E h,
           apply_eq_zero := fun a ha ⟨p, q, i⟩ ↦
             hJ.apply_eq_zero (ρ.E q p a) (map_mem_orthogonal_filtration h ha) i,
           cross_term_bound := ?_, mem_orthogonal := fun a ha h_zero ↦ ?_,
           casimirK_bound := fun a ha ↦ ?_ }
  · -- The commutators map `a` into the kernel of `J i`, so `ρ.E q p` moves next to `a`.
    rintro a ha ⟨p, q, i⟩
    have h_kill (X : Matrix n n ℂ) : J i (ρ X a) = 0 :=
      hJ.apply_eq_zero (ρ X a) (map_mem_orthogonal_filtration h ha) i
    have h_swap (Y : Matrix n n ℂ) : J i (ρ Y (ρ.E q p a)) = J i (ρ.E q p (ρ Y a)) := by
      rw [ρ.apply_apply_eq_swap_add_bracket, map_add, h_kill, add_zero]
    simpa [h_swap, ← map_bracket, -map_sub, lie_def] using
      hJ.cross_term_bound (ρ.E q p a) (map_mem_orthogonal_filtration h ha) i
  · -- All `ρ.E q p a` are orthogonal to step `k`, so `a` is orthogonal to step `k + 1`.
    have h_image (p q : n) : a ∈ ((ρ.filtration ε x k).map (ρ.E p q))ᗮ := by
      rintro _ ⟨u, hu, rfl⟩
      simp [h.inner_E_left,
        hJ.mem_orthogonal (ρ.E q p a) (h_lower ha p q) (fun i ↦ h_zero (p, q, i)) u hu]
    simp [filtration, ← inf_orthogonal, ← iInf_orthogonal, ha k k.lt_succ_self, h_image]
  · -- The bound at level `k` for each `ρ.E q p a`, plus the cross-term bound for `a`.
    have h_level :
        ∑ p : n, ∑ q : n,
            (l.casimirKValue l.lowestKType + 2 * k) * ∑ i : I, ‖J i (ρ.E q p a)‖ ^ 2 ≤
          ∑ p : n, ∑ q : n, ∑ i : I, ∑ c : n, ∑ d : n with ε c = ε d,
            (‖J i (ρ.E d c (ρ.E q p a))‖ ^ 2 - ‖⁅ρ.E d c, J i⁆ (ρ.E q p a)‖ ^ 2) :=
      sum_mono fun p ↦ sum_mono fun q ↦ hJ.casimirK_bound (ρ.E q p a) (h_lower ha p q)
    have h_cross :
        ∑ i : I, ∑ p : n, ∑ q : n, 2 * ‖J i (ρ.E q p a)‖ ^ 2 ≤
          ∑ i : I, ∑ p : n, ∑ q : n, ∑ c : n, ∑ d : n with ε c = ε d,
            2 * re ⟪ρ.E d c (J i (ρ.E q p a)), J i (⁅ρ.E q p, ρ.E d c⁆ a)⟫_ℂ :=
      sum_mono fun i ↦ hJ.cross_term_bound a (ha k k.lt_succ_self) i
    -- Expand the square of `⁅E_dc, J_i E_qp⁆ a = ⁅E_dc, J_i⁆ (E_qp a) + J_i ⁅E_dc, E_qp⁆ a`.
    have h_expand (i : I) (p q c d : n) :
        ‖J i (ρ.E q p (ρ.E d c a))‖ ^ 2 - ‖⁅ρ.E d c, J i * ρ.E q p⁆ a‖ ^ 2 =
          ‖J i (ρ.E d c (ρ.E q p a))‖ ^ 2 - ‖⁅ρ.E d c, J i⁆ (ρ.E q p a)‖ ^ 2 +
            2 * re ⟪ρ.E d c (J i (ρ.E q p a)), J i (⁅ρ.E q p, ρ.E d c⁆ a)⟫_ℂ := by
      simp [lie_def, norm_sub_sq (𝕜 := ℂ)]
      ring
    simp only [sum_prod_type, Module.End.mul_apply, h_expand, sum_add_distrib]
    simpa [↓sum_comm (α := I), mul_add, add_mul, ← mul_sum, sum_add_distrib, add_assoc]
      using add_le_add h_level h_cross

end CasimirGrowth

/-!
## Analytic vectors and adjoints for invariant forms

The vanishing of coefficient maps on highest vectors, and links between a representation `ϖ` of
`New.USign ε`, the unitary group of `diag ε`, and the `gl n`-module `ρ` that is its derivative
along `ι` (`New.IsDerivedAction`).

* `New.IsDerivedAction.isCoeffMap`: `g ↦ φ ∘ ϖ g ∘ ι` is a coefficient map for each continuous
  linear `φ`.
-/

section AnalyticVectors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.InnerProductSpace _root_.Fintype _root_.Matrix.Norms.L2Operator _root_.Real _root_.Int

namespace New

variable {n : Type} [Fintype n] [DecidableEq n]
  {M X H : Type*} [AddCommGroup M] [Module ℂ M]
  {ε : n → ℤˣ} {l : HCParam (n := n) ε}
  {ρ : GlModule n M} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup H]
  {ϖ : USign ε →* X →L[ℂ] X} {ι : M →ₗ[ℂ] X} {B : X →L⋆[ℂ] X →L[ℂ] ℂ} {A : ℕ}

/-- If `ρ` is the derivative of `ϖ` along `ι` (at `1`), then `v ↦ φ (ϖ g (ι v))` is a coefficient
map for `ρ` (at every point of the group), for each continuous linear map `φ`. -/
theorem IsDerivedAction.isCoeffMap (hd : IsDerivedAction ϖ ι ρ) [NormedSpace ℂ H] (φ : X →L[ℂ] H) :
    ρ.IsCoeffMap fun g : U (signMatrix ε) ↦ (φ ∘L ϖ g).toLinearMap ∘ₗ ι := by
  intro g Y v t
  -- one-parameter group law, to move the base point of the derivative from `0` to `t`
  have h_exp (s : ℝ) : expU (s • Y) = expU (t • Y) * expU ((s - t) • Y) := by
    ext; simp [← exp_add_of_commute, ← add_smul, commute_iff_eq, smul_comm t]
  have h_shift : HasDerivAt (fun s : ℝ ↦ ϖ (expU ((s - t) • Y)) (ι v)) (ι (ρ Y v)) t :=
    .comp_sub_const t t (by simpa using hd Y v)
  have h_fun (s : ℝ) : φ (ϖ (g * expU (s • Y)) (ι v)) =
      (φ ∘L ϖ (g * expU (t • Y))) (ϖ (expU ((s - t) • Y)) (ι v)) := by
    simp [rep_apply_apply, -map_mul, mul_assoc, ← h_exp]
  simpa [h_fun, -map_mul] using h_shift.map_clm (φ ∘L ϖ (g * expU (t • Y)))
 
/-- The invariant form `B` of a unitary representation `ϖ` (`New.IsUnitaryRep A ϖ B`: `B` is
conjugate symmetric, positive definite and `ϖ`-invariant; `A` is not used here) is the inner product
of an inner product space `H`, in the universe of `X` and linearly isomorphic to `X`, and the group
acts by isometries of its norm. `H` need not be complete, and `j` need not be a homeomorphism. Here
`type_of% X` is the type universe in which `X` lives. -/
theorem IsUnitaryRep.exists_innerProductSpace (hp : IsUnitaryRep A ϖ B) :
    ∃ (H : type_of% X) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (j : X ≃ₗ[ℂ] H),
      (∀ x y : X, ⟪j x, j y⟫_ℂ = B x y) ∧ ∀ (g : USign ε) (x : X), ‖j (ϖ g x)‖ = ‖j x‖ := by
  -- Take `X` itself, with the norm and the inner product defined by `B`, and `j = 1`.
  let core : InnerProductSpace.Core ℂ X :=
    { inner x y := B x y
      conj_inner_symm x y := hp.conj_symm y x
      re_inner_nonneg x := by by_cases hx : x = 0 <;> simp [hx, hp.pos, le_of_lt]
      add_left := by simp
      smul_left := by simp
      definite x hx := by_contra fun h_ne ↦ by simpa [hx] using hp.pos x h_ne }
  refine ⟨X, Core.toNormedAddCommGroup (cd := core), .ofCore _, 1, fun x y ↦ rfl, fun g x ↦ ?_⟩
  -- the new norm is `√(B x x).re`, and `B` is invariant
  exact congrArg Real.sqrt (congrArg Complex.re (hp.invariant g x x))

/-- For a form `B` invariant under `ϖ` (`New.IsUnitaryRep A ϖ B`; only the invariance is used), the
adjoint of `ϖ g` is `ϖ g⁻¹`. -/
theorem IsUnitaryRep.form_apply_eq_form_inv_apply (hp : IsUnitaryRep A ϖ B) (g : USign ε)
    (x y : X) : B x (ϖ g y) = B (ϖ g⁻¹ x) y := by
  simp [← hp.invariant g⁻¹ x, rep_apply_apply]

/-- For the invariant form `B` (`New.IsUnitaryRep A ϖ B`: conjugate symmetric, positive definite,
`ϖ`-invariant) of a representation `ϖ` with derivative `ρ` along `ι`, the adjoint of `E a b` is
`ε a ε b E b a`. -/
theorem IsDerivedAction.form_E_eq_sign_mul (hp : IsUnitaryRep A ϖ B)
    (hd : IsDerivedAction ϖ ι ρ) (a b : n) (v w : M) :
    B (ι (ρ.E a b v)) (ι w) = (ε a * ε b).val * B (ι v) (ι (ρ.E b a w)) := by
  -- Differentiating `B (ϖ (exp tY) v) w = B v (ϖ (exp (-tY)) w)` at `t = 0`: the Lie algebra of
  -- `U(ε)` acts by skew operators.
  have h_skew (Y : unitaryLie (signMatrix ε)) : B (ι (ρ Y.1 v)) (ι w) = -B (ι v) (ι (ρ Y.1 w)) := by
    have h_inv (Z : unitaryLie (signMatrix ε)) : expU (-Z) = (expU Z)⁻¹ := by
      simp [Subtype.ext_iff, Units.ext_iff, ← Matrix.exp_neg]
    refine HasDerivAt.unique (f := fun t : ℝ ↦ B (ϖ (expU (t • Y)) (ι v)) (ι w)) (x := 0) ?_ ?_
    · simpa [hp.conj_symm] using ((hd Y v).map_clm (B (ι w))).star
    · simpa [h_inv, hp.form_apply_eq_form_inv_apply] using (hd (-Y) w).map_clm (B (ι v))
  have h_mem (z : ℂ) :
      (z * ε b) • single a b 1 - (star z * ε a) • single b a 1 ∈ unitaryLie (signMatrix ε) := by
    ext i j
    simp [signMatrix]
    grind
  have key (z : ℂ) : star z * ε b * B (ι (ρ.E a b v)) (ι w) - z * ε a * B (ι (ρ.E b a v)) (ι w) =
      star z * ε a * B (ι v) (ι (ρ.E b a w)) - z * ε b * B (ι v) (ι (ρ.E a b w)) := by
    simpa [-smul_single] using h_skew ⟨_, h_mem z⟩
  have h_I : star Complex.I = -.I := Complex.conj_I
  -- in `key 1 + I * key I` the terms with `ρ.E b a v` and `ρ.E a b w` cancel
  push_cast
  grind [key 1, key .I, star_one ℂ, Complex.I_mul_I,
    show (ε b : ℂ) * ε b = 1 from mod_cast Int.units_coe_mul_self (ε b)]

end New

end AnalyticVectors
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Theta.FockDualPair
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fock space oscillator actions, joint harmonics and Fischer decomposition

This file treats polynomials in the variables of `T : New.FockDualPair`, indexed by rows `r : R` and
columns `c : C`. It defines the oscillator action `New.FockDualPair.oscRows` of `gl R` on the rows.
It also defines matched parameters and joint harmonics for the theta correspondence of
`U(ε) × U(ε')`, and proves that these notions are symmetric under `New.FockDualPair.swap`. A
Fischer-type analysis of orthogonal complements in bounded degree gives criteria for the Laplacians
to vanish.

## Main definitions and results

* `New.FockDualPair`, `New.FockDualPair.swap`: the data of the dual pair, and the data with
  `globalSign` negated and rows and columns exchanged.
* `New.FockDualPair.oscRows`: the action of `gl R` on the rows. The action of `gl C` on the columns
  is `oscRows` of `swap`, and its matrix units are given by `New.FockDualPair.swap_oscRows_E`.
* `New.FockDualPair.IsMatchedPair`, `New.IsMatch`: when the parameters `l = 2λ` and `l' = 2λ'`
  correspond.
* `New.FockDualPair.IsTermwiseHarmonic`, `New.IsJointHarmonic`: termwise harmonic polynomials, and
  joint harmonics that are highest for the lowest `K`-types `l.lowestKType` and `l'.lowestKType`.
  The signs `ε` and `ε'` are carried by the types of `l` and `l'`.
* `New.Fischer.fockLaplacian_eq_zero`, `New.Fischer.isLaplaceHarmonic_of_isKHighest`: criteria for
  the Laplacians `New.FockDualPair.fockLaplacian` to vanish.

Notions from other files:
* `New.HCParam.HasGap`: `l.HasGap h` says that the entries of `l = 2λ` are distinct and congruent to
  `n − 1` mod 2, where `n` is their number, and `|λ_i − λ_j| ≥ h` whenever `ε_i ≠ ε_j`.
* `New.HCParam.IsKHighest`: `x` is a `K`-highest vector of weight `ν`: each `E a a` acts on it by
  `ν a`, and it is killed by the compact raising operators, the `E a b` with `ε a = ε b` and
  `l b < l a`. The second condition alone is `New.GlModule.IsCompactPrimitive`.
* `New.HCParam.lowestKType`: for a parameter `l = 2λ`, the integer vector `λ + ρ − 2ρ_c`, which is
  the highest weight of the lowest `K`-type.
* `New.fockPairing`: the bilinear form `⟨P, Q⟩ = P(∂)Q(0)` on polynomials, for which monomials are
  orthogonal and `⟨x^d, x^d⟩ = d!`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Theta.LocalCorrespondence` for sources.
-/

noncomputable section

namespace New

/-!
## Oscillator actions, matched parameters and joint harmonics

`New.Fock.glOp η a b` is `raiseOp η a * lowerOp η b`, and `New.Fock.raiseOp η a` and
`New.Fock.lowerOp η a` are `X a` and `∂ a` if `η a = 1`, and `-∂ a` and `X a` otherwise.
-/

section OscillatorDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.Fock _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.GlModule

/-! ### Dual pair data and signs of the variables -/

export FockDualPair (vacuumWeight oscRowsUnit oscRows oscRows_E fockLaplacian polarisation
  IsMatchedPair IsTermwiseHarmonic swap_oscRows_E)

end OscillatorDefs

/-!
## Swap symmetry, Laplacians and Fischer decomposition in Fock space

On polynomials `⟪P, Q⟫` is the Fischer inner product `fockPairing (conj P) Q`, for which `X i` is
adjoint to `∂_i`. For it, `New.Fischer.perpInDegree j G` is the orthogonal complement of `G` in
degree at most `j`.

* `New.Fischer.oscRows_E_eq_polarisation_sub`: the compact matrix units, expressed by polarisations
  and the vacuum weight `New.FockDualPair.vacuumWeight`.
-/

section FischerDecomposition

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.InnerProductSpace _root_.GRHReadable.New.Fock _root_.Submodule _root_.Int _root_.Finset.Int _root_.Complex _root_.ComplexOrder _root_.Pi _root_.Finset.Pi

section

variable {R C : Type} {ι : Type _} [Fintype R] [Fintype C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ} {T : FockDualPair (R := R) (C := C) ε ε' ι}

variable [DecidableEq R] [DecidableEq C]

namespace Fischer

/-! ### Degree filtration and vanishing of the Laplacians -/

/-- The inductive step in Fischer's argument. Let `G` contain all polynomials of degree
less than `j`, let `P` have degree at most `j` and be orthogonal to the part of `G` of degree at
most `j`, and let `ε a ≠ ε b`. Let `Q = fockLaplacian a b P`, the sum of the `-∂_ac ∂_bc P` over
the columns `c` where `(a, c)` has sign `-1`. If `Q ∈ G` implies `E b a Q ∈ G` for the row action,
then `Q = 0`. -/
theorem fockLaplacian_eq_zero {a : R} {G : Submodule ℂ (MvPolynomial ι ℂ)} {j : ℤ} {b : R}
    {P Q : MvPolynomial ι ℂ} (ih : ∀ k : ℤ, k < j → polyDegreeLE k ≤ G)
    (hP : P ∈ perpInDegree j G) (hab : ε a ≠ ε b) (hQ : Q = T.fockLaplacian a b P)
    (hG : Q ∈ G → T.oscRows.E b a Q ∈ G) : Q = 0 := by
  -- The matrix unit `E b a` sends `Q` to `± ∑ c, A c` (with `A` as below). This sum lies in `G`
  -- and has degree at most `j`, so it is orthogonal to `P`; and `⟪Q, Q⟫ = -∑ c, ⟪A c, P⟫`.
  let A (c : C) : MvPolynomial ι ℂ := glOp T.indexSign (T.varEquiv (b, c)) (T.varEquiv (a, c)) Q
  obtain ⟨hP_perp, hP_deg⟩ := hP
  have hQ_sum :
      Q = ∑ c with T.varSign (a, c) = -1,
        glOp T.indexSign (T.varEquiv (a, c)) (T.varEquiv (b, c)) P :=
    hQ.trans (LinearMap.sum_apply ..)
  have h_sign (c : C) : T.varSign (b, c) = -T.varSign (a, c) := by
    simp [pairSign, (units_ne_iff_eq_neg.1 hab.symm)]
  have h_η (r : R) (c : C) : T.indexSign (T.varEquiv (r, c)) = T.varSign (r, c) := by simp
  have hQ_deg : Q ∈ polyDegreeLE (j - 2) := by
    rw [hQ_sum]
    exact sum_mem fun c hc ↦ glOp_mem_polyDegreeLE hP_deg (by grind [Units.val_neg, Units.val_one])
  have hA_deg (c : C) : A c ∈ polyDegreeLE j :=
    glOp_mem_polyDegreeLE hQ_deg (by grind [units_natAbs])
  -- The sum lies in `G`, since `Q ∈ G` by its degree and `E b a Q = σ • ∑ c, A c`.
  have hA_sum : ∑ c, A c ∈ G := by
    rw [← smul_mem_iff G (s := (T.globalSign : ℂ)) (by simp)]
    simpa [A, oscRows_E, oscRowsUnit, Ne.symm hab, ne_of_apply_ne ε hab.symm,
      -FockDualPair.indexSign]
      using hG (ih (j - 2) (by lia) hQ_deg)
  have h_term (c : C) :
      (if T.varSign (a, c) = -1 then ⟪Q, glOp T.indexSign (T.varEquiv (a, c)) (T.varEquiv (b, c))
        P⟫_ℂ
        else 0) = -⟪A c, P⟫_ℂ := by
    split_ifs with hc
    · -- Here the two operators are `-∂ ∂` and `X * X`, and `X` is adjoint to `∂`.
      simp [A, glOp, h_sign, hc, raiseOp, lowerOp]
    · -- Here `A c` is `-∂ ∂ Q`, of degree at most `j - 4`, so it lies in `G`.
      have hA_low : A c ∈ polyDegreeLE (j - 4) := glOp_mem_polyDegreeLE hQ_deg
        (by grind [Units.val_neg, Units.val_one, units_eq_one_or (T.varSign (a, c))])
      rw [hP_perp _ ⟨hA_deg c, ih _ (by lia) hA_low⟩, neg_zero]
  rw [← inner_self_eq_zero (𝕜 := ℂ)]
  calc ⟪Q, Q⟫_ℂ
      = ⟪Q, ∑ c with T.varSign (a, c) = -1,
          glOp T.indexSign (T.varEquiv (a, c)) (T.varEquiv (b, c)) P⟫_ℂ := by rw [← hQ_sum]
    _ = ∑ c, -⟪A c, P⟫_ℂ := by rw [inner_sum, sum_filter, sum_congr rfl fun c _ ↦ h_term c]
    _ = 0 := by
        rw [sum_neg_distrib, ← sum_inner, hP_perp _ ⟨sum_mem fun c _ ↦ hA_deg c, hA_sum⟩, neg_zero]

end Fischer

end

end FischerDecomposition

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.SelmerModules
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- Only finitely many places of `E` divide the prime `ℓ`. -/
instance instFintypeElemFinPlacePlacesDividing : Fintype (placesDividing E ℓ) := (finite_natCast_mem ℓ).fintype

/-! ### Characters that come from the norm-one torus -/

/-! ### Twists and Selmer modules -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.PolynomialVectors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.discreteTopology_Gamma _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Polynomial vectors in Fock space: inner product, density and Weil derivative

The polynomial vectors v_P = `New.Fock.polyVector` ε P lie in the Fock space `New.Fock.fockSpace`
with signs ε. On this space U(ε) acts by the Weil representation ω₀ = `New.Fock.realWeil`.

## Main definitions and results

* `New.Fock.fockMatrixCoeff_raiseOp`, `New.Fock.fockMatrixCoeff_lowerOp`: how the operators
  `New.Fock.raiseOp`, `New.Fock.lowerOp` (multiplication by X_a or differentiation, according to
  the sign ε_a) move across ω₀(u) in a matrix coefficient `New.Fock.fockMatrixCoeff`.
* `New.Fock.fockInner_X_mul`, `New.Fock.fockInner_polyVector`: X_i is adjoint to ∂_i, so ⟨v_P, v_Q⟩
  is the Fischer pairing (P̄(∂)Q)(0). For monomials see `New.Fock.fockInner_polyVector_monomial`.
* `New.Fock.denseRange_polyVector`: the vectors v_P are dense.
* `New.Fock.hasDerivAt_realWeil`: along a curve in U(ε) through 1 with velocity Y, ω₀ has derivative
  v_Q on v_P, where Q = `New.Fock.weilDeriv` ε Y P.

The action of block diagonal isometries on the v_P by substitution is
`New.Fock.realWeil_polyVector_of_mem_blockDiagAlg` in `Lib.Weil.DualPair.WeilAction`.

Notions from other files:
* `New.Fock.vacVector`: The Gaussian exp(−|x|²/2) regarded as an element of the Fock space.
* `New.USign`: For a vector of signs ε, the unitary group U(J) of the diagonal matrix J=diag(ε).

## Relation to the literature

Known; see `Lib.Weil.Fock.OscillatorPair` for sources.
-/

namespace New.Fock

/-! ## The inner product of polynomial vectors and their density -/

/-!
## The derivative of the real Weil representation on polynomial vectors

`New.Fock.hasDerivAt_realWeil`: along a curve in U(ε) through 1 with velocity Y, ω₀ acts on v_P with
derivative v_Q, where Q = ∑ Y_ab A_a B_b P (`New.Fock.weilDeriv`). The two sides are compared
through their inner products with the dense family of the v_R, using
`New.Fock.fockMatrixCoeff_raiseOp` and `New.Fock.fockMatrixCoeff_lowerOp`.
-/

section FockDerivative

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Int _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] {ε : ι → ℤˣ}

/-- The relation `New.Fock.fockMatrixCoeff_raiseOp`, differentiated along a
curve γ in U(ε) with γ(0) = 1 whose matrix has derivative Y at 0. Here `hD` says that ⟨v_Q, D P⟩
is the derivative at 0 of the matrix coefficient ⟨v_Q, ω₀(γ(t))v_P⟩ for all polynomials Q, P. Then
⟨v_Q, D(A_j P)⟩ = Σ_i Y_ij ε_i ⟨v_{B_i Q}, v_P⟩ + ε_j ⟨v_{B_j Q}, D P⟩, with
A_a = `New.Fock.raiseOp` ε a and B_a = `New.Fock.lowerOp` ε a. -/
lemma fockInner_raiseOp_eq_of_hasDerivAt [DecidableEq ι] {γ : ℝ → USign ε}
    {Y : Matrix ι ι ℂ} (hγ_zero : γ 0 = 1)
    (hγ : HasDerivAt (fun t : ℝ ↦ ((γ t : GL ι ℂ) : Matrix ι ι ℂ)) Y 0)
    {D : MvPolynomial ι ℂ → fockSpace ε}
    (hD : ∀ Q P : MvPolynomial ι ℂ,
      HasDerivAt (fun t : ℝ ↦ fockMatrixCoeff (γ t) Q P) (fockInner Q (D P)) 0)
    (j : ι) (P Q : MvPolynomial ι ℂ) :
    fockInner Q (D (raiseOp ε j P)) =
      ∑ i : ι, Y i j * ε i * fockInner (lowerOp ε i Q) (polyVector ε P) +
        ε j * fockInner (lowerOp ε j Q) (D P) := by
  have entry (a b : ι) : HasDerivAt (fun t : ℝ ↦ ((γ t : GL ι ℂ) : Matrix ι ι ℂ) a b) (Y a b) 0 :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hγ a) b
  -- The right side of the relation at `γ t`, differentiated by the product rule.
  have sum_deriv : HasDerivAt
      (fun t : ℝ ↦ ∑ i : ι,
        ((γ t : GL ι ℂ) : Matrix ι ι ℂ) i j * ε i * fockMatrixCoeff (γ t) (lowerOp ε i Q) P)
      (∑ i : ι, (Y i j * ε i * fockMatrixCoeff (γ 0) (lowerOp ε i Q) P +
        ((γ 0 : GL ι ℂ) : Matrix ι ι ℂ) i j * ε i * fockInner (lowerOp ε i Q) (D P))) 0 :=
    .fun_sum fun i _ ↦ ((entry i j).mul_const _).fun_mul (hD _ P)
  -- `fockMatrixCoeff_raiseOp` at each `γ t` says that the two curves agree, so their derivatives
  -- do; at `γ 0 = 1` only the term `i = j` of the second sum remains.
  simpa [one_apply, hγ_zero, sum_add_distrib] using (hD Q (raiseOp ε j P)).unique
    (sum_deriv.congr_of_eventuallyEq
      (.of_forall fun t : ℝ ↦ fockMatrixCoeff_raiseOp (γ t) P Q j))

/-- The relation `New.Fock.fockMatrixCoeff_lowerOp`, differentiated along a
curve γ in U(ε) with γ(0) = 1 whose matrix has derivative Y at 0, with `hD` as in
`fockInner_raiseOp_eq_of_hasDerivAt`: ε_j ⟨v_Q, D(B_j P)⟩ = Σ_i conj(Y_ij) ⟨v_{A_i Q}, v_P⟩ +
⟨v_{A_j Q}, D P⟩. -/
lemma fockInner_lowerOp_eq_of_hasDerivAt [DecidableEq ι] {γ : ℝ → USign ε}
    {Y : Matrix ι ι ℂ} (hγ_zero : γ 0 = 1)
    (hγ : HasDerivAt (fun t : ℝ ↦ ((γ t : GL ι ℂ) : Matrix ι ι ℂ)) Y 0)
    {D : MvPolynomial ι ℂ → fockSpace ε}
    (hD : ∀ Q P : MvPolynomial ι ℂ,
      HasDerivAt (fun t : ℝ ↦ fockMatrixCoeff (γ t) Q P) (fockInner Q (D P)) 0)
    (j : ι) (P Q : MvPolynomial ι ℂ) :
    ε j * fockInner Q (D (lowerOp ε j P)) =
      ∑ i : ι, starRingEnd ℂ (Y i j) * fockInner (raiseOp ε i Q) (polyVector ε P) +
        fockInner (raiseOp ε j Q) (D P) := by
  have entry (a b : ι) : HasDerivAt (fun t : ℝ ↦ ((γ t : GL ι ℂ) : Matrix ι ι ℂ) a b) (Y a b) 0 :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hγ a) b
  -- The right side of the relation at `γ t`, differentiated by the product rule.
  have sum_deriv : HasDerivAt
      (fun t : ℝ ↦ ∑ i : ι,
        star (((γ t : GL ι ℂ) : Matrix ι ι ℂ) i j) * fockMatrixCoeff (γ t) (raiseOp ε i Q) P)
      (∑ i : ι, (star (Y i j) * fockMatrixCoeff (γ 0) (raiseOp ε i Q) P +
        star (((γ 0 : GL ι ℂ) : Matrix ι ι ℂ) i j) * fockInner (raiseOp ε i Q) (D P))) 0 :=
    .fun_sum fun i _ ↦ (entry i j).star.fun_mul (hD _ P)
  -- `fockMatrixCoeff_lowerOp` at each `γ t` says that the two curves agree, so their derivatives
  -- do; at `γ 0 = 1` only the term `i = j` of the second sum remains.
  simpa [one_apply, hγ_zero, sum_add_distrib] using
    ((hD Q (lowerOp ε j P)).const_mul (ε j : ℂ)).unique (sum_deriv.congr_of_eventuallyEq
      (.of_forall fun t : ℝ ↦ fockMatrixCoeff_lowerOp (γ t) P Q j))

end FockDerivative

end New.Fock
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.OscillatorPair
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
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

variable {ε : R → ℤˣ} {ε' : C → ℤˣ} (f : USign ε →* USign ε') (γ : ℤ)

variable {f : USign ε →* USign ε'} {γ : ℤ}

/-- For `g` in U(ε′), the operator norm of the Weil operator `realWeil g` on the Fock space is at
most the norm of the vacuum vector times the modulus of `realMultiplier g`, the conjugate of the
determinant of the negative block of `g`. -/
lemma norm_realWeil_le (g : USign ε') :
    ‖realWeil g‖ ≤ ‖(vacVector : fockSpace ε')‖ * ‖realMultiplier g‖ :=
  norm_weilRep_le (realAction ε') g

/-- Let `f` be a continuous homomorphism from U(ε) to U(ε′) with `‖f g‖ ≤ a * ‖g‖`. Then
`detTwist f γ`, the Weil representation pulled back along `f` and twisted by `det ^ γ`, is strongly
continuous, preserves the positive definite hermitian form `fockInner`, and has operator norm
`O(‖g‖ ^ card C)`. -/
lemma isUnitaryRep_detTwist {a : ℝ}
    (h_norm : ∀ {g : USign ε}, ‖(f g : Matrix C C ℂ)‖ ≤ a * ‖(g : Matrix R R ℂ)‖)
    (hf : Continuous f := by
      rw [continuous_U_iff_matrix]
      fun_prop [kroneckerMap]) :
    IsUnitaryRep (card C) (detTwist f γ) fockInner := by
  refine ⟨fun x ↦ ?_, fun g x y ↦ ?_, conj_modelInner, fun x hx ↦ ?_,
    ‖(vacVector : fockSpace ε')‖ * a ^ card C, fun g ↦ ?_⟩
  · -- Strong continuity.
    change Continuous fun g : USign ε ↦ (g : Matrix R R ℂ).det ^ γ • realWeil (f g) x
    fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero])
  · -- `realWeil` preserves the form, and the determinant has modulus one.
    have h_det : (g : Matrix R R ℂ).det ^ γ * starRingEnd ℂ (g : Matrix R R ℂ).det ^ γ = 1 := by
      simp [← mul_zpow, RCLike.mul_conj]
    simp [← mul_assoc, h_det]
  · -- The form is a square norm, and it vanishes only at `0`.
    have h_ne : fockInner x x ≠ 0 := mt eq_zero_of_modelInner_self hx
    simp only [modelInner_self, Complex.ofReal_ne_zero, Complex.ofReal_re] at h_ne ⊢
    positivity
  · -- The determinant has modulus one, and the multiplier grows at most like `‖f g‖ ^ card C`.
    calc ‖detTwist f γ g‖ = ‖realWeil (f g)‖ := by simp [norm_smul]
      _ ≤ ‖(vacVector : fockSpace ε')‖ * ‖realMultiplier (f g)‖ := norm_realWeil_le (f g)
      _ ≤ ‖(vacVector : fockSpace ε')‖ * a ^ card C * ‖(g : Matrix R R ℂ)‖ ^ card C := by
        grw [mul_assoc, ← mul_pow, norm_realMultiplier_le, h_norm]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {η : ι → ℤˣ} (T : FockDualPair ε ε' ι)
  (π : USign ε →* fockSpace η →L[ℂ] fockSpace η)

/-! ### Oscillator pairs -/

/-- π is a strongly continuous representation of U(ε) on the Fock space with variables ι, which
preserves the form `New.Fock.fockInner` and has norm O(‖g‖ ^ |ι|). Its derivative on polynomials is
the row action `New.FockDualPair.oscRows` of the dual pair data `T` (a sign, two constants and a
bijection of R × C with ι), and ⟨v_P, π(z) v_P⟩ > 0 for z positive definite and P ≠ 0 satisfying
`New.FockDualPair.IsTermwiseHarmonic`. -/
structure _root_.GRHReadable.New.OscillatorRep where
  /-- π is strongly continuous, preserves the positive definite hermitian form `fockInner`, and has
  norm O(‖g‖ ^ |ι|). -/
  unitary_rep : IsUnitaryRep (card ι) π fockInner
  /-- On the vectors v_P of polynomials P, the derivative of π is the action `oscRows` on the
  rows. -/
  derives : IsDerivedAction π (polyVector η) T.oscRows
  /-- ⟨v_P, π(z) v_P⟩ > 0 for z positive definite and P ≠ 0 satisfying `IsTermwiseHarmonic`: no
  monomial of P has two variables of one column from rows of opposite signs. -/
  inner_pos (P : MvPolynomial ι ℂ) (z : USign ε) (hP_ne : P ≠ 0)
    (hP_harmonic : T.IsTermwiseHarmonic P) (hz_pos : (z : Matrix R R ℂ).PosDef) :
    0 < fockInner (polyVector η P) (π z (polyVector η P))

/-- π of U(ε) and π′ of U(ε′) are commuting representations on one Fock space, each a
`New.OscillatorRep`. π acts on the rows, with the data `T`, whose sign is `T.globalSign` and whose
constant on the rows is `T.rowShift`, and π′ acts on the columns, with the data `T.swap`, whose
sign is `-T.globalSign` and whose constant on the rows is `T.columnShift`. -/
structure _root_.GRHReadable.New.OscillatorPair (π' : USign ε' →* fockSpace η →L[ℂ] fockSpace η) extends
    OscillatorRep T π where
  /-- π' has the same properties for `T.swap`, the columns read as rows. -/
  column_rep : OscillatorRep T.swap π'
  /-- π and π' commute. -/
  commute (g : USign ε) (h : USign ε') : Commute (π g) (π' h)

/-! ### The left and right actions on matrices -/

variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] {ε : R → ℤˣ}
  {ε' : C → ℤˣ}

/-- Let η be signs on the R × C matrix entries, and `weilDeriv η` the derivative of the Weil
representation on polynomials. It sends `E_ab ⊗ 1`, with `E_ab = single a b 1` a matrix unit in the
rows, to the sum over the columns `c` of the operators `glOp η (a, c) (b, c)`, that is, of the
images under `weilDeriv η` of the matrix units at ((a, c), (b, c)), so `glOp η i j` is A_i B_j. -/
lemma weilDeriv_single_kronecker_one (η : R × C → ℤˣ) (a b : R) :
    weilDeriv η (single a b 1 ⊗ₖ 1) = ∑ c : C, glOp η (a, c) (b, c) := by
  simp [weilDeriv, sum_prod_type, single_apply, ite_and, Matrix.one_apply]

/-- Let η be signs on the R × C matrix entries, and `weilDeriv η` the derivative of the Weil
representation on polynomials. It sends `1 ⊗ E_ab`, with `E_ab = single a b 1` a matrix unit in the
columns, to the sum over the rows `r` of the operators `glOp η (r, a) (r, b)`, that is, of the
images under `weilDeriv η` of the matrix units at ((r, a), (r, b)), so `glOp η i j` is A_i B_j. -/
lemma weilDeriv_one_kronecker_single (η : R × C → ℤˣ) (a b : C) :
    weilDeriv η (1 ⊗ₖ single a b 1) = ∑ r : R, glOp η (r, a) (r, b) := by
  simp [weilDeriv, sum_prod_type, single_apply, ite_and, Matrix.one_apply, mul_comm]

end New.Fock
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.SplitHecke
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- For a sequence t_i in a complex vector space and X ∈ ℂ, the sum ∑_{i=0}^{n} (−X)^i
q^{binom(i,2)} t_i, with q the order of the residue field at w and n the number of elements of the
index type `n`. -/
noncomputable def heckePolyEval (t : ℕ → W) (X : ℂ) : W :=
  ∑ i ∈ Finset.range (Fintype.card n + 1), ((-X) ^ i * w.q ^ i.choose 2) • t i

end HeckePolynomial

/-!
## Spherical eigenvectors and adjoints of the Hecke polynomial

Eigenvectors of the `T_{w,i}` and of the Hecke polynomial, equivariant maps and adjoints.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Levels
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Place data, floor measures and depth

A place datum `F` fixes a unit M, a compact set K and a basis adapted to the frame. The group
measure is built floor by floor: floor `l ≤ ϱ` chooses the frame vector f_l on its quadric and an
element of the Heisenberg group along it, and floor ϱ + 1 carries the measure of H. The letters
Y^(l), K and M are those of the head of `New.Spanning.Frames.Lengths`.

Notions from other files:
* G = `T.G` is the unitary group of `T.splitGram`, a hermitian form with ϱ = `𝔰.ϱ` hyperbolic pairs
  e_a, e*_a; its basis vectors are indexed by `𝔰.BesselIndex`, and n = `𝔰.n` is ϱ + 1.
* G^(l) = `floorGroup l` is the group of isometries that fix the basis vectors of floor below l;
  H = `besselH` is G^(ϱ+1).
* R^(l) = `partialUnitriangularGroup l` is the group of isometries that are unitriangular on the
  first l frame vectors, and U = `besselU` is the Bessel unipotent group.
* `orbitPoint b g` is the vector g⁻¹ f_b, where f_b is the frame vector of floor b, and
  `F.floorQuadricMeasure b` is the measure on the quadric through f_b.
* η_l = `heisenbergMeasure l` is the measure of the Heisenberg group of floor l, and `weylLaw l` is
  a measure carried by the inverse Weyl elements of floor l.

## Main definitions and results

* `New.Floors.PlaceData`, `New.Floors.PlaceData.floorMeasure`, `New.Floors.PlaceData.groupMeasure`:
  the data and the measures.
* `New.Floors.PlaceData.IsNear`, `New.Floors.PlaceData.IsStable`,
  `New.Floors.PlaceData.stableProducts`, `New.Floors.PlaceData.depth`,
  `New.Floors.PlaceData.depthWeight`: points near K, stable vectors, their products with e_a, depth
  and the weight.
* `New.Floors.PlaceData.measurePreserving_orbitPoint`: a floor measure maps to the measure of the
  quadric.
* `New.Floors.PlaceData.partialGroupMeasure_mconv_dirac`,
  `New.Floors.PlaceData.lintegral_partialGroupMeasure_weylElem_inv_mul`: invariance on the right,
  and invariance under a Weyl element on the left for the lower floors, for integrals of functions
  fixed on the left by G^(j), when the group measure is Haar.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

section LevelGauge

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.BesselIndex _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.Function _root_.Function _root_.Filter

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  (ι : Type) [Fintype ι] [DecidableEq ι] {𝔰 : Shape} (T : 𝔰.Form A) (m : ℕ)
  [IsHermitianUnit T.splitGram] {l i j : ℕ}

/-!
## Place data, floor measures and their invariance

`New.Floors.descConv σ a i` is the convolution `σ (a + i - 1) ∗ ⋯ ∗ σ a`, and `η_l` is
`New.Floors.Place.heisenbergMeasure l`.
-/

variable {ι T m} {ν ρ : Measure T.G} [SFinite ν] [SFinite ρ]
  {s : T.G} {S : Subgroup T.G} {f Φ : T.G → ℝ≥0∞} (F : PlaceData ι T m) (b : Fin 𝔰.n)

namespace PlaceData

/-- The measure `F.topFloorMeasure` of the top floor is carried by G^(ϱ) = `floorGroup 𝔰.ϱ`. -/
lemma ae_topFloorMeasure_mem_floorGroup (F : PlaceData ι T m) : ∀ᵐ x : T.G ∂F.topFloorMeasure,
  x ∈ floorGroup 𝔰.ϱ :=
  F.topFloorMeasure_mem_and_map_eq.left

/-- The measure `F.measureH` is carried by H = `besselH`, the fixer of the hyperbolic pairs and the
last frame vector. -/
lemma ae_measureH_mem_besselH (F : PlaceData ι T m) : ∀ᵐ x : T.G ∂F.measureH, x ∈ besselH :=
  F.measureH_mem_and_invariant_and_le_one.left

/-- Every floor measure is s-finite. -/
instance instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure : SFinite (F.floorMeasure l) := by
  fun_cases floorMeasure
  all_goals infer_instance

/-- A point g is near at j if R^(j) g meets K = `F.boxSet`, where R^(j) =
`partialUnitriangularGroup j`. -/
def IsNear (j : ℕ) (g : T.G) : Prop := ∃ ξ ∈ T.partialUnitriangularGroup j, ξ * g ∈ F.boxSet

/-- The class of ω in Y^(l) is stable at g and g', with ω as its lift at g: the vector ω is
orthogonal to the e_b, b < l, and (g⁻¹ ω, g'⁻¹ ω') is a close pair for some ω' that agrees with ω
at all indices k with l ≤ `level k` (for l ≤ ϱ, another lift of the class). -/
def IsStable (l : ℕ) (g g' : T.G) (ω : 𝔰.BesselIndex → A) : Prop :=
  IsOrthogonalBelow l ω ∧ ∃ ω' : 𝔰.BesselIndex → A,
    CongrBelow l ω ω' ∧ (g⁻¹.val.val *ᵥ ω, g'⁻¹.val.val *ᵥ ω') ∈ F.closePairs

/-- The set 𝔡_a at the points x and x y: the products ⟨e_a, ω⟩ with the vectors ω of Y^(a) that are
stable at x and x y. In the place data that are used it is a disc at a real place, and at the finite
places a fractional ideal, contained in the integers if x is near at a + 1. -/
def stableProducts (a : Fin 𝔰.ϱ) (x y : T.G) : Set A :=
  (fun ω : 𝔰.BesselIndex → A ↦ ω (eStar a)) ''
    {ω : 𝔰.BesselIndex → A | F.IsStable a x (x * y) ω}

/-- The depth of the vector e_a at the points x and x y: the inverse of the volume of 𝔡_a. In the
place data that are used it is as follows. At the finite places it is the index of the ideal 𝔡_a if
x is near at a + 1 (`New.Floors.IntegralPlace.IsLargeLatticeData.exists_ideal_depth_eq`). At a real
place it is 1 / π times the infimum of |ζ|² at x plus |ζ|² at x y over the duals ζ of e_a in Y^(a)
(`New.Floors.RealPlaceSizes.depth_eq`). -/
def depth (a : Fin 𝔰.ϱ) (x y : T.G) : ℝ≥0∞ := (volume (F.stableProducts a x y))⁻¹

/-- The weight of length j at the points x and x y: the product of the powers depth^(-s),
s = `F.volumeExponent`, over the first j vectors e_a. -/
def depthWeight (j : ℕ) (x y : T.G) : ℝ≥0∞ :=
  ∏ a : Fin 𝔰.ϱ with a.val < j, (F.depth a x y)⁻¹ ^ F.volumeExponent

/-- The number |g|^(r+1/2), where r = k + 1 + 2 (ϱ - (l + 1)) is the rank of the vector part of the
Heisenberg group of floor l; by default g is the level M. -/
def floorModulus (l : ℕ) (g := F.levelUnit) : ℝ≥0∞ :=
  P.modulus g ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (l + 1))) * P.modulus g ^ (2⁻¹ : ℝ)

variable {F}

/-- The measure θ_l = `F.floorMeasure l` of floor l is concentrated on the group
G^(l) = `floorGroup l`: almost every `x` lies in `floorGroup l`. -/
lemma ae_floorMeasure_mem : ∀ᵐ x : T.G ∂F.floorMeasure l, x ∈ floorGroup l := by
  fun_cases floorMeasure
  · -- below floor ϱ, both factors are carried by G^(l)
    have h_heisenberg : ∀ᵐ x : T.G ∂heisenbergMeasure l, x ∈ floorGroup l :=
      ae_mem_floorUnipotent.mono fun x hx ↦ hx.1
    have h_weyl : ∀ᵐ x : T.G ∂weylLaw l, x ∈ floorGroup l := by
      simp [ae_map_iff measurable_floorWeyl.fun_inv.aemeasurable, measurableSet_floorGroup]
    exact ae_mem_mconv h_weyl h_heisenberg measurableSet_floorGroup
  -- floors ϱ and ϱ + 1 carry `F.topFloorMeasure` and `F.measureH`, the higher ones the Dirac
  -- measure at 1
  case case2 h_floor => simp [ae_topFloorMeasure_mem_floorGroup, h_floor]
  case case3 h_floor => simp [ae_measureH_mem_besselH, h_floor]
  case case4 => simp

/-- Congruence rule for integrals over floor `l`: since `F.floorMeasure l` is carried by the group
G^(l) = `floorGroup l`, the integrand may be changed outside G^(l). -/
@[congr]
lemma lintegral_floorMeasure_congr {μ : Measure T.G} (hμ : F.floorMeasure l = μ)
    (h_eq : ∀ σ ∈ floorGroup l, f σ = Φ σ) :
    lintegral (F.floorMeasure l) f = lintegral μ Φ := by
  rw [← hμ]
  exact lintegral_congr_of_ae_imp ae_floorMeasure_mem h_eq

/-- The measure of floor `𝔰.n = ϱ + 1` is the measure of H. -/
@[simp]
lemma floorMeasure_top : F.floorMeasure 𝔰.n = F.measureH := by simp [floorMeasure]

end PlaceData

end LevelGauge

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Correlations
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.HyperbolicBasis end GRHReadable.New.Floors.HyperbolicBasis
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The scale, near points and partial correlations

The structure `New.Floors.Gauge` collects the few facts about a place that the estimates use. A
correlation is a kernel on pairs of points with a character law; integrating it over the floors from
`l` on gives the partial correlations. The letters G^(l), R^(l), U_(<l) are those of the head of
`New.Spanning.Frames.Lengths`, and K, M those of `New.Spanning.Frames.Levels`.

## Main definitions and results

* `New.Floors.Gauge`, `New.Floors.Gauge.positionsOfSize`: a scale with its constant Λ =
  `Γ.loss`, and the close positions.
* `New.Floors.PlaceData.IsPairingKernel`, `New.Floors.PlaceData.partialCorrelation`: kernels and
  partial correlations.
* `New.Floors.PlaceData.weightedSquare`, `New.Floors.PlaceData.weightedSquareIntegral`: the second
  moments of one frame.
* `New.Floors.Gauge.isBalanced_of_isNear`: near points are balanced.

Notions from other files:
* `New.Floors.PlaceData`: the data of a place, among them the level M = `F.levelUnit`, the compact
  set K = `F.boxSet` of the unitary group G = `T.G`, and the set `F.positions` of the elements by
  which the second point of a pair differs from the first.
* `New.Floors.PlaceData.IsNear`: g is near at j if R^(j) g meets K, for R^(j) =
  `partialUnitriangularGroup j`.
* `New.Floors.PlaceData.floorMeasure`, `New.Floors.PlaceData.quotientMeasureFrom`: the measure of
  floor l on G^(l) = `floorGroup l`, and the convolution of the measures of the floors from l on.
* `New.Floors.Size`: a filtration `ofSize i` of the numbers by size; a vector or a matrix has size i
  if all its entries have.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

section LevelGauge

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.BesselIndex _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.Function _root_.Function _root_.Filter

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {𝔰 : Shape} {T : 𝔰.Form A} {m : ℕ}
  [IsHermitianUnit T.splitGram] (F : PlaceData ι T m)

namespace PlaceData

variable (j : ℕ) (k : T.G → T.G → ℂ) (w x g y : T.G) (K : ℝ≥0∞)

/-- The correlation from floor j on: the integral of k(x g, x y) in x for `F.quotientMeasureFrom j`,
the measure on G that represents the quotient (U ∩ G^(j)) ∖ G^(j), where U = `besselU`. -/
def partialCorrelation : ℂ := ∫ x : T.G, k (x * g) (x * y) ∂F.quotientMeasureFrom j

/-- The rules for a kernel k on G × G and an element w that commutes with G^(j). They hold for the
correlation k(g, y) = ⟪W g, W (w y)⟫ of a Bessel function W. -/
structure IsPairingKernel : Prop where
  /-- The kernel is jointly measurable. -/
  measurable : Measurable ↿k
  /-- For n, n' in U_(<l) = `unipotentBelow l`, putting n before g and n' before y multiplies the
  correlation from floor l + 1 on by ψ((σ₀(w n' w⁻¹) - σ₀(n)) / M), where σ₀ = `simpleRootSum`, ψ is
  the additive character of the place and M = `F.levelUnit` is the level. -/
  equivariance : ∀ {l : ℕ} {n n' : T.G}, n ∈ unipotentBelow l → n' ∈ unipotentBelow l → ∀ g y : T.G,
    F.partialCorrelation (l + 1) k (n * g) (n' * y) =
      ψ (F.levelUnit⁻¹.val * (simpleRootSum (w * n' * w⁻¹) - simpleRootSum n)) *
        F.partialCorrelation (l + 1) k g y
  /-- The element w commutes with G^(j). -/
  conj_eq_self : ∀ s ∈ floorGroup j, w * s * w⁻¹ = s
  /-- The integral of |k(x g, x y)| over the floors from l on has a finite bound that does not
  depend on g and y. -/
  exists_lintegral_le (l : ℕ) :
    ∃ c < ∞, ∀ g y : T.G, ∫⁻ x : T.G, ‖k (x * g) (x * y)‖ₑ ∂F.quotientMeasureFrom l ≤ c
  /-- If the correlation of g and y from floor l on is not zero, then g is near at l. -/
  isNear_of_partialCorrelation_ne_zero : ∀ {l : ℕ} {g y : T.G},
    F.partialCorrelation l k g y ≠ 0 → F.IsNear l g

/-- The function of z that is the inverse of the weight `F.depthWeight j z x` of length j at the
points z and z x if z is near at j, and 0 elsewhere. -/
def invDepthWeight : T.G → ℝ≥0∞ :=
  {z : T.G | F.IsNear j z}.indicator fun z : T.G ↦ (F.depthWeight j z x)⁻¹

/-- The weight of length j times the squared modulus of the correlation from floor j + 1 on, both
taken at the points g and g x. -/
abbrev weightedSquare : ℝ≥0∞ := F.depthWeight j g x * ‖F.partialCorrelation (j + 1) k g (g * x)‖ₑ ^
  2

/-- The function b_j(g) = ∫ (a_j + b_{j+1})(σ g) dθ_j(σ) for j < n = `𝔰.n`, and 0 for j ≥ n, where
a_j is `New.Floors.PlaceData.weightedSquare` at the position x and θ_j = `F.floorMeasure j`. -/
def weightedSquareSum (x : T.G) (j : ℕ) (g : T.G) : ℝ≥0∞ :=
  if j < 𝔰.n then
    ∫⁻ σ : T.G,
      F.weightedSquare j k x (σ * g) + weightedSquareSum x (j + 1) (σ * g) ∂F.floorMeasure j
  else
    0

end PlaceData

/-- The data through which a gauge is used at either kind of place, for the data F: sizes of numbers
for one scale element, together with a number Λ = `loss` whose powers bound moduli and volumes, also
those of the products with close pairs. It is not the length itself: lengths at a point are bounded
by `New.Floors.Size.LengthLeAt`, and at a real place the length is `lengthAt`. The last two fields
are the facts that are proved separately at a real place and at the finite places. -/
structure Gauge extends Size T where
  /-- The constant Λ of the scale: losses are its powers. -/
  loss : ℝ≥0∞
  /-- The set of numbers of size j is compact. -/
  isCompact_ofSize (j : ℕ) : IsCompact (ofSize j)
  /-- Λ is at least 2. -/
  two_le_loss : 2 ≤ loss
  /-- Λ is finite. -/
  loss_ne_top : loss ≠ ∞
  /-- The number m of further hyperbolic pairs is at most 9 n. -/
  pairs_le : m ≤ 9 * 𝔰.n
  /-- The constant `P.kernelBound` in Plancherel's formula is at least 1. -/
  one_le_kernelBound : 1 ≤ P.kernelBound
  /-- The level M has size 1. -/
  levelUnit_mem_ofSize : (F.levelUnit : A) ∈ ofSize 1
  /-- The basis has size 1. -/
  hasMatrixSize_basisMatrix : toSize.HasMatrixSize 1 F.basisMatrix
  /-- The element of trace one, divided by the skew unit, has size 1. -/
  traceOne_div_mem_ofSize : element * skewUnit⁻¹.val ∈ ofSize 1
  /-- The elements of K = `F.boxSet` have size 1. -/
  hasMatrixSize_boxSet ⦃x : T.G⦄ : x ∈ F.boxSet → toSize.HasMatrixSize 1 x.val.val
  /-- For a close pair (ω₁, ω₂), the vectors ω₁ and (ω₁ - ω₂) / M have size 1. -/
  mem_vecsOfSize_of_mem_closePairs ⦃ω₁ ω₂ : 𝔰.BesselIndex → A⦄ : (ω₁, ω₂) ∈ F.closePairs →
    ω₁ ∈ toSize.vecsOfSize 1 ∧ F.levelUnit⁻¹.val • (ω₁ - ω₂) ∈ toSize.vecsOfSize 1
  /-- If 1 / M has size 1, some unit c with inverse of size i + 2 turns any two vectors of size i
  into a close pair. -/
  exists_unit_smul_mem_closePairs (i : ℕ) : F.levelUnit⁻¹.val ∈ ofSize 1 →
    ∃ c : Aˣ, c⁻¹.val ∈ ofSize (i + 2) ∧
      ∀ ω₁ ∈ toSize.vecsOfSize i, ∀ ω₂ ∈ toSize.vecsOfSize i,
        (c.val • ω₁, c.val • ω₂) ∈ F.closePairs
  /-- An invertible number of size j has modulus at most Λ^j. -/
  modulus_le (j : ℕ) (u : Aˣ) : (u : A) ∈ ofSize j → P.modulus u ≤ loss ^ j
  /-- The numbers of size j have volume at most Λ^(j+1). -/
  volume_ofSize_le (j : ℕ) : volume (ofSize j) ≤ loss ^ (j + 1)
  /-- There is room for two blocks among the orthonormal basis vectors. -/
  two_mul_blockRank_le : 2 * F.blockRank ≤ card ι
  /-- The quadrics of a block, of rank p = `F.blockRank`. The volume of A^p disintegrates along the
  standard form into an s-finite kernel, each measure of which gives mass at most Λ^(p (j+1)) to
  the vectors of size j. -/
  exists_blockKernel : ∃ l : ProbabilityTheory.Kernel (skewAdjoint A) (Fin F.blockRank → A),
      ProbabilityTheory.IsSFiniteKernel l ∧ IsDisintegration volume 1 l ∧
      ∀ (β : skewAdjoint A) (j : ℕ), l β (toSize.vecsOfSize j) ≤ loss ^ (F.blockRank * (j + 1))
  /-- Common vectors. For g in K, a position z and ϱ linear forms on X' = `F.FreeIndex → A` (the
  rows of v), let W = `F.commonVectors g z v` be the set of vectors killed by the forms and short
  (`IsShortFrom`) from g and g z. Some φ controls the products ⟨u, ω⟩ with ω ∈ W, in the sense of
  `IsCommonBound`. -/
  exists_commonBound : ∀ g ∈ F.boxSet, ∀ z ∈ F.positions, ∀ v : Matrix (Fin 𝔰.ϱ) F.FreeIndex A,
      ∃ φ : (F.FreeIndex → A) → ℝ≥0∞, F.IsCommonBound toSize loss (F.commonVectors g z v) φ

/-- The constant Λ of a gauge is at least 1. -/
@[simp]
lemma Gauge.one_le_loss (Γ : Gauge F) : 1 ≤ Γ.loss := one_le_two.trans Γ.two_le_loss

/-- The close positions of a gauge Γ for the place datum F: the positions z ∈ `F.positions` for
which the matrix (z - 1) / M has size 1, where M = `F.levelUnit` is the level. -/
def Gauge.positionsOfSize (Γ : Gauge F) : Set T.G :=
  {z ∈ F.positions | Γ.HasMatrixSize 1 (F.levelUnit⁻¹.val • (z.val.val - 1))}

end LevelGauge

end New.Floors

end

section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Sum _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.HyperbolicBasis _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {m i j : ℕ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x σ ξ : T.G}

namespace PlaceData

/-- Being near at j (some element of R^(j) = `partialUnitriangularGroup j` moves the point into
`F.boxSet`) does not change under left multiplication by an element ξ of R^(j). -/
@[simp]
lemma isNear_mul_iff (hξ : ξ ∈ partialUnitriangularGroup j) :
    F.IsNear j (ξ * g) ↔ F.IsNear j g := by
  constructor
  · rintro ⟨η, hη, h_box⟩
    refine ⟨η * ξ, mul_mem hη hξ, ?_⟩
    rwa [mul_assoc]
  · rintro ⟨η, hη, h_box⟩
    refine ⟨η * ξ⁻¹, mul_mem hη (inv_mem hξ), ?_⟩
    rwa [mul_assoc, inv_mul_cancel_left]

open _root_.Pointwise in
/-- The set of points of the unitary group that are near at `j` for the place datum `F` (some
element of `partialUnitriangularGroup j` moves them into the compact set `F.boxSet`) is
measurable. -/
lemma measurableSet_isNear : MeasurableSet {g : T.G | F.IsNear j g} := by
  -- It is the product of the closed subgroup `partialUnitriangularGroup j` with the compact box, so
  -- closed.
  have h_closed : IsClosed (T.partialUnitriangularGroup j : Set T.G) :=
    isClosed_of_entries_eq_one (H := partialUnitriangularGroup j) .rfl
  have h_box : IsCompact F.boxSet := F.isCompact_boxSet_and_measurableSet_positions.1
  have h_eq : (T.partialUnitriangularGroup j : Set T.G) * F.boxSet = {g : T.G | F.IsNear j g} := by
    ext g
    constructor
    · rintro ⟨ξ, hξ, x, hx, rfl⟩
      refine ⟨ξ⁻¹, inv_mem hξ, ?_⟩
      rwa [inv_mul_cancel_left]
    · rintro ⟨ξ, hξ, hξ_box⟩
      exact ⟨ξ⁻¹, inv_mem hξ, ξ * g, hξ_box, inv_mul_cancel_left ξ g⟩
  rw [← h_eq]
  exact (h_closed.mul_right_of_isCompact h_box).measurableSet

end PlaceData

namespace Gauge

/-- The set of close positions of the gauge `Γ` of the place datum `F`, the positions z for which
(z - 1) / M has size 1 with M = `F.levelUnit`, is measurable. -/
lemma measurableSet_positionsOfSize : MeasurableSet Γ.positionsOfSize := by
  have h_positions : MeasurableSet F.positions := F.isCompact_boxSet_and_measurableSet_positions.2
  have h_size : MeasurableSet {z : T.G | Γ.HasMatrixSize 1 (F.levelUnit⁻¹.val • (z.val.val - 1))} :=
    (Γ.isCompact_ofSize 1).matrix.measurableSet.preimage (by fun_prop)
  exact h_positions.inter h_size

end Gauge

end New.Floors

namespace New.Floors.PlaceData

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ProbabilityTheory _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Set _root_.Set

variable {R ι : Type} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R]
  [Place R] [Fintype ι] [DecidableEq ι] {m j l : ℕ} {T : 𝔰.Form R} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} {g y : T.G} {s : T.G} {k : T.G → T.G → ℂ} {d : T.G}

namespace IsPairingKernel

/-! ### The averaged kernel -/

/-- For a pairing kernel `k`, the correlation from floor `l` on is jointly strongly measurable. -/
@[fun_prop]
lemma stronglyMeasurable_partialCorrelation (hk : F.IsPairingKernel j k d) :
    StronglyMeasurable ↿(F.partialCorrelation l k) := by
  have h_meas : Measurable ↿k := hk.measurable
  exact .integral_prod_right (by fun_prop)

end IsPairingKernel

end New.Floors.PlaceData

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.QuadricVolumes
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.HyperbolicBasis end GRHReadable.New.Floors.HyperbolicBasis
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Volumes on quadrics and on sections

The equation of a quadric is solved in a block of orthonormal coordinates: the other coordinates
are free, and the points of size j of the fibres have mass bounded in terms of j. A section
⟨e_a, y⟩ = c of an isotropic cone, for a unit c, is an orbit of a Heisenberg group. The letters
G^(l), U_(<l) and Y^(l) are those of the head of `New.Spanning.Frames.Lengths`.

## Main definitions and results

* `New.Floors.Gauge.exists_isSolvedIn`: the quadric of a floor is solved in a block.
* `New.Floors.Gauge.setLIntegral_orthonormalPart_le`: integrals of functions of the orthonormal
  coordinates.
* `New.Floors.Gauge.lintegral_heisenbergMeasure_le`: integrals over a Heisenberg group.
* `New.Floors.sectionPoint`, `New.Floors.PlaceData.lintegral_floorQuadricMeasure_eq`,
  `New.Floors.Gauge.setLIntegral_sectionMeasure_le`: sections and their measures.

Notions from other files:

* `Γ.ofSize j`, `Γ.vecsOfSize j`: the numbers of size j and the vectors whose entries have size j.
  The powers of the number `Γ.loss` bound moduli |u| = `modulus u` and volumes.
* `F.floorBasis b`: a basis of V_b, the span of the basis vectors of floor at least b (a space of
  representatives of Y^(b)), made of hyperbolic pairs and orthonormal vectors indexed by ι. The
  orthonormal vectors whose index lies in the range of `F.freeIndex : F.FreeIndex → ι` span X'.
* `IsSolvedIn blk ρ S B`: the measure ρ is the volume in the coordinates off the block `blk` times
  measures in the block, each of mass at most B on the vectors with coordinates in S.
* `heisenbergElem a (ω, β)`: the element of the Heisenberg group of floor a with vector part ω and
  skew part β.
* `CongrBelow l ω ω'`: the vectors ω and ω' differ by a combination of the e_b with b < l.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Sum _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.HyperbolicBasis _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {C B I : ℝ≥0∞} {m j : ℕ} {p : ℕ → Aˣ} {a : Fin 𝔰.ϱ}
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {Γ : Gauge F} {b : Fin 𝔰.n}

/-! ### Sections of the isotropic cones -/

/-- The vector c n⁻¹ e*_a. For n in the Heisenberg group of floor a it is a point of the section
⟨e_a, y⟩ = c of the isotropic cone of Y^(a). -/
noncomputable def sectionPoint (a : Fin 𝔰.ϱ) (c : A) (n : T.G) : 𝔰.BesselIndex → A :=
  c • n⁻¹.val.val *ᵥ Pi.single (eStar a) 1

omit [IsHermitianUnit T.splitGram] in
@[fun_prop]
lemma measurable_sectionPoint (c : A) : Measurable (sectionPoint (T := T) a c) := by
  unfold sectionPoint
  fun_prop

end New.Floors
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Depth
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.HyperbolicBasis end GRHReadable.New.Floors.HyperbolicBasis
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Depth

For a fixed position few frame vectors are deep, and for a fixed frame vector few translates of the
position leave it shallow. Both are read on vectors that look the same from the two points. A
position far from 1 has a deep vector, and a head keeps the first vectors shallow. The letters
G^(l), R^(l), U_(<l), Y^(l) are those of the head of `New.Spanning.Frames.Lengths`, and K, M those
of `New.Spanning.Frames.Levels`.

## Main definitions and results

* `New.Floors.PlaceData.IsCommonBound.depth_le`, `New.Floors.Gauge.floorMassLe_depth_pow`,
  `New.Floors.Gauge.lintegral_depth_pow_section_le`: deep vectors are rare, also on a section.
* `New.Floors.Gauge.exists_lift_of_mem_closeBelow`,
  `New.Floors.Gauge.lintegral_heisenbergMeasure_inv_depth_le`: long coordinates force depth.
* `New.Floors.Gauge.lintegral_invDepthWeight_le`, `New.Floors.Gauge.lintegral_depthWeight_le`: the
  two halves of the weight over all floors of a head.
* `New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts`,
  `New.Floors.Gauge.exists_unit_mem_stableProducts_of_isHead`: bounded depths bound the position;
  under a head, each 𝔡_a with a < j contains a unit with bounded inverse.

Notions from other files:
* `F.IsStable l g g' ω`: ω is orthogonal to the e_b, b < l, and (g⁻¹ ω, g'⁻¹ ω') lies in
  `F.closePairs` for some ω' congruent to ω modulo these e_b.
* `F.stableProducts a x y`: the set 𝔡_a of the products ⟨e_a, ω⟩ with the ω stable at x and x y.
* `F.depth a x y`: the inverse of the volume of 𝔡_a.
* `F.depthWeight j x y`: the product over a < j of the depth^(-s), s = `F.volumeExponent`.
* `F.IsNear j g`: ξ g lies in the box `F.boxSet` for some ξ in `partialUnitriangularGroup j`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Sum _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.HyperbolicBasis _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {m j : ℕ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {g x y σ ξ : T.G}

namespace PlaceData

/-- A vector ω orthogonal to the e_b, b < l, and short from the points g and g' (the pair
(g⁻¹ ω, g'⁻¹ ω) is close) is stable at g and g', with the same lift at both points. -/
lemma IsShortFrom.isStable {l : ℕ} {g' : T.G} {ω : 𝔰.BesselIndex → A} (h : F.IsShortFrom g g' ω)
    (h_orth : IsOrthogonalBelow l ω) : F.IsStable l g g' ω :=
  ⟨h_orth, ω, .refl l ω, h⟩

/-- The sets 𝔡_a = `F.stableProducts a x y` form an open family in (x, y). -/
lemma isOpen_setOf_mem_stableProducts : IsOpen
  {((x, y), c) : (T.G × T.G) × A | c ∈ F.stableProducts a x y} := by
  refine isOpen_iff_eventually.2 ?_
  rintro ⟨⟨x, y⟩, c⟩ ⟨w, ⟨h_orth, w', h_congr, h_close⟩, hc⟩
  -- Keep both lifts but move their coordinate at `e*_a`: being close is an open condition.
  obtain ⟨h_open_pairs, -, -⟩ := F.isOpen_closePairs_and_zero_mem_and_isCompact_closure
  have h_open : IsOpen {r : (T.G × T.G) × A | ((r.1.1⁻¹ : T.G) *ᵥ update w (eStar a) r.2,
      ((r.1.1 * r.1.2)⁻¹ : T.G) *ᵥ update w' (eStar a) r.2) ∈ F.closePairs} :=
    h_open_pairs.preimage (by fun_prop)
  have hc' : w' (eStar a) = c := (h_congr.apply_eStar a.is_lt.le a).trans hc
  have h_mem : ((x⁻¹ : T.G) *ᵥ update w (eStar a) c,
      ((x * y)⁻¹ : T.G) *ᵥ update w' (eStar a) c) ∈ F.closePairs := by
    rwa [update_eq_self_iff.2 hc.symm, update_eq_self_iff.2 hc'.symm]
  filter_upwards [h_open.mem_nhds h_mem] with r hr
  have h_orth_update : IsOrthogonalBelow a (update w (eStar a) r.2) := by
    intro b hb
    have h_ne : (eStar b : 𝔰.BesselIndex) ≠ eStar a := by grind
    rw [update_of_ne h_ne, h_orth b hb]
  have h_congr_update : CongrBelow a (update w (eStar a) r.2) (update w' (eStar a) r.2) := by
    intro k hk
    by_cases h_eq : k = eStar a
    · simp [h_eq]
    · simp [h_eq, h_congr k hk]
  exact ⟨update w (eStar a) r.2, ⟨h_orth_update, _, h_congr_update, hr⟩, by simp⟩

/-- The set 𝔡_a = `F.stableProducts a x y` of the points x and x y does not change when both points
are moved by an element ξ of R^(a+1) = `partialUnitriangularGroup (a + 1)`. -/
lemma stableProducts_mul_left (hξ : ξ ∈ partialUnitriangularGroup (a + 1)) :
    F.stableProducts a (ξ * x) y = F.stableProducts a x y := by
  -- Move both lifts of a stable vector by `ξ`.
  have h_subset {ξ x : T.G} (hξ : ξ ∈ partialUnitriangularGroup (a + 1)) :
      F.stableProducts a x y ⊆ F.stableProducts a (ξ * x) y := by
    rintro _ ⟨w, ⟨h_orth, w', h_congr, h_close⟩, rfl⟩
    have h_close_mul : ((ξ * x)⁻¹.val.val *ᵥ ξ.val.val *ᵥ w,
        (ξ * x * y)⁻¹.val.val *ᵥ ξ.val.val *ᵥ w') ∈ F.closePairs := by
      simpa [mul_assoc] using h_close
    have h_stable : F.IsStable a (ξ * x) (ξ * x * y) (ξ.val.val *ᵥ w) :=
      ⟨h_orth.mulVec hξ a.val.le_succ, ξ.val.val *ᵥ w',
        h_congr.mulVec hξ a.val.le_succ a.is_lt.le, h_close_mul⟩
    exact ⟨_, h_stable, partialUnitriangularGroup_mulVec_eStar hξ a.val.lt_succ_self h_orth⟩
  refine Subset.antisymm ?_ (h_subset hξ)
  simpa using h_subset (x := ξ * x) (inv_mem hξ)

/-- For all x, y in the unitary group `T.G`, the subset 𝔡_a = `F.stableProducts a x y` of A has
nonzero finite volume. -/
@[simp]
lemma volume_stableProducts_ne_zero_ne_top :
    volume (F.stableProducts a x y) ≠ 0 ∧ volume (F.stableProducts a x y) ≠ ∞ := by
  -- The set is open, contains `0`, and lies in a continuous image of the compact closure of the set
  -- of close pairs.
  obtain ⟨-, h_zero_mem, h_compact_pairs⟩ := F.isOpen_closePairs_and_zero_mem_and_isCompact_closure
  have h_open : IsOpen (F.stableProducts a x y) :=
    isOpen_setOf_mem_stableProducts.preimage (.prodMk_right (x, y))
  have h_zero : F.IsShortFrom x (x * y) 0 := by
    simpa [IsShortFrom, Prod.mk_zero_zero] using h_zero_mem
  have h_nonempty : (F.stableProducts a x y).Nonempty :=
    ⟨0, 0, h_zero.isStable fun _ _ ↦ rfl, rfl⟩
  let f : (𝔰.BesselIndex → A) × (𝔰.BesselIndex → A) → A :=
    fun w ↦ (x *ᵥ w.1 : 𝔰.BesselIndex → A) (eStar a)
  have h_compact : IsCompact (f '' closure F.closePairs) := h_compact_pairs.image (by fun_prop)
  have h_subset : F.stableProducts a x y ⊆ f '' closure F.closePairs := by
    rintro _ ⟨w, ⟨-, w', -, h_close⟩, rfl⟩
    exact ⟨_, subset_closure h_close, by simp [f]⟩
  exact ⟨h_open.measure_ne_zero _ h_nonempty,
    measure_ne_top_of_subset h_subset h_compact.measure_ne_top⟩

/-- The depth, the inverse of the volume of 𝔡_a, is nonzero. -/
lemma depth_ne_zero : F.depth a x y ≠ 0 :=
  ENNReal.inv_ne_zero.2 volume_stableProducts_ne_zero_ne_top.right

/-- The depth, the inverse of the volume of 𝔡_a, is finite. -/
lemma depth_ne_top : F.depth a x y ≠ ∞ :=
  ENNReal.inv_ne_top.2 volume_stableProducts_ne_zero_ne_top.left

/-- The depth of e_a at the points x and x y does not change when both points are moved by an
element ξ of `partialUnitriangularGroup (a + 1)`. -/
lemma depth_mul_left (hξ : ξ ∈ partialUnitriangularGroup (a + 1)) :
    F.depth a (ξ * x) y = F.depth a x y := by
  rw [depth, depth, stableProducts_mul_left hξ]

/-- The depth of e_a is a measurable function of the pair (x, y). -/
@[fun_prop] lemma measurable_depth : Measurable ↿(F.depth a) :=
  (measurable_measure_prodMk_left isOpen_setOf_mem_stableProducts.measurableSet).inv

/-- The weight of length j, the product of the powers depth^(-s), is nonzero and finite. -/
@[simp] lemma depthWeight_ne_zero_and_ne_top :
    F.depthWeight j x y ≠ 0 ∧ F.depthWeight j x y ≠ ∞ := by
  simp [depthWeight, depth_ne_zero, depth_ne_top, prod_ne_top, prod_eq_zero_iff]

/-- The weight of length j at the points x and x y does not change when both points are moved by an
element ξ of `partialUnitriangularGroup j`. -/
@[simp] lemma depthWeight_mul_left (h : ξ ∈ partialUnitriangularGroup j) :
    F.depthWeight j (ξ * x) y = F.depthWeight j x y := by
  refine prod_congr rfl fun a ha ↦ ?_
  have h_succ : ξ ∈ partialUnitriangularGroup (a + 1) := by grind
  rw [depth_mul_left h_succ]

/-- The function `F.invDepthWeight j x`, the inverse of the weight of length j on the points near at
j and zero elsewhere, is left invariant under `partialUnitriangularGroup j`. -/
@[simp]
lemma invDepthWeight_mul_left (h : ξ ∈ partialUnitriangularGroup j) :
    F.invDepthWeight j x (ξ * g) = F.invDepthWeight j x g := by
  classical
  simp [invDepthWeight, indicator, h]

end PlaceData

/-- The weight of length j is a measurable function of the pair (x, y). -/
@[fun_prop] lemma measurable_depthWeight : Measurable ↿(F.depthWeight j) := by
  change Measurable fun r : T.G × T.G ↦
    ∏ a : Fin 𝔰.ϱ with a.val < j, (F.depth a r.1 r.2)⁻¹ ^ F.volumeExponent
  exact measurable_prod _ fun a _ ↦ (F.measurable_depth (a := a)).inv.pow_const _

/-- The function `F.invDepthWeight j x`, the inverse of the weight of length j on the points near at
j and zero elsewhere, is measurable. -/
@[fun_prop]
lemma PlaceData.measurable_invDepthWeight : Measurable (F.invDepthWeight j x) :=
  .indicator (by fun_prop) measurableSet_isNear

end New.Floors
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Densities
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The densities as integrals over pairs of frames

For a cut Bessel function `W` and two heads (sequences of units `p`, `q`), the form of floor `j` is
a density times an integral, over a position `x` and two frames, of a weighted product of two
correlations. The file defines these forms and their majorants, and proves the descent from one
floor to the next.

Notions from other files:
* `F : PlaceData ι T m` is the data of a place: the measures of the floors, the level `F.levelUnit`
  and the compact set `F.boxSet` (the box) of the unitary group `T.G`; a `Gauge F` is a notion of
  size with a number Λ = `Γ.loss` whose powers bound moduli and volumes.
* G^(l) = `floorGroup l` and R^(l) = `partialUnitriangularGroup l` are the subgroups described in
  `New.Spanning.Frames.Lengths`, and 𝖴 = `T.besselU` is the Bessel unipotent group. A point `g` is
  near at `j` (`F.IsNear j g`) if R^(j) g meets the box.
* θ_j = `F.floorMeasure j` is the measure of floor `j`, 𝗆_j = `F.partialGroupMeasure 0 j` the
  convolution of the Heisenberg and floor measures of the floors below `j`, and 𝖬 = `F.groupMeasure`
  that of all floors.
* `F.partialCorrelation j k g y` is the correlation from floor `j` on, the integral of
  `k (σ g) (σ y)` against `F.quotientMeasureFrom j`, the convolution of the θ_l with l ≥ j.
* w_p = `weylElem j p` is the Weyl element of the first `j` hyperbolic pairs with the entries `p a`,
  and `weylRatio j p q` is the diagonal element w_q⁻¹ w_p.

## Main definitions and results

* `New.Floors.PlaceData.IsCut`, `New.Floors.PlaceData.floorForm`,
  `New.Floors.PlaceData.formIntegrandL1Norm`, `New.Floors.PlaceData.formMajorant`: the forms and
  their majorants.
* `New.Floors.Gauge.inner_besselOrbitalIntegral`: the product of two orbital integrals as a double
  integral.
* `New.Floors.Gauge.isPairingKernel_frameCorrelation`: the rules for correlations.
* `New.Floors.PlaceData.floorForm_zero_eq_integral`: the mass: the form of floor 0 is the integral
  of a square.
* `New.Floors.Gauge.integral_weight_mul_floorForm_succ`,
  `New.Floors.Gauge.integral_psi_mul_floorForm_succ`: descent from one floor to the next.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.ComplexConjugate _root_.InnerProductSpace _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.RCLike _root_.Function.RCLike _root_.GRHReadable.New.Floors.Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} (j : ℕ)
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (p q : ℕ → Aˣ) {I : Type} [Fintype I]
  (W : T.G → EuclideanSpace ℂ I) (x : T.G) (Γ : Gauge F)

section

/-- The correlation `⟨W x, W (d y)⟩` of two points, the second translated by `d`. -/
@[simp] abbrev frameCorrelation (d x y : T.G) : ℂ := ⟪W x, W (d * y)⟫_ℂ

end

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.OneFrame
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# One frame

After Cauchy–Schwarz each frame is paired with itself. The square of a partial correlation is
integrated over the position ball along the Heisenberg groups of the frame: a step below the pivot
uses up a weight, a step above it adds a vector by Parseval's formula. The letters G^(l), R^(l),
U_(<l), Y^(l) are those of the head of `New.Spanning.Frames.Lengths`, and K, M those of
`New.Spanning.Frames.Levels`.

## Main definitions and results

* `New.Floors.PlaceData.IsPairingKernel.pivotL1Norm_sq_le`: Cauchy–Schwarz for a pivot whose range
  has small mass.
* `New.Floors.Gauge.lintegral_cutSquare_le`: one step above the pivot.
* `New.Floors.Gauge.lintegral_weightedSquare_le`,
  `New.Floors.Gauge.lintegral_weightedSquareIntegral_le`: the bound for one frame.
* `New.Floors.Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq`: a gain on the position ball
  survives the integration.

Notions from other files:
* `F.floorMeasure l`, written θ_l: the measure of floor l, carried by G^(l) = `floorGroup l`;
  `descConv F.floorMeasure l i` is the convolution θ_{l+i−1} ∗ ⋯ ∗ θ_l.
* `F.IsPairingKernel j k d`: the rules of a correlation k(g, y) = ⟪W g, W (d y)⟫ of a Bessel
  function W, where d commutes with G^(j); `F.partialCorrelation l k`, written k_l, is the average
  of k over the floors from l on.
* `F.depthWeight l g x`, written ℘_l(g, gx): the product of negative powers of the depths of the
  first l frame vectors; `F.weightedSquare l k x g` is ℘_l(g, gx)·|k_{l+1}(g, gx)|².
* `F.weightedSquareSum k x l`, written 𝖻_l: the sum of the integrated weighted squares over the
  floors from l on; `F.weightedSquareIntegral l k x` is its integral over the floors below l.
* `F.IsNear l g`: the coset R^(l) g meets `F.boxSet`, where R^(l) = `partialUnitriangularGroup l`.
-/

namespace New.Floors.PlaceData

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ProbabilityTheory _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Set _root_.Set

variable {R ι : Type} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R]
  [Place R] [Fintype ι] [DecidableEq ι] {m j l : ℕ} {K : ENNReal}
  {T : 𝔰.Form R} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} {x g y : T.G} {k : T.G → T.G → ℂ} {d : T.G}

/-! ### Estimates for pairing kernels -/

namespace IsPairingKernel

/-! ### Weighted squares and their sums over the floors -/

/-- For a pairing kernel `k` at any floor `j`, the sum `F.weightedSquareSum k x l g` of the weighted
squares over the floors from `l` on is jointly measurable in the points `x` and `g` of the group. -/
@[fun_prop]
lemma measurable_weightedSquareSum (hk : F.IsPairingKernel j k d) :
    Measurable ↿(fun x g : T.G ↦ F.weightedSquareSum k x l g) := by
  -- Descending induction on the floor `l`, along the recursion of `weightedSquareSum`; from `𝔰.n`
  -- on the function vanishes. The recursion is run at the points `x = g = 1`, which the statement
  -- does not mention: they only fill the arguments, here and in the induction hypothesis.
  fun_induction F.weightedSquareSum k 1 l 1 with
  | case1 l _ hl ih =>
    have h_succ : Measurable ↿(fun x g : T.G ↦ F.weightedSquareSum k x (l + 1) g) := ih 1
    simp only [weightedSquareSum.eq_1 _ _ _ l, hl, ite_true]
    fun_prop
  | case2 l _ hl =>
    simp only [weightedSquareSum.eq_1 _ _ _ l, hl, ite_false]
    fun_prop

end IsPairingKernel

end New.Floors.PlaceData

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.ComplexConjugate _root_.InnerProductSpace _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.RCLike _root_.Function.RCLike _root_.GRHReadable.New.Floors.Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} {j : ℕ}
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {p q : ℕ → Aˣ}
  {I : Type} [Fintype I] {W : T.G → EuclideanSpace ℂ I} {x : T.G} (Γ Γ' : Gauge F)

/-! ### Integrals of inverse depth weights and weighted squares over several floors -/

/-! ### The bound for one frame -/

/-- The measure of the `ν` in the unipotent group of the first `l` floors for which `g⁻¹ ν y` lies
in the position ball. -/
def Gauge.closeMass (l : ℕ) (g y : T.G) : ℝ≥0∞ :=
  ∫⁻ ν : T.G, Γ.positionsOfSize.indicator 1 (g⁻¹ * (ν * y)) ∂ascConv heisenbergMeasure l

/-- The squared modulus of the correlation above floor `l`, cut to the pairs `(g, y)` for which the
positions `g⁻¹ ν y` in the position ball have positive measure: `∞ * m` is `0` for `m = 0` and `∞`
otherwise, so the minimum is `0` or the square. Such a `y` lies in `Γ.closeBelow l g`; the cut takes
the place of the indicator of that set because it is measurable in the pair. -/
def Gauge.cutSquare (k : T.G → T.G → ℂ) (l : ℕ) (g y : T.G) : ℝ≥0∞ :=
  (∞ * Γ.closeMass l g y) ⊓ ‖F.partialCorrelation (l + 1) k g y‖ₑ ^ 2

/-- For a pairing kernel `k`, the cut square of floor `l` is jointly measurable in its two
points. -/
@[fun_prop]
lemma Gauge.measurable_cutSquare {k : T.G → T.G → ℂ} {d : T.G} (hK : F.IsPairingKernel j k d)
    (l : ℕ) : Measurable ↿(Γ.cutSquare k l) := by
  have hB : MeasurableSet Γ.positionsOfSize := Γ.measurableSet_positionsOfSize
  unfold cutSquare closeMass
  fun_prop

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Gains
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Two frames: separation and the gains at one position

A weight made of depths separates the two frames. At a fixed position the form then gains from a
frequency, from two different heads, or from a deep vector. Throughout, θ_l is `F.floorMeasure l`,
and w_p is the Weyl element `weylElem j p` of a head `p` of length `j`.

Notions from other files:
* `PlaceData.IsNear`: `g` is near at `j` if `partialUnitriangularGroup j` moves it into the box
  `F.boxSet`.
* `PlaceData.partialCorrelation`, `PlaceData.pivotL1Norm`: the correlation of a kernel from floor
  `j` on, and the integral over floor `j` (the pivot) of the modulus of the correlation from floor
  `j + 1` on.
* `PlaceData.depthWeight`, `PlaceData.weightedSquareSum`: the product of the powers depth^(-s) over
  the first `j` vectors, and the sum over the floors from `j` on of the weighted squared
  correlations.
* `Gauge.weightedSquareProduct`: the product of the second moments `F.weightedSquareIntegral` of the
  two correlations, times a constant that depends on the gauge and on the head `p`.

## Main definitions and results

* `New.Floors.Gauge.sq_lintegral_le_mul_lintegral`,
  `New.Floors.Gauge.sq_lintegral_mul_comp_weylElem_inv_le_of_section`: separating the frames, also
  with a pivot on a section.
* `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_char`: the gain from a frequency.
* `New.Floors.Gauge.partialCorrelation_mul_eq_integral_sectionPoint`,
  `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads`: the phase of the lifts and the gain from
  two heads.
* `New.Floors.PlaceData.IsPairingKernel.pivotL1Norm_le_sum_deepModulus`: the cut at the first deep
  vector.
* `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep`,
  `New.Floors.Gauge.formMajorant_sq_le_of_hasDeepVector`,
  `New.Floors.Gauge.formMajorant_zero_sq_le_of_hasDeepVector`: the gains from a deep vector.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.ComplexConjugate _root_.InnerProductSpace _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.RCLike _root_.Function.RCLike _root_.GRHReadable.New.Floors.Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} (j : ℕ)
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (p q : ℕ → Aˣ) {ξ : Aˣ} {I : Type} [Fintype I]
  (W : T.G → EuclideanSpace ℂ I) (x : T.G) (Γ : Gauge F)

variable {j p q W x}

/-- The modulus of the correlation of the kernel `k` above floor `a` at the points `y`, `y x`, cut
to the `y` at which the vector of floor `a` has depth at least `D`. -/
def PlaceData.deepModulus (F : PlaceData ι T m) (x : T.G) (D : ℝ≥0∞) (k : T.G → T.G → ℂ)
    (a : Fin 𝔰.ϱ) :
    T.G → ℝ≥0∞ :=
  {y : T.G | D ≤ F.depth a y x}.indicator fun y : T.G ↦ ‖F.partialCorrelation (a + 1) k y (y * x)‖ₑ

/-- For a pairing kernel `k`, the cut modulus `F.deepModulus x D k a` is measurable. -/
@[fun_prop]
lemma PlaceData.IsPairingKernel.measurable_deepModulus {k : T.G → T.G → ℂ} {d : T.G}
    (hK : F.IsPairingKernel j k d) (D : ℝ≥0∞) (a : Fin 𝔰.ϱ) :
    Measurable (F.deepModulus x D k a) := by
  have h_deep : MeasurableSet {y : T.G | D ≤ F.depth a y x} :=
    measurableSet_le measurable_const (by fun_prop)
  exact Measurable.indicator (by fun_prop) h_deep

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.RealPlaceGauge
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- The numerical hypotheses at a real place on the shape `𝔰`, a box radius `ρ`, an exponent `s` and
a base `b`. Here ϱ is the number of hyperbolic planes, n = ϱ + 1, k = |κ| is the rank of the
positive summand X₀ and r the rank of the whole space: ρ = b^(6n+2) ≥ 8r with b ≥ 2,
k = s + 3n + 6 ≥ n⁷, s > 10⁹n³ and ϱ ≥ 10⁸. -/
structure RealPlaceSizes (s : ℕ) (b : ℝ) where
  /-- The box radius is ρ = b^(6n+2). -/
  rho_eq : ρ = b ^ (6 * 𝔰.n + 2)
  /-- The box radius ρ is at least eight times the rank r. -/
  eight_mul_r_le_rho : 8 * 𝔰.r ≤ ρ
  /-- The rank of X₀ is s + 3n + 6. -/
  k_eq : 𝔰.k = s + 3 * 𝔰.n + 6
  /-- The exponent s exceeds 10⁹ n³. -/
  mul_cube_lt_s : 10 ^ 9 * 𝔰.n ^ 3 < s
  /-- The rank of X₀ is at least n⁷. -/
  pow_seven_le_k : 𝔰.n ^ 7 ≤ 𝔰.k
  /-- The number ϱ is at least 10⁸. -/
  ten_pow_le_varrho : 10 ^ 8 ≤ 𝔰.ϱ
  /-- The base b is at least 2. -/
  two_le_b : 2 ≤ b

variable {𝔰 : Shape} {ρ : ℝ} {s : ℕ} {b : ℝ} {L : ℝ} (hF : RealPlaceSizes 𝔰 ρ s b)

/-- The Haar measure of the compact group `U(κ)`, carried into `𝔰.G₁` by `embedH`, is invariant
under right translation by the image of an element `u` of `U(κ)`. -/
lemma map_embedH_mconv_dirac (u : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    volume.map (embedH (𝔰 := 𝔰)) ∗ₘ dirac (embedH u) = volume.map embedH := by
  -- `embedH` abbreviates the homomorphism `toBesselH 𝔰 1`.
  change volume.map (toBesselH 𝔰 1) ∗ₘ dirac (toBesselH 𝔰 1 u) = volume.map (toBesselH 𝔰 1)
  rw [← map_dirac, ← map_mconv_monoidHom (toBesselH 𝔰 1) (by fun_prop), mconv_dirac,
    map_mul_right_eq_self]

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
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

/-- The set of tuples choosing, for each infinite place v, one coordinate index of the Bessel
system at v. -/
abbrev BesselCoord : Type := ∀ v : InfinitePlace E, (S.besselSystem v).Index

variable (side : FullOrCut)

/-- For a subgroup A of the finite adelic unitary group, the image of A ∩ K in the finite group
`ResidueGL` under reduction. -/
def reducedImage (A : Subgroup S.GFin) : Subgroup S.ResidueGL :=
  (A.subgroupOf S.latticeStabilizer).map S.reduction

/-! ### Scales at the infinite places, and constants -/

/-- The product Λ over infinite places v and a = 0,…,ϱ of (κ_v^(2(ϱ−a))/N)^(k+2(ϱ−a)), where k
is the size of κ. -/
def frameScaleProd : ℝ :=
  ∏ v : InfinitePlace E, ∏ a : Fin (𝔰.ϱ + 1), S.frameScaleSq v a ^ (𝔰.k + 2 * (𝔰.ϱ - a))

/-- On the frame vector `besselFrame a`, a = 0, …, ϱ, the scale at v is κ_v^(ϱ − a)/√N, with
κ_v = `realM v`. -/
lemma basisScale_besselFrame (v : InfinitePlace E) :
    ∀ a : Fin (𝔰.ϱ + 1), S.basisScale v (𝔰.besselFrame a) = S.realM v ^ (𝔰.ϱ - a) / √S.N := by
  simp [basisScale, forall_fin_succ']

/-! ### The maps between the groups, and terms -/

/-! ### Boxes, Bessel kernels, dimensions and second moments -/

/-- A partition of unity `ω` on G_∞ in boxes, for the group 𝖴_c(M) = `classUnipotent c` modulo its
subgroup 𝖴⁰_c(M) = `classUnipotent₀ c` fixing the frame: `ω` is measurable, at most one and left
invariant under the fixer of the frame, it vanishes outside boxes for the frame vectors, and its
translates add up to one. -/
structure IsBoxPartitionOfUnity (c : S.Classes) (ω : (InfinitePlace E → 𝔰.G₁) → ENNReal) :
  Prop where
  /-- `ω` is measurable. -/
  measurable : Measurable ω
  /-- If `ω y ≠ 0`, every component `y v` lies in the box `frameBox (b ^ 27 * besselLength (y v))`:
  its frame vectors have norm at most `b ^ 27` times `besselLength (y v)`. -/
  mem_frameBox_besselLength (y : InfinitePlace E → 𝔰.G₁) (v : InfinitePlace E) :
    ω y ≠ 0 → y v ∈ frameBox (S.b ^ 27 * besselLength (y v))
  /-- The translates of `ω` add up to one against every weight `a` on `classUnipotent c` whose sum
  over each right coset of `classUnipotent₀ c` is one. -/
  tsum_mul_eq_one (y : InfinitePlace E → 𝔰.G₁) (a : S.classUnipotent c → ENNReal) :
    (∀ γ : S.classUnipotent c, ∑' u : (S.classUnipotent₀ c).subgroupOf (S.classUnipotent c),
      a (u.1 * γ) = 1) →
      ∑' γ : S.classUnipotent c, a γ * ω (S.ratToInf γ * y) = 1
  /-- `ω` is at most one. -/
  le_one (y : InfinitePlace E → 𝔰.G₁) : ω y ≤ 1
  /-- `ω` is left invariant under the fixer of the frame at each place. -/
  besselFixer_invariant (s y : InfinitePlace E → 𝔰.G₁) :
    (∀ v : InfinitePlace E, s v ∈ besselFixer) → ω (s * y) = ω y

/-- For y in G_∞ and a tuple i of indices, the product over infinite places v of the i_v-th
coordinate of the local Bessel function (full or cut, according to `side`) at y_v. -/
def besselFn (y : InfinitePlace E → 𝔰.G₁) (i : S.BesselCoord) : ℂ :=
  ∏ v : InfinitePlace E, (S.besselSystem v).besselFn side (y v) (i v)

/-- For a side, rational γ and y in G_∞, the tensor W(y) ⊗ W(γ⁻¹y)^*, with coordinates W_i(y)
conj(W_j(γ⁻¹y)). Here W is the Bessel vector `New.Filling.besselFn` of that side. -/
def besselKernel (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) :
    EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
  WithLp.toLp 2 fun i ↦ S.besselFn side y i.1 * star (S.besselFn side ((S.ratToInf γ)⁻¹ * y) i.2)

/-- The product over infinite places of the constants deg of the local Bessel systems. -/
def besselDegree : ℝ := ∏ v : InfinitePlace E, (S.besselSystem v).deg

/-! ### The standing hypotheses -/

/-! ### Discreteness, cutoffs and amplitudes -/

/-- For each class `c` there is a measurable β on tuples y : `InfinitePlace E → G₁` with
`classCutoff c` = β · `reducedIndicator`, and with ∑ β(`ratToInf u` · y) = 1 for all y, the sum over
u in 𝖴⁰_c(M) = `classUnipotent₀ c`. `reducedIndicator` is the indicator of the points y whose
entries of `ratTriangle y` above the diagonal lie in the chosen set of representatives modulo M
𝓞_E. -/
lemma exists_classCutoff_eq_mul (c : S.Classes) :
    ∃ β : (InfinitePlace E → 𝔰.G₁) → ENNReal,
      S.classCutoff c = β * S.reducedIndicator ∧
      Measurable β ∧
      ∀ y : InfinitePlace E → 𝔰.G₁,
        ∑' u : (S.classUnipotent₀ c).subgroupOf (S.classUnipotent c), β (S.ratToInf u * y) = 1 := by
  obtain ⟨hβ_meas, hβ_sum, -⟩ := (S.exists_cutoff_classUnipotent
    ((S.classUnipotent₀ c).subgroupOf (S.classUnipotent c))).choose_spec
  exact ⟨_, by rw [classCutoff], hβ_meas, hβ_sum⟩

/-! ### Scales, Gram matrices and the covolume -/

/-! ### The level as a unit, and conditions on reductions and on sets of terms -/

end Filling

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.Box
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

/-- Let `V` be an abelian group and a standard Borel space with measurable translations. Let `L` be
a countable subgroup and `B` a measurable set that meets every coset of `L` in a finite nonempty
set. Then `B` contains a measurable set of representatives of the cosets. -/
lemma _root_.GRHReadable.New.exists_measurableSet_existsUnique_add_mem {V : Type*} [AddCommGroup V]
    [MeasurableSpace V] [StandardBorelSpace V] [MeasurableAdd V] (L : AddSubgroup V) [Countable L]
    {B : Set V} (hB : MeasurableSet B) (h_nonempty : ∀ w : V, ∃ l : L, l.val + w ∈ B)
    (h_finite : ∀ w : V, {l : L | l.val + w ∈ B}.Finite) :
    ∃ D ⊆ B, MeasurableSet D ∧ ∀ w : V, ∃! l : L, l.val + w ∈ D := by
  -- In each coset take the point of `B` at which a measurable injection `f` to `ℝ` is least.
  let f : V → ℝ := MeasureTheory.embeddingReal V
  have hf : MeasurableEmbedding f := MeasureTheory.measurableEmbedding_embeddingReal V
  let least (l : L) : Set V := {w : V | l.val + w ∈ B → f w ≤ f (l.val + w)}
  have h_meas (l : L) : MeasurableSet (least l) :=
    .imp (measurable_const_add _ hB)
      (measurableSet_le hf.measurable (hf.measurable.comp (measurable_const_add _)))
  refine ⟨B ∩ ⋂ l : L, least l, inter_subset_left, hB.inter (.iInter h_meas), fun w ↦ ?_⟩
  obtain ⟨l₀, hl₀, h_least⟩ : ∃ l₀ : L, l₀.val + w ∈ B ∧
      ∀ l : L, l.val + w ∈ B → f (l₀.val + w) ≤ f (l.val + w) :=
    exists_min_image {l : L | l.val + w ∈ B} (fun l : L ↦ f (l.val + w)) (h_finite w)
      (h_nonempty w)
  refine ⟨l₀, ⟨hl₀, mem_iInter.2 fun l hl ↦ ?_⟩, ?_⟩
  · -- `l₀ + w` is least in its coset.
    show f (l₀.val + w) ≤ f (l.val + (l₀.val + w))
    rw [← add_assoc, ← AddSubgroup.coe_add] at hl ⊢
    exact h_least (l + l₀) hl
  · -- Any least point of the coset has the same value of `f`.
    rintro l ⟨hl, hl_least⟩
    have h_least_l : (l₀ - l).val + (l.val + w) ∈ B →
        f (l.val + w) ≤ f ((l₀ - l).val + (l.val + w)) :=
      mem_iInter.1 hl_least (l₀ - l)
    rw [AddSubgroup.coe_sub, ← add_assoc, sub_add_cancel] at h_least_l
    have h_eq : l.val + w = l₀.val + w :=
      hf.injective ((h_least_l hl₀).antisymm (h_least l hl))
    exact Subtype.ext (add_right_cancel h_eq)

/-- Few integral vectors have bounded conjugates. If `f` maps `A` injectively to vectors in `E^ι`
whose entries are algebraic integers of absolute value at most `r` under the embedding `Φ v` of
every infinite place `v` (chosen by the instance `PlaceEmbedding E`), then `A` has at most
`(1 + 2 r) ^ (2 |ι| m)` elements, where `m = Core.numInfPlaces E` is the number of infinite
places. -/
lemma encard_le_of_isIntegral_norm_le {α ι E : Type*} [Fintype ι] {A : Set α} [Field E]
    [NumberField E] [PlaceEmbedding E] {r : ℝ} (f : α → ι → E) (hr : 0 ≤ r)
    (hf : ∀ a ∈ A, ∀ i : ι, IsIntegral ℤ (f a i) ∧ ∀ v : InfinitePlace E, ‖Φ v (f a i)‖ ≤ r)
    (h_inj : InjOn f A) :
    A.encard ≤ ENNReal.ofReal ((1 + 2 * r) ^ (Fintype.card ι * Core.numInfPlaces E * 2)) := by
  -- Embed `A` in `ℂ ^ (ι × places)`, a real space of dimension `card ι * Core.numInfPlaces E * 2`.
  -- The image lies in the ball of radius `r` and its points are at distance at least `1`.
  let F (a : α) (p : ι × InfinitePlace E) : ℂ := Φ p.2 (f a p.1)
  have h_separated : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 ≤ ‖F a - F b‖ := by
    -- An algebraic integer whose conjugates all have absolute value below `1` is zero.
    intro a ha b hb hab
    by_contra! h_close
    have h_ne : f a ≠ f b := fun h_eq ↦ hab (h_inj ha hb h_eq)
    refine h_ne (funext fun i ↦ eq_of_sub_eq_zero ?_)
    have h_integral : IsIntegral ℤ (f a i - f b i) := (hf a ha i).left.sub (hf b hb i).left
    refine eq_zero_of_forall_norm_lt_one h_integral fun v ↦ ?_
    have h_lt : ‖(F a - F b) (i, v)‖ < 1 := (norm_le_pi_norm _ (i, v)).trans_lt h_close
    simpa [F] using h_lt
  have h_bounded : ∀ a ∈ A, ‖F a‖ ≤ r := fun a ha ↦
    (pi_norm_le_iff_of_nonneg hr).2 fun p ↦ (hf a ha p.1).right p.2
  -- The packing bound: `1`-separated points in a ball of radius `r` number at most
  -- `(1 + 2 r) ^ dim`.
  grw [encard_le_of_separated one_pos hr h_separated h_bounded]
  simp [Module.finrank_pi_fintype]

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
  {D : Set (InfinitePlace E → ℂ)}

/-- A tuple of complex numbers, one for each infinite place, lies in `S.levelMultiples`, the
multiples of the level `M = S.M`, if and only if it consists of the images of `M x` for an integer
`x` of `E`. -/
lemma mem_levelMultiples {w : InfinitePlace E → ℂ} :
    w ∈ S.levelMultiples ↔ ∃ x : 𝓞 E, (fun v : InfinitePlace E ↦ Φ v (S.M * (x : E))) = w :=
  .rfl

/-- For any set `D` of tuples over the infinite places, let `S.reducedPoints D` be the set of points
whose matrix has all its entries above the diagonal in `D`. This set is left invariant by the fixer
`besselFixer` of the frame, the elements fixing each frame vector: if every `s v` lies in
`besselFixer`, then `s * y` is in `S.reducedPoints D` if and only if `y` is. -/
lemma mul_mem_reducedPoints_iff {s y : InfinitePlace E → 𝔰.G₁}
    (hs : ∀ v : InfinitePlace E, s v ∈ besselFixer) :
    s * y ∈ S.reducedPoints D ↔ y ∈ S.reducedPoints D := by
  have h_triangle : S.ratTriangle (s * y) = S.ratTriangle y := by
    funext a b v
    simp only [ratTriangle, gramSchmidtMatrix, orthoFrame, Pi.mul_apply,
      frameVector_mul_of_mem_besselFixer (hs v)]
  simp only [reducedPoints, mem_ofPred_eq, h_triangle]

/-- On and below the diagonal, at every infinite place, the matrix `S.ratTriangle y` (the triangular
matrix of the frame at `y`, read in the rational frame) agrees with the identity matrix. -/
lemma ratTriangle_eq_one_apply_of_le (y : InfinitePlace E → 𝔰.G₁) {row col : Fin (𝔰.ϱ + 1)}
    (h_col_le_row : col ≤ row) (v : InfinitePlace E) :
    S.ratTriangle y row col v = (1 : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ) row col := by
  rw [ratTriangle, gramSchmidtMatrix, RealPlace.unitriangularMatrix, of_apply,
    dite_eq_right h_col_le_row.not_gt, one_apply]
  split_ifs with h_diagonal
  · rw [h_diagonal, div_self (S.basisScale_ne_zero v _), mul_one]
  · rw [zero_mul]

/-- If `D` is a set of representatives modulo `S.M 𝓞_E` as in `New.Filling.IsResidueDomain`, in
particular measurable, then the set of points whose triangular matrix has its entries above the
diagonal in `D` is measurable. -/
lemma IsResidueDomain.measurableSet_reducedPoints (hD : S.IsResidueDomain D) :
    MeasurableSet (S.reducedPoints D) := by
  have h_entry (a b : Fin (𝔰.ϱ + 1)) :
      Measurable fun y : InfinitePlace E → 𝔰.G₁ ↦ S.ratTriangle y a b :=
    measurable_pi_iff.2 fun v ↦
      ((measurable_gramSchmidtMatrix a b).comp (measurable_pi_apply v)).mul_const _
  simp only [reducedPoints, ofPred_forall]
  exact .iInter fun a ↦ .iInter fun b ↦ .iInter fun _ ↦ h_entry a b hD.measurableSet

end New.Filling
end GRHReadable
end


