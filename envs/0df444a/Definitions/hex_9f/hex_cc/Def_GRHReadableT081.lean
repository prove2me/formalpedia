-- Prove2me | Definitions.hex_9f.hex_cc.Def_GRHReadableT081
-- name    : GRHReadableT081
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:26:34.391838+00:00
-- url     : https://prove2.me/theorems/9fccb51f-15ee-5538-9aeb-32615f23e071
-- title:
--   Definitions bundle GRHReadableT081 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 131 declarations of that development: 31 definitions, 4 inductive types or structures, 6 instances and 90 theorems. The definitions and types are `GRHReadable.New.DiscreteSeries.reducedExp`, `GRHReadable.New.Floors.Place.IsBessel`, `GRHReadable.New.Floors.PlaceData.IsCut`, `GRHReadable.New.Floors.PlaceData.partialCorrelationProduct`, `GRHReadable.New.Floors.PlaceData.pivotL1Norm`, `GRHReadable.New.Lift.KummerChart.Coeffs`, `GRHReadable.New.Lift.KummerChart.JumpLattice`, `GRHReadable.New.Lift.KummerChart.JumpLattice.Ambient`, `GRHReadable.New.Lift.KummerChart.JumpLattice.Functional`, `GRHReadable.New.Lift.KummerChart.JumpLattice.Hom`, `GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap`, `GRHReadable.New.Lift.KummerChart.JumpLattice.conjForm`, `GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders`, `GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp`, `GRHReadable.New.Lift.KummerChart.JumpLattice.letterProj`, `GRHReadable.New.Lift.KummerChart.JumpLattice.mulZeta`, `GRHReadable.New.Lift.KummerChart.JumpLattice.raiseOrder`, `GRHReadable.New.Lift.KummerChart.JumpLattice.raiseOrdersAt`, `GRHReadable.New.Lift.KummerChart.JumpLattice.semilinearAct`, `GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders`, `GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt`, `GRHReadable.New.Lift.KummerChart.JumpLattice.wittMap`, `GRHReadable.New.Lift.KummerChart.Letter`, `GRHReadable.New.Lift.KummerChart.Letter.stepBack`, `GRHReadable.New.Lift.KummerChart.LetterRoot`, `GRHReadable.New.Lift.KummerChart.frobEUnit`, `GRHReadable.New.Lift.KummerChart.letterFrob`, `GRHReadable.New.Lift.KummerChart.letterTeich`, `GRHReadable.New.Lift.KummerChart.stdOrders`, `GRHReadable.New.Lift.phiInvToBdR`, `GRHReadable.New.Lift.raisedOrdersAtZero`, `GRHReadable.New.Lift.saturateBy`, `GRHReadable.New.Selmer.shaLocalSet`, `GRHReadable.New.cyclotomicPowDirichlet`, `GRHReadable.New.maxCompact`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.Basic`, `Lib.Adelic.Reduction.DefiniteClassSums`, `Lib.Adelic.Reduction.FiniteVolume`, `Lib.Adelic.Reduction.FirstMinimumShortBases`, `Lib.Adelic.Witt.IwasawaDecomposition`, `Lib.Cyclotomic.OddSha`, `Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure`, `Lib.DiscreteSeries.Bruhat.SphereFibres`, `Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction`, `Lib.GLn.Branching.NormBound`, `Lib.GLn.SchurModule.WeylKernel`, `Lib.GaloisRep.Main.SelmerModules`, `Lib.General.Algebra.SeriesBounds`, `Lib.PadicHodge.Kisin.KummerChartDeRham`, `Lib.PadicHodge.Kisin.Modules`, `Lib.SiegelWeil.Mass`, `Lib.Weil.Construction.AdelicRepresentation`, `Lib.Weil.Construction.VacuumProjections`, `Lib.Weil.MixedModel.IsotropicSplitting`, `Lib.Weil.Unramified.SplitHecke`, `New.Appendix.DiscreteSeries.OneMinor`, `New.Congruences.Lifting.ExponentLattices`, `New.Congruences.Lifting.HodgeExpansion`, `New.Congruences.Lifting.SidePoints`, `New.Spanning.Frames.Correlations`, `New.Spanning.Frames.Densities`, `New.Spanning.Frames.Levels`.
--
--   **Imports.** It imports the bundles `GRHReadableT060`, `GRHReadableT061`, `GRHReadableT062`, `GRHReadableT063`, `GRHReadableT064`, `GRHReadableT065`, `GRHReadableT066` and `GRHReadableT067` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT095`, `GRHReadableT096`, `GRHReadableT097`, `GRHReadableT098`, `GRHReadableT099`, `GRHReadableT100`, `GRHReadableT104`, `GRHReadableT105` and `GRHReadableT106`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_e6.hex_da.Def_GRHReadableT060
import Definitions.hex_b1.hex_73.Def_GRHReadableT061
import Definitions.hex_44.hex_21.Def_GRHReadableT062
import Definitions.hex_21.hex_fe.Def_GRHReadableT063
import Definitions.hex_a3.hex_b9.Def_GRHReadableT064
import Definitions.hex_36.hex_f4.Def_GRHReadableT065
import Definitions.hex_70.hex_95.Def_GRHReadableT066
import Definitions.hex_f9.hex_6b.Def_GRHReadableT067

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.FiniteVolume
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Core end GRHReadable.New.Core
namespace GRHReadable.Set end GRHReadable.Set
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

section MahlerForms

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New _root_.Core _root_.GRHReadable.New.Core _root_.Units _root_.GRHReadable.Set _root_.Set

namespace New

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n]

/-- Mahler's criterion for frames of forms that may vary, by the dual of a reduced basis. Given a
compact `K`, there are a finite `F` and compact `C`, `Cf` such that, for each invertible `J` over
`E` and adelic frame `y` with `yᴴ J y ∈ K`, some rational basis `Y` and set `s` of its columns
satisfy `New.IsBoundedDualBasis`. That is, the columns in `s` span an isotropic subspace; the
basis dual to `Y`, with its columns in `s` set to zero, has its Gram matrix in `F` and lies in `C`
in the coordinates of `y`; and the whole dual basis is bounded at the finite places by `Cf`. -/
lemma exists_isBoundedDualBasis {K : Set (GL n (𝔸 E))} (hK : IsCompact K) :
    ∃ (F : Set (Matrix n n E)) (C : Set (Matrix n n (𝔸 E))) (Cf : Set (GL n (𝔸f E))),
      F.Finite ∧ IsCompact C ∧ IsCompact Cf ∧
      ∀ (J : GL n E) (y : GL n (𝔸 E)), star y * J.map toAdele * y ∈ K →
        ∃ (Y : GL n E) (s : Finset n), IsBoundedDualBasis F C Cf J y Y s := by
  -- Take a reduced basis `Y` at `y`, of profile `x` for the compact set `M`. Call `j` short if
  -- `x j < c / 2`, for `c` as below; `s` is the set of short indices.
  obtain ⟨M, _, hM, exists_basis⟩ := exists_isCompact_profileBases E n
  -- `(Yᴴ J Y) i j`, divided by `2 ^ (x i + x j)` at infinity, lies in a compact set of adeles
  -- (`h_entry`); an element of `E` with this property is zero once `x i + x j < c`.
  obtain ⟨entries, h_entries, h_entry⟩ := exists_compact_gram_entry hM (hK.image continuous_val)
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ e < c, ∀ {a : E},
      (twoAtInfinity E ^ (-e)).val * toAdele a ∈ entries → a = 0 :=
    exists_eq_zero_of_zpow_mul_mem h_entries
  -- `Cf` holds the finite parts of the `B ∈ Mᴴ K`, and `C` the products `B⁻¹ Δ` with `Δ`
  -- integral and bounded by `2⁻¹ ^ (c / 2)` at infinity.
  let Ω : Set (Matrix n n (𝔸 E)) :=
    (Metric.closedBall 0 (2⁻¹ ^ (c / 2)) ×ˢ SetLike.coe (Ô E)).matrix
  let N : Set (GL n (𝔸 E)) := (fun (m, S) ↦ star m * S) '' M ×ˢ K
  have hN : IsCompact N := (hM.prod hK).image_of_continuous fun p ↦ star p.1 * p.2
  let C : Set (Matrix n n (𝔸 E)) := (fun (B, Δ) ↦ B⁻¹.val * Δ) '' N ×ˢ Ω
  have hC : IsCompact C :=
    (hN.prod (isCompact_closedBall_prod_integral _).matrix).image_of_continuous fun p ↦
      p.1⁻¹.val * p.2
  -- A rational Gram matrix `Aᴴ S A` with `A ∈ C` and `S ∈ K` has finitely many values.
  let F : Set (Matrix n n E) := {G | ∃ p ∈ C ×ˢ K, p.1ᴴ * p.2.val * p.1 = G.map toAdele}
  refine ⟨F, C, finitePartGL '' N,
    finite_setOf_map_toAdele_mem ((hC.prod hK).image_of_continuous fun p ↦ p.1ᴴ * p.2.val * p.1),
      hC,
    hN.image continuous_snd.generalLinearGroup_map, fun J y hy ↦ ?_⟩
  obtain ⟨x, Y, hY, -⟩ := exists_basis y
  let s : Finset n := {j | x j < c / 2}
  let Z : Matrix n n E := formDualOff J Y s
  have h_isotropic (i : n) (hi : i ∈ s) (j : n) (hj : j ∈ s) :
      (Y.valᴴ * J.val * Y.val) i j = 0 := by
    simp only [s, Finset.mem_filter_univ] at hi hj
    exact hc _ (by omega) (h_entry (mem_image_of_mem val hy) hY i j)
  -- `B = mᴴ S` for `m = y⁻¹ Y (dyadicDiag x)⁻¹ ∈ M` and `S = yᴴ J y ∈ K`.
  let B : GL n (𝔸 E) :=
    star (y⁻¹ * Y.map toAdele * (dyadicDiag x)⁻¹) * (star y * J.map toAdele * y)
  have hB_mem : B ∈ N := ⟨(y⁻¹ * Y.map toAdele * (dyadicDiag x)⁻¹, _), ⟨hY, hy⟩, rfl⟩
  have hB_eq : B = star (dyadicDiag x : GL n (𝔸 E))⁻¹ * ((formDual J Y)⁻¹.map toAdele * y) :=
    star_frame_mul_gram_eq_star_dyadicDiag_inv_mul J Y y x
  let A : Matrix n n (𝔸 E) := y⁻¹.val * Z.map toAdele
  -- `B A` is diagonal: entry `j` is `0` for short `j`, else `2 ^ (-x j)` at infinity.
  have h_diagonal :
      B.val * A = diagonal fun j ↦ if j ∈ s then 0 else (twoAtInfinity E ^ (-x j)).val := by
    have h_cancel : B * y⁻¹ * (formDual J Y).map toAdele = star (dyadicDiag x : GL n (𝔸 E))⁻¹ := by
      simp [hB_eq, mul_assoc]
    rw [← star_dyadicDiag_inv_mul_projectionOff, ← h_cancel]
    simp [A, Z, formDualOff, mul_assoc]
  have hΔ : B.val * A ∈ Ω := by
    have h_long (j : n) (hj : j ∉ s) : c / 2 ≤ x j := by simpa [s] using hj
    simpa [h_diagonal, Ω, diagonal_mem_matrix_iff, ite_mem, zpow_nonneg, twoAtInfinity,
      ← map_zpow, ← map_inv, field] using h_long
  have h_frame : A ∈ C := ⟨(B, B.val * A), ⟨hB_mem, hΔ⟩, B.inv_mul_cancel_left A⟩
  have h_gram : Aᴴ * (star y * J.map toAdele * y).val * A = (Zᴴ * J.val * Z).map toAdele := by
    simp [A, mul_assoc, star_eq_conjTranspose, ← Matrix.map_mul, conjTranspose_nonsing_inv]
  -- `dyadicDiag x` is `1` at the finite places.
  have h_finite : finitePartGL B = finitePartGL ((formDual J Y)⁻¹.map toAdele * y) := by
    simp [hB_eq, Units.ext_iff, dyadicDiag, twoAtInfinity, star_eq_conjTranspose, ← map_zpow,
      ← map_inv]
  exact ⟨Y, s, {
    isotropic := h_isotropic, frame_mem := h_frame, finitePart_mem := ⟨B, hB_mem, h_finite⟩
    gram_mem := ⟨(A, star y * J.map toAdele * y), ⟨h_frame, hy⟩, h_gram⟩ }⟩

end New

end MahlerForms

/-!
## Haar measure on the adelic unitary group and integration over [G]

The `volume` on the adelic unitary group `New.G` is a Haar measure: `G` is a product whose first
factor `GInf` carries a product (pi) Haar measure, and `volume` on `G` is the product measure.
-/

/-! ## Finite volume of [G] and integrability of counts of rational matrices -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.FirstMinimumShortBases
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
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

section ShortBasis

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.RealInnerProductSpace _root_.Prod

namespace New.Space

variable {E n : Type*} [Field E] [CMType E]
variable [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)
variable {N : ℕ} [NeZero N]

/-- Short bases in the standard space `New.stdSpace`, which has all signs `1` and so is definite.
Let `N ≠ 0` be a natural number in the different of `E` and `g` a finite adelic unitary matrix. Some
`Y` in `GL n E` has `g⁻¹ Y` integral (all entries in `Ô E`, `New.IsIntMatrix`) and entries of
absolute value at most `6 N (f n)²` at every complex embedding, where `f` is the number of infinite
places. -/
lemma exists_short_basis_stdSpace (h_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) (g : Gf E n) :
    ∃ Y : GL n E,
      IsIntMatrix (Ô E)
        ((g⁻¹.val.val : Matrix n n (𝔸f E)) * Y.val.map (algebraMap E (𝔸f E))) ∧
      ∀ (φ : E →+* ℂ) (i j : n), ‖φ (Y i j)‖ ≤ shortBasisConst E n N := by
  -- Take a short basis at the point `(1, g)` of the standard space, which is definite.
  let P : Space E n (fun _ : n ↦ 1) := (stdSpace E n).move (1, g)
  obtain ⟨Y, hY⟩ : ∃ Y : GL n E, ∀ j : n,
      Y.val.col j ∈ P.latticeBall (shortBasisConst E n N / P.firstMinimum) :=
    P.exists_short_basis h_diff
  choose h_mem h_norm using hY
  refine ⟨Y, fun i j ↦ ?_, fun φ i j ↦ ?_⟩
  · -- An entry of `g⁻¹ Y` is a finite coordinate of a column of `Y` at the point `(1, g)`.
    have h_entry : (g⁻¹.val.val * Y.val.map (algebraMap E (𝔸f E))) i j =
        (P.vecAtPoint (Y.val.col j) i).2 := by
      simp [P, ↓vecAtPoint_move, Matrix.mul_apply, Matrix.mulVec, dotProduct, vecAtPoint, snd_sum]
    rw [h_entry]
    exact h_mem j i
  -- Here `1 ≤ firstMinimum`, and the norm of a column bounds its coordinate at the place of `φ`.
  have h_min : 1 ≤ P.firstMinimum := one_le_firstMinimum fun _ _ ↦ rfl
  have h_abs : ‖φ (Y i j)‖ = ‖P.archCoords (Y.val.col j) (.mk φ, i)‖ := by
    simp [P, archCoords, ↓vecAtPoint_move, Matrix.mulVec, dotProduct, ← InfinitePlace.apply,
      vecAtPoint, fst_sum, Matrix.one_apply]
  calc ‖φ (Y i j)‖
    _ ≤ ‖P.archCoords (Y.val.col j)‖ := h_abs.trans_le (PiLp.norm_apply_le _ _)
    _ ≤ shortBasisConst E n N / P.firstMinimum := h_norm j
    _ ≤ shortBasisConst E n N := div_le_self (Nat.cast_nonneg _) h_min

end New.Space

end ShortBasis

/-! ## The first minimum of the lattice of an orthogonal sum of spaces -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.DefiniteClassSums
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLevelPrincipalLevelOfFactNeRingOfIntegersOfNat _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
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

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {W : Type*} [RCLike W]

namespace Space

/-- Let `V` be a space with all signs `1`: a hermitian matrix `J` over `E` and a point `x`. Write
`V.Γ` for its rational points `x⁻¹γx` (`γ ∈ U(J)(E)`) in `G = G_∞ × G_f`, and `V.Γf` for their
finite parts in `Gf E n`. Let `F` be a continuous left `V.Γ`-invariant function on `G` whose
integral over `G_∞` at `(·, g)` is `f g`, and let `K` be a level (an open subgroup of
`K₀ = stdLevel E n = G_f ∩ GL_n(Ô)`) that fixes `f` under right translation. Then the integral of
`F` over `V.Γ \ G` against `V.quotMeasure` (with `vol G_∞ = vol K₀ = 1`) is `[K₀ : K]⁻¹` times the
class sum of `f`, which is the sum over the double cosets `V.Γf g K` of
`f g / #(V.Γf ∩ g K g⁻¹)`. -/
lemma integral_quotMeasure_eq_classSum {V : Space E n 1} {F : G E (1 : n → ℤˣ) → W}
    {f : Gf E n → W} (hF_left : V.Γ.FixesLeft F)
    (hF_avg : ∀ g : Gf E n, ∫ x : GInf E (1 : n → ℤˣ), F (x, g) = f g)
    (K : Subgroup (Gf E n)) [hK : IsLevel K] (hf_stab : K ≤ rightStabilizer f)
    (hF_cont : Continuous F) :
    ∫ g : G E (1 : n → ℤˣ), F g ∂V.quotMeasure = (stdLevelIndex K : W)⁻¹ * classSum V.Γf K f := by
  classical
  -- Cut `F` into the pieces `Φ u` on the cosets `G_∞ × u K`, `u` a class representative, and unfold
  -- each piece. The projection to `Gf E n` maps `V.Γ` bijectively onto `V.Γf`.
  let finPart (γ : V.Γ) : Gf E n := (γ : G E (1 : n → ℤˣ)).2
  have h_inj : Function.Injective finPart :=
    (V.fact_embFin_injective.out.injOn_range (g := Prod.snd)).injective
  have h_surj : ∀ a ∈ V.Γf, ∃ γ : V.Γ, finPart γ = a :=
    forall_mem_range.2 fun γ ↦ ⟨⟨V.ratEmbed γ, γ, rfl⟩, rfl⟩
  -- `T g h : Finset V.Γ` is the set of `γ` with `g⁻¹ * finPart γ * h ∈ K`; it has
  -- `#(classAut V.Γf K g)` elements if `g` and `h` lie in one class, and none otherwise.
  have h_transporter : ∀ g h : Gf E n, ∃ T : Finset V.Γ,
      (∀ γ : V.Γ, γ ∈ T ↔ finPart γ ∈ V.Γf ∧ g⁻¹ * finPart γ * h ∈ K) ∧
      T.card = if DoubleCoset.mk V.Γf K g = DoubleCoset.mk V.Γf K h
        then Nat.card (classAut V.Γf K g) else 0 :=
    exists_transporter V.Γf h_inj h_surj K
  choose T hT card_T using h_transporter
  let Φ (u : Gf E n) : G E (1 : n → ℤˣ) → W := (univ ×ˢ ((u * ·) '' K)).indicator F
  have h_int (u : Gf E n) : Integrable (Φ u) := by
    have h_compact :
        IsCompact (univ ×ˢ ((u * ·) '' (K : Set (Gf E n))) : Set (G E (1 : n → ℤˣ))) :=
      isCompact_univ.prod (hK.isCompact.image (continuous_const_mul u))
    exact (hF_cont.continuousOn.integrableOn_compact h_compact).integrable_indicator
      h_compact.measurableSet
  -- The `γ` that move `g` into `G_∞ × u K` form the finite set `T u g.2`, and `F (γ * g) = F g`.
  have h_orbit (u : Gf E n) (g : G E (1 : n → ℤˣ)) :
      ∫ γ : V.Γ, Φ u (γ • g) ∂count = ((T u g.2).card : ℝ) • F g := by
    have h_ind : (fun γ : V.Γ ↦ Φ u (γ • g)) = (T u g.2 : Set V.Γ).indicator fun _ ↦ F g := by
      ext ⟨_, δ, rfl⟩
      have hγ : (V.ratEmbed δ).2 ∈ V.Γf := ⟨δ, rfl⟩
      simp [Φ, finPart, indicator, hT, hγ, Subgroup.smul_def, hF_left _ ⟨δ, rfl⟩, mul_assoc]
    rw [h_ind, integral_indicator_const _ (T u g.2).measurableSet, measureReal_def,
      count_apply_finset, ENNReal.toReal_natCast]
  -- Only the class `c` of `g.2` contributes, with as many terms as `c.out` has automorphisms.
  let weight (c : DoubleCosets V.Γf K) : ℝ := (Nat.card (classAut V.Γf K c.out) : ℝ)⁻¹
  have h_weight (c : DoubleCosets V.Γf K) : weight c * Nat.card (classAut V.Γf K c.out) = 1 :=
    have h_finite : Finite (classAut V.Γf K c.out) := finite_aut c.out
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  have h_term (g : G E (1 : n → ℤˣ)) (c : DoubleCosets V.Γf K) :
      weight c • ∫ γ : V.Γ, Φ c.out (γ • g) ∂count =
        if c = DoubleCoset.mk V.Γf K g.2 then F g else 0 := by
    rw [h_orbit, card_T, out_eq', smul_smul]
    split_ifs
    · rw [h_weight, one_smul]
    · rw [Nat.cast_zero, mul_zero, zero_smul]
  have h_sum (g : G E (1 : n → ℤˣ)) : F g = ∑ c, weight c • ∫ γ : V.Γ, Φ c.out (γ • g) ∂count := by
    simp only [h_term, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h_unfold (c : DoubleCosets V.Γf K) :
      Integrable (fun g : G E (1 : n → ℤˣ) ↦ ∫ γ : V.Γ, Φ c.out (γ • g) ∂count) V.quotMeasure ∧
        ∫ g, ∫ γ : V.Γ, Φ c.out (γ • g) ∂count ∂V.quotMeasure = ∫ g, Φ c.out g :=
    integral_quotMeasure_integral (h_int c.out)
  have h_vol (u : Gf E n) : ∫ g, Φ u g = (stdLevelIndex K : W)⁻¹ * f u :=
    integral_indicator_univ_prod_coset hF_avg K hf_stab u (h_int u)
  calc ∫ g, F g ∂V.quotMeasure
      = ∑ c, ∫ g, weight c • ∫ γ : V.Γ, Φ c.out (γ • g) ∂count ∂V.quotMeasure := by
        rw [funext h_sum]
        exact integral_finsetSum _ fun c _ ↦ (h_unfold c).left.smul (weight c)
    _ = ∑ c, weight c • ((stdLevelIndex K : W)⁻¹ * f c.out) := by
        simp only [integral_smul, (h_unfold _).right, h_vol]
    _ = (stdLevelIndex K : W)⁻¹ * classSum V.Γf K f := by
        rw [classSum, finsum_eq_sum_of_fintype, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [mul_smul_comm, inv_natCast_smul_eq ℝ ℚ]

/-- Let `V` be a space with all signs `1`. Write `V.Γ` for its rational points `x⁻¹γx`
(`γ ∈ U(J)(E)`) in `G = G_∞ × G_f` and `V.Γf` for their finite parts, and let `K` be a level, an
open subgroup of `K₀ = stdLevel E n = G_f ∩ GL_n(Ô)`. Let `y` on `G_f` be left `V.Γf`-invariant with
open right stabiliser. Then `classIntegral V.Γf K y` equals `[K₀ : K]` times the integral of
`g ↦ y g_fin` over `V.Γ \ G` against `V.quotMeasure` (with `vol G_∞ = vol K₀ = 1`), where
`classIntegral V.Γf K y` is the sum over the double cosets `V.Γf g K'` of
`y g / #(V.Γf ∩ g K' g⁻¹)`, with `K' = rightStabilizer y ⊓ K`, divided by `[K : K']`. -/
theorem classIntegral_eq_integral {V : Space E n 1} {y : Gf E n → W}
    (hy : y ∈ smoothInvariants V.Γf) (K : Subgroup (Gf E n)) [hK : IsLevel K] :
    classIntegral V.Γf K y =
      (stdLevelIndex K : W) * ∫ g : G E (1 : n → ℤˣ), y g.2 ∂V.quotMeasure := by
  -- The integral is `[stdLevel : S]⁻¹` times the class sum at the level `S = Stab y ∩ K`.
  obtain ⟨(hy_left : V.Γf.FixesLeft y), (hy_open : IsOpen (rightStabilizer y : Set (Gf E n)))⟩ := hy
  have hS : IsLevel (rightStabilizer y ⊓ K) := ⟨inf_le_of_right_le hK.le, hy_open.inter hK.isOpen⟩
  have h_left : V.Γ.FixesLeft fun g ↦ y g.2 :=
    forall_mem_range.2 fun γ g ↦ hy_left _ ⟨γ, rfl⟩ g.2
  have h_index : (stdLevelIndex (rightStabilizer y ⊓ K) : W) =
      (rightStabilizer y).relIndex K * stdLevelIndex K := by
    rw [← inf_relIndex_right, ← Nat.cast_mul, relIndex_mul_relIndex _ _ _ inf_le_right hK.le]
  have h_integral : ∫ g : G E (1 : n → ℤˣ), y g.2 ∂V.quotMeasure =
      (stdLevelIndex (rightStabilizer y ⊓ K) : W)⁻¹ * classSum V.Γf (rightStabilizer y ⊓ K) y :=
    integral_quotMeasure_eq_classSum h_left (fun g ↦ by simp) _ inf_le_left
      (isLocallyConstant_of_eventually_mul <| hy_open.mem_nhds (one_mem _)).continuous.snd'
  rw [h_integral, h_index, mul_inv_rev, mul_assoc,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 (isCompact_stdLevel.relIndex_ne_zero hK.isOpen)),
    classIntegral, inv_natCast_smul_eq ℚ W, smul_eq_mul]

end Space

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.Basic
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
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

namespace Space

variable {V e F F'}

/-- The Petersson product is definite: an automorphic function F that is square integrable on
Γ\G and has ⟨F, F⟩ = 0 vanishes everywhere. -/
lemma IsAutomorphic.eq_zero_of_petersson_self (h : V.IsAutomorphic F)
    (hF : MemLp F 2 V.quotMeasure) (h_pet : V.petersson F F = 0) :
    F = 0 := by
  -- `∫ ‖F‖ ^ 2 = 0`, so `F` vanishes almost everywhere on the quotient
  have h_int : ∫ g, ‖F g‖ ^ 2 ∂V.quotMeasure = 0 := by
    simpa [RCLike.conj_mul, ← Complex.ofReal_pow, integral_complex_ofReal, petersson] using h_pet
  have h_ae : ∀ᵐ g ∂V.quotMeasure, F g = 0 := by
    simpa [Filter.EventuallyEq] using
      (integral_eq_zero_iff_of_nonneg (fun g ↦ sq_nonneg _) hF.norm.integrable_sq).1 h_int
  -- the zero set of `F` is stable under `V.Γ`, hence dense; and `F` is continuous
  have h_dense : Dense {g | F g = 0} :=
    dense_of_ae_orbitMeasure (fun (γ : V.Γ) g hg ↦ (h.rat_mul γ γ.2 g).trans hg) h_ae
  exact h.continuous.ext_on h_dense continuous_zero fun _ hg ↦ hg

lemma IsForm.memLp (hF : V.IsForm e F) : MemLp F 2 V.quotMeasure :=
  hF.isBoundedMeasurable.memLp_top.mono_exponent le_top

end Space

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
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.SelmerModules
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

namespace New.Selmer

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [EmbeddedNumberField E]
  [NumberField.IsCMField E] (Λ : Type) [CommRing Λ] [Algebra ℤ_[ℓ] Λ] (e ν : ℕ)

/-! ### Tate twists and the odd part of Ш -/

/-- The elements of `Gal(Ω/E)` on which the local condition above `ℓ` is imposed. For `e = 0` they
form the union of the inertia groups at the places `A` of `Ω` above `ℓ`. For `e ≠ 0` they are the
elements of the decomposition groups at these places with trivial cyclotomic character. -/
def shaLocalSet : Set Gal(Ω/E) :=
  {g : Gal(Ω/E) | ∃ A : ClosurePlace, A.valuation ℓ < 1 ∧
    if e = 0 then g ∈ inertiaGroup Gal(Ω/E) A
    else g ∈ decompGroup Gal(Ω/E) A ∧ cyclotomicChar Ω ℓ g = 1}

end New.Selmer

namespace New.OddPart

/-!
## Locally constant cocycles and the components for `Υ = cyc ^ e * ψ`

* `New.OddPart.inertiaOff N l T`: inertia over `ℚ(μ_N)` at the places above neither `l` nor a prime
  of `T`.
-/

section

variable {O : Type*} [CommRing O] {N : ℕ} (l e : ℕ) [NeZero N] [Fact l.Prime] [Algebra ℤ_[l] O]
  (ψ : DirichletCharacter O N)

/-- The character Υ = cyc^e·ψ of Gal(ℚ̄/ℚ) with values in O^×, for a prime `l`, a `ℤ_l`-algebra `O`
and a Dirichlet character `ψ` modulo `N` with values in `O`: cyc is the l-adic cyclotomic
character, and ψ is read through the action on N-th roots of unity. -/
def _root_.GRHReadable.New.cyclotomicPowDirichlet : Gal(Ω/ℚ) →* Oˣ :=
  cyclotomicCharIn (Γ := Gal(Ω/ℚ)) O Ω l ^ e * ψ.toUnitHom.comp (cyclotomicCharMod Ω N)

end

/-!
## Places of ℚ̄ above a rational prime

Places are valuation subrings `B`, and `B.valuation q < 1` says that `B` lies above `q`.
-/

end New.OddPart

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.AdelicRepresentation
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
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

/-! ## The space 𝒮(V) and its operators -/

/-! ## Laws of the Weil representation -/

/-!
## Existence and uniqueness of theta functionals

The tool is Fourier analysis on the compact quotient of `𝔸^n` by `Λ = V.ratVectors`, whose
characters are `x ↦ β x (V.vecAtPoint γ) ^ 2`, `γ ∈ E^n` (`New.Space.isDualFamily_beta_sq`).
-/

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

variable {E : Type _} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) (c : ℂ) (x y : n → 𝔸 E) (f f' : 𝒮 V)

/-- For f, f' in 𝒮(V), the family ⟨f', ϱ(γ)f⟩, γ running over the rational vectors of V, is summable
with sum θ(f) times the complex conjugate of θ(f').

This is Fourier inversion at 0 on the compact group of adelic vectors modulo rational vectors, for
the function x ↦ θ(ϱ(x)f)·conj(θ(ϱ(x)f')), whose Fourier coefficients, suitably indexed, are the
⟨f', ϱ(γ)f⟩. -/
lemma hasSum_dataInner :
    HasSum (fun γ : n → E ↦ V.dataInner f' (V.ϱ (V.vecAtPoint γ) f)) (V.θ f * conj (V.θ f')) := by
  -- This is the summation formula `hasSum_modelInner`, whose constant (the mean for the vacuum) is
  -- `1`.
  obtain ⟨h_inv, h_mean⟩ := V.isThetaFunctional_rawTheta
  rw [theta_eq_rawTheta]
  exact (h_inv.hasSum_modelInner h_inv h_mean f' f).congr_fun fun _ ↦ (one_mul _).symm

end New.Space

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.IsotropicSplitting
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hyperbolic space and splittings of a hermitian space along isotropic subspaces

A hermitian space `V : New.Space E n s` has Gram matrix `V.J` over `E` and an adelic frame `V.x`
taking it to `New.stdForm E s`. `New.G E s` is the adelic unitary group of that form, and `V.Γ` is
its group of rational points. Here `E` is a CM field (`CMType E`), and `WeilData E` supplies the
purely imaginary `j` (`star j = -j`) used below. The file constructs hyperbolic space together with
its frame, and defines adelic matrices that are orthonormal at the infinite places and integral at
the finite ones. It then studies a splitting, or Witt decomposition,
`V = (range l ⊕ range k) ⊥ i V₀` with `l` and `k` isotropic and dual: it gives the frames and
coordinates of the splitting in adelic form, the Levi and unipotent elements of the stabiliser of
`range k`, the law of a mixed model, and points adapted to the splitting.

## Main definitions and results

* `New.hyperbolicSpace`: the hyperbolic space of rank `2 p` as a `New.Space`, that is, with an
  adelic frame that carries its Gram matrix to the standard form of signs `New.hyperbolicSigns p`
  (`p` times `+1`, `p` times `-1`).
* `New.Exchange.IsOrthoIntegral`: adelic matrices with orthonormal columns at the infinite places
  and integral finite part. The frame of `New.hyperbolicSpace` and its inverse are such
  (`New.Exchange.isOrthoIntegral_hyperbolicSpace`), and the property is stable under products, block
  sums and choice of columns.
* `New.Space.Splitting.levi`, `New.Space.Splitting.radicalElement`: Levi and unipotent elements;
  every `g` with `g k = k a` is a product of the two
  (`New.Space.Splitting.exists_eq_radicalElement_mul_levi`), and the unipotent elements make up the
  unipotent radical (`New.Space.Splitting.exists_eq_radicalElement_iff`).
* `New.Space.Splitting.IsAdapted`: elements of `G` adapted to a splitting and to `t` in `GL_p(𝔸)`;
  they exist (`New.Space.Splitting.exists_isAdapted_and_frame_eq`).
* `New.Space.Splitting.siegelParabolic_sup_symm_eq_top`: if `V₀` is zero, the stabilizers of the
  spans of `k` and of `l` generate the rational unitary group of `V`.
* `New.Space.Splitting.exists_isCompact_rat_mul_radicalElement_mem`: the rational points of the
  unipotent radical are cocompact.

Notions from other files:
* `New.stdForm E s`: the diagonal adelic matrix that is `diag s` at every infinite place and the
  identity at the finite places.
* `New.G.adeleMatrix`: the `n × n` adelic matrix of an element of the adelic unitary group
  `New.G E s`.
* `New.evalInf w`: evaluation of an adele at the infinite place `w`, a ring map to `ℂ`.
* `Ô E`: the integral finite adeles.

## Relation to the literature

Known; see `Lib.Adelic.Witt.IwasawaDecomposition` and `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

/-! ## Hyperbolic space; matrices orthonormal at infinity and integral -/

/-! ## Splitting along isotropic subspaces: Levi and unipotent parts -/

section Splitting

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Exchange _root_.Fintype _root_.GRHReadable.New.G _root_.GRHReadable.Function _root_.Function

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₁ : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ} (g : G E s)

/-- The inverse of `g` has the matrix `S gᴴ S`, with `S = stdForm E s`. -/
lemma G.adeleMatrix_inv : g⁻¹.adeleMatrix = stdForm E s * g.adeleMatrixᴴ * stdForm E s :=
  U.coe_inv (by simp) g.toUnitary

end

/-! ### Splittings -/

end New

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Exchange _root_.Fintype _root_.GRHReadable.New.G _root_.GRHReadable.Function _root_.Function

variable {E : Type*} [Field E] [CMType E] {n n₁ : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ} {g : G E s} {V₁ : Space E n₁ s₁} {V : Space E n s}
  [WeilData E] {n₀ p q : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) {a : Matrix p p (𝔸 E)}
  (c : Matrix n₀ p (𝔸 E)) (b : Matrix p p (𝔸 E))

namespace Space.Splitting

/-! ### Adelic frames and dual coordinates -/

/-! ### The Levi subgroup, and composition of splittings -/

/-! ### The unipotent radical and the Levi decomposition -/

attribute [local simp] _root_.GRHReadable.New.Space.Splitting.conjTranspose_coord
attribute [local simp] _root_.GRHReadable.New.Space.Splitting.levi
attribute [local simp] _root_.GRHReadable.New.Space.Splitting.radicalElement
attribute [local simp↓] _root_.GRHReadable.New.Space.Splitting.radicalElement_mul
lemma radicalElement_inv : (D.radicalElement c b)⁻¹ = D.radicalElement (-c) (-b) :=
  inv_eq_of_mul_eq_one_right (ext_adeleMatrix (by simp [Matrix.mul_assoc]))

/-- For two unipotent elements, the first with `c = 0`, the product adds the parameters `b`. -/
lemma radicalElement_zero_mul (b' : Matrix p p (𝔸 E)) :
    D.radicalElement 0 b * D.radicalElement c b' = D.radicalElement c (b + b') := by
  simp [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]

/-! ### The law of the mixed model, and adapted points -/

variable (g : G E s) (t : GL p (𝔸 E))

/-! ### Rational elements -/

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
omit [WeilData E] in
/-- The Levi element of a rational matrix `a` in `GL_p(E)` and a rational point `g₀` of `V₀` is a
rational point of `V`. -/
lemma levi_mem_Gamma (a : GL p E) {g₀ : G E s₀} (hg₀ : g₀ ∈ V₀.Γ) :
    D.levi (GeneralLinearGroup.map toAdele a, g₀) ∈ V.Γ := by
  obtain ⟨γ, rfl⟩ := hg₀
  -- In the rational coordinates of V the Levi element is a matrix over E (the frames cancel).
  have h_rat : V.x.val * (D.levi (.map toAdele a, V₀.ratEmbed γ)).adeleMatrix * V.x⁻¹.val =
      (D.k * a.val * D.lᴴ * V.J + D.i * γ.val.val * V₀.J⁻¹ * D.iᴴ * V.J +
        D.l * a⁻¹.valᴴ * D.kᴴ * V.J).map toAdele := by
    have h_cancel (M : Matrix n₀ n (𝔸 E)) : V₀.x.val * (V₀.x⁻¹.val * M) = M := by simp
    -- `-coe_units_inv` keeps `x₀⁻¹` a unit, so that `h_cancel` cancels it against `x₀`.
    simp [adeleMatrix_ratEmbed, ← map_inv, map_J, map_J_inv, Matrix.map_add, -coe_units_inv,
      kAdelic, lAdelic, iAdelic, kCoord, lCoord, iCoord, ratMap, Matrix.mul_assoc, Matrix.mul_add,
      Matrix.add_mul, h_cancel]
  exact V.mem_Gamma_iff_range.mpr fun i j ↦ ⟨_, (congrFun₂ h_rat i j).symm⟩

end Space.Splitting

end New

end Splitting

/-! ## Two opposite parabolic subgroups generate the group of a split space -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Witt.IwasawaDecomposition
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Maximal compact subgroup, splittings of isotropic frames and the Iwasawa decomposition

The file concerns the adelic unitary group `New.G E s` of a CM field `E` and its maximal compact
subgroup `New.maxCompact E s`, and the stabiliser of the span of k for a splitting of a hermitian
space along dual isotropic frames k, l. After the first section `E` carries a CM type and, for the
most part, Weil data (`New.WeilData`: roots of unity of order 5040, a purely imaginary element `j`
and further choices).

## Main definitions and results

* `New.Space.exists_splitting`: every isotropic frame `k` of a hermitian space `V` is part of a
  splitting `V = range l ⊕ V₀ ⊕ range k` (`New.Space.Splitting`, a Witt decomposition). The proof
  compares `V` with the sum of a hyperbolic space and a standard space by Landherr's theorem
  (`New.Space.landherr`) and moves the frame by Witt's theorem (`New.Space.witt`).
* `New.Space.Splitting.radicalCentre`: the centre of the radical, parametrised additively by adelic
  matrices M through M − M*; it sends rational matrices to rational points.
* `New.Space.Splitting.centreCoeff`: the Fourier coefficients of a function along this centre.
* `New.Space.Splitting.iwasawa`: the Iwasawa decomposition for the maximal compact subgroup
  `New.maxCompact`, obtained at each infinite place and over the finite adeles from Witt's theorem
  (`New.Space.Splitting.iwasawa_of_witt`). The compact factor can be taken trivial where the given
  element is (`New.Space.Splitting.exists_mem_maxCompact_actsOnFrame_and_eq_one`).
* `New.Space.Splitting.exists_eq_radicalElement_mul_levi_mul_isAdapted`: every element is a product
  of an element of the radical, a Levi element and an element adapted to the splitting.

Notions from other files:
* `New.G E s`: the adelic unitary group of the form ε (`New.stdForm`) that is diag(s) at the
  infinite places and the identity at the finite places; `g.adeleMatrix` is the adelic matrix of
  `g`.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with
  xᴴJx = ε; `W.Γ` is the group of rational points in `New.G E s`.
* `New.U A`: the unitary group of a matrix A.
* `New.parabolic`: the invertible matrices that are block upper triangular for a level function.

## Relation to the literature

Known results: Witt's extension theorem for hermitian forms and for unimodular hermitian lattices,
and the Iwasawa decomposition. Witt's theorem is imported: over fields with a nontrivial involution
for invertible hermitian forms (`New.witt`), and over the integral finite adeles only for primitive
frames of the identity form over a CM field containing the roots of unity of order 5040
(`New.witt_Ô`). Its form in the maximal compact subgroup at an infinite place is deduced here: an
isotropic subspace is the graph of an isometry between the coordinates of the two signs. Source: U.
A. First, Witt's extension theorem for quadratic spaces over semiperfect rings, J. Pure Appl.
Algebra 219 (2015), Cor. 4.9 (for fields, Dieudonné, La géométrie des groupes classiques, 1955; for
lattices, Jacobowitz, Amer. J. Math. 84 (1962)). For the Iwasawa decomposition at the finite places:
J. Tits, Reductive groups over local fields, Proc. Sympos. Pure Math. 33 (1979), part 1, 3.3.2 and
3.8.1.
-/

noncomputable section

/-!
## The maximal compact subgroup of the adelic unitary group

`New.G E s` is the adelic unitary group of the CM field `E`: one complex unitary group of the sign
matrix `New.signMatrix s` for each infinite place, times the unitary group of the identity matrix
over the finite adeles.
-/

section MaximalCompact

variable (E : Type*) {n : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Fintype n]
  [DecidableEq n] (s : n → ℤˣ)

/-- The subgroup K_∞K₀ of G: elements that are unitary matrices at each infinite place and lie
in GL_n(Ô) at the finite places. -/
noncomputable def New.maxCompact : Subgroup (G E s) :=
  Subgroup.prod (Subgroup.pi Set.univ fun _ : NumberField.InfinitePlace E ↦ maxCompactU s)
    (stdLevel E n)

variable {E s}

lemma New.isCompact_maxCompact : IsCompact (maxCompact E s : Set (G E s)) := by
  -- It is a product of copies of the compact group U(diag s) ∩ U(n) with the compact group
  -- `stdLevel`.
  have h_inf : IsCompact (maxCompactU s : Set (USign s)) :=
    isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace (maxCompactU s)))
  exact (isCompact_univ_pi fun _ ↦ h_inf).prod isCompact_stdLevel

/-- An element of the adelic unitary group lies in the maximal compact subgroup exactly when its
matrix has orthonormal columns at every infinite place and integral finite entries
(`New.Exchange.IsOrthoIntegral`). -/
lemma New.mem_maxCompact_iff_isOrthoIntegral_adeleMatrix {g : G E s} :
    g ∈ maxCompact E s ↔ Exchange.IsOrthoIntegral g.adeleMatrix := by
  have h_inf (w : NumberField.InfinitePlace E) : g.fst w ∈ maxCompactU s ↔
      (g.adeleMatrix.map (evalInf w)).conjTranspose * g.adeleMatrix.map (evalInf w) = 1 := by
    rw [maxCompactU, Subgroup.mem_subgroupOf, mem_U, Matrix.mul_one]
    rfl
  rw [maxCompact, Subgroup.mem_prod, Subgroup.mem_pi, mem_stdLevel]
  simp only [Set.mem_univ, forall_const, h_inf, Exchange.IsOrthoIntegral, G.adeleMatrix_snd]

end MaximalCompact

/-! ## Existence of splittings of isotropic frames -/

section SplittingExists

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexOrder _root_.GRHReadable.New _root_.GRHReadable.New.Exchange _root_.Fintype

open scoped _root_.Classical in
/-- If a complex matrix `X` is isotropic for the form diag(s), then its rank is at most the number
of coordinates `i` with `s i = ε`, for either sign `ε`. -/
lemma New.rank_le_card_preimage_of_isotropic {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {s : n → ℤˣ} {X : Matrix n p ℂ} (h_iso : Xᴴ * signMatrix s * X = 0) (ε : ℤˣ) :
    X.rank ≤ card (s ⁻¹' {ε}) := by
  -- XᴴX = ε Xᴴ (diag s + ε) X, and diag s + ε vanishes where s ≠ ε.
  let d : n → ℂ := fun i ↦ s i + ε
  have hd : diagonal d = signMatrix s + (ε : Matrix n n ℂ) := (diagonal_add _ _).symm
  have h_gram : Xᴴ * X = ε • Xᴴ * diagonal d * X := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp [hd, Matrix.mul_add, Matrix.add_mul, h_iso]
  have h_supp (i : n) (hi : d i ≠ 0) : i ∈ s ⁻¹' {ε} := by
    contrapose! hi
    simp [d, Int.units_ne_iff_eq_neg.1 hi]
  calc X.rank = (ε • Xᴴ * diagonal d * X).rank := by rw [← h_gram, rank_conjTranspose_mul_self]
    _ ≤ (diagonal d).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    _ = card {i : n // d i ≠ 0} := rank_diagonal d
    _ ≤ card (s ⁻¹' {ε}) := card_subtype_mono _ _ h_supp

open scoped _root_.Classical in
/-- If each sign occurs at least `card p` times in `s`, then the coordinates can be numbered by
`(p ⊕ p) ⊕ Fin m` so that the first copy of `p` has sign 1 and the second sign -1: the signs become
`hyperbolicSigns p` (1 on the first copy, -1 on the second) joined with some `s₀` on `Fin m`. -/
lemma New.exists_equiv_hyperbolicSigns {n p : Type*} [Fintype n] [Fintype p] {s : n → ℤˣ}
    (h_card : ∀ ε : ℤˣ, card p ≤ card (s ⁻¹' {ε})) :
    ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (e : (p ⊕ p) ⊕ Fin m ≃ n), s ∘ e = hyperbolicSigns p ⊕ᵥ s₀ := by
  obtain ⟨f⟩ : Nonempty (p ↪ s ⁻¹' {1}) := Function.Embedding.nonempty_of_card_le (h_card 1)
  obtain ⟨f'⟩ : Nonempty (p ↪ s ⁻¹' {-1}) := Function.Embedding.nonempty_of_card_le (h_card (-1))
  have hf (i : p) : s (f i) = 1 ∧ s (f' i) = -1 := ⟨(f i).prop, (f' i).prop⟩
  let φ : p ⊕ p → n := Sum.elim (fun i ↦ f i) (fun i ↦ f' i)
  have hφ : φ.Injective :=
    (Subtype.val_injective.comp f.injective).sumElim (Subtype.val_injective.comp f'.injective)
      fun i j h_eq ↦ by simpa [hf] using congrArg s h_eq
  let e : (p ⊕ p) ⊕ Fin (card {a : n // a ∉ Set.range φ}) ≃ n :=
    ((Equiv.ofInjective φ hφ).sumCongr (equivFin {a : n // a ∉ Set.range φ}).symm).trans
      (Equiv.sumCompl (· ∈ Set.range φ))
  refine ⟨_, fun i ↦ s (e (.inr i)), e, funext fun x ↦ ?_⟩
  rcases x with (i | i) | i <;> simp [e, φ, hf]

open scoped _root_.Classical in
/-- If the columns of a left invertible matrix `k` span an isotropic subspace of `V`, then each
sign occurs among the signs `s` of `V` at least as often as `k` has columns. -/
lemma New.Space.card_le_card_preimage_of_isotropic {E : Type*} [Field E] [CMType E] {n p : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] {s : n → ℤˣ} (V : Space E n s)
    {k : Matrix n p E} (hk : HasLeftInv k) (h_iso : kᴴ * V.J * k = 0) (ε : ℤˣ) :
    card p ≤ card (s ⁻¹' {ε}) := by
  -- At an infinite place w, the frame k in standard coordinates gives a complex matrix X of full
  -- rank that is isotropic for diag s.
  let w : NumberField.InfinitePlace E := Classical.ofNonempty
  let X : Matrix n p ℂ := (V.x⁻¹.val * k.map toAdele).map (evalInf w)
  obtain ⟨l, hl⟩ : ∃ l : Matrix p n E, l * k = 1 := hk
  let L : Matrix p n ℂ := (l.map toAdele * V.x.val).map (evalInf w)
  have hLX : L * X = 1 := by simp [L, X, ← Matrix.map_mul, Matrix.mul_assoc, hl]
  have h_rank : card p ≤ X.rank := by simpa [hLX] using L.rank_mul_le_right X
  have h_sign : (stdForm E s).map (evalInf w) = signMatrix s := by
    simp [signMatrix, stdForm]
  have hX : Xᴴ * signMatrix s * X = 0 :=
    calc Xᴴ * signMatrix s * X
        = ((V.x⁻¹.val * k.map toAdele)ᴴ * stdForm E s * (V.x⁻¹.val * k.map toAdele)).map
            (evalInf w) := by
          rw [Matrix.map_mul, Matrix.map_mul, h_sign, conjTranspose_map (evalInf w) fun _ ↦ rfl]
      _ = 0 := by simp only [V.gram_at_point_eq_map, h_iso, Matrix.map_zero, map_zero]
  exact h_rank.trans (rank_le_card_preimage_of_isotropic hX ε)

end SplittingExists

/-!
## Adapted elements, the centre of the radical and the Iwasawa decomposition

H is a splitting of W over W₀ (`New.Space.Splitting`): dual isotropic frames k, l and a copy of W₀
orthogonal to both. In standard adelic coordinates k is `New.Space.Splitting.kAdelic`; the
stabiliser of its span has a unipotent radical with elements `New.Space.Splitting.radicalElement`
and a Levi subgroup parametrised by `New.Space.Splitting.levi`.
-/

namespace New.Space.Splitting

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.ComplexOrder _root_.GRHReadable.New.G

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n n₀ p : Type _} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {W : Space E n s} {W₀ : Space E n₀ s₀}
  (H : W.Splitting W₀ p)

/-! ### Adapted elements -/

variable {H} in
omit [WeilData E] in
/-- An element adapted to the splitting `H` and the basis `γ` (its frame `H.frameAt h γ`, the matrix
h⁻¹ (l (γ⁻¹)ᴴ, k γ, ι) built from the frames `H.lAdelic`, `H.kAdelic` and the embedding `H.iAdelic`,
has orthonormal columns at the infinite places and is integral) stays adapted after right
multiplication by an element of the maximal compact subgroup. -/
lemma IsAdapted.mul_of_mem_maxCompact {h κ : G E s} {γ : GL p (𝔸 E)} (h_adapted : H.IsAdapted h γ)
    (hκ : κ ∈ maxCompact E s) : H.IsAdapted (h * κ) γ := by
  have h_frame : H.frameAt (h * κ) γ = κ⁻¹.adeleMatrix * H.frameAt h γ := by
    rw [frameAt, frameAt, _root_.mul_inv_rev, G.adeleMatrix_mul, Matrix.mul_assoc]
  rw [IsAdapted, h_frame]
  exact (mem_maxCompact_iff_isOrthoIntegral_adeleMatrix.1 (inv_mem hκ)).mul h_adapted

/-! ### The centre of the radical -/

/-! ### The Iwasawa decomposition -/

omit [WeilData E] in
/-- The Iwasawa decomposition in one component `f : 𝔸 E →+* S` of the adeles, where `A` stands for
the form: `H.lCoord` maps to (k*)A for the image k of the isotropic frame `H.kAdelic` (hypothesis
`h_form`). Let `P` be a class of frames such that every left invertible frame is brought into `P`
by an invertible matrix that is block triangular for `wt`, and any two isotropic frames in `P`
differ by an element of `C`. Then for each isometry `u` of `A` there is `κ ∈ C` such that `u * κ`
acts on k by such a block triangular matrix. -/
lemma iwasawa_of_witt {wt : p → ℕ} {S : Type*} [CommRing S] [StarRing S] {A : Matrix n n S}
    {P : Matrix n p S → Prop} {C : Set (U A)} (f : 𝔸 E →+* S) (u : U A)
    (h_triangular : ∀ {X : Matrix n p S}, HasLeftInv X →
      ∃ b ∈ (parabolic wt : Subgroup (GL p S)), P (X * b.val))
    (h_witt : ∀ {X Y : Matrix n p S}, P X → P Y → Xᴴ * A * X = 0 → Yᴴ * A * Y = 0 →
      ∃ κ ∈ C, (κ : Matrix n n S) * X = Y)
    (h_form : H.lCoord.map f = (H.kAdelic.map f)ᴴ * A) :
    ∃ κ ∈ C, ∃ b ∈ (parabolic wt : Subgroup (GL p S)),
      ((u * κ : U A) : Matrix n n S) * H.kAdelic.map f = H.kAdelic.map f * b.val := by
  -- For g = 1 and g = u, bring the frame g⁻¹ k into the class `P` by a block triangular change of
  -- basis `b g`. Both new frames are isotropic, so some κ in `C` carries the first to the second.
  let k : Matrix n p S := H.kAdelic.map f
  have hk_iso : kᴴ * A * k = 0 := by simp [k, ← h_form, ← Matrix.map_mul]
  have h_inv (g : U A) : HasLeftInv (g⁻¹.val.val * k) :=
    ⟨H.kCoord.map f * g.val.val, by simp [k, ← Matrix.map_mul, Matrix.mul_assoc]⟩
  choose b hb h_class using fun g : U A ↦ h_triangular (h_inv g)
  have h_iso (g : U A) :
      (g⁻¹.val.val * k * (b g).val)ᴴ * A * (g⁻¹.val.val * k * (b g).val) = 0 := by
    rw [gram_mul, U.gram_invariant, hk_iso, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨κ, hκ, h_eq⟩ := h_witt (h_class 1) (h_class u) (h_iso 1) (h_iso u)
  have h_frames : κ.val.val * (k * (b 1).val) = u⁻¹.val.val * (k * (b u).val) := by
    simpa [Matrix.mul_assoc] using h_eq
  -- κ k b₁ = u⁻¹ k b_u gives u κ k = k b_u b₁⁻¹.
  refine ⟨κ, hκ, b u * (b 1)⁻¹, mul_mem (hb u) (inv_mem (hb 1)), ?_⟩
  calc (u * κ).val.val * k
      = u.val.val * (κ.val.val * (k * (b 1).val)) * (b 1)⁻¹.val := by simp [Matrix.mul_assoc]
    _ = k * (b u * (b 1)⁻¹).val := by simp [h_frames, Matrix.mul_assoc]

/-- Witt's theorem in K = U(diag s) ∩ U(n): two frames that are orthonormal and isotropic for
diag s differ by an element of K. -/
lemma exists_unitary_mul_eq_of_isotropic {s : n → ℤˣ} {A B : Matrix n p ℂ} (hA : Aᴴ * A = 1)
    (hB : Bᴴ * B = 1) (hA₀ : Aᴴ * (signMatrix s : Matrix n n ℂ) * A = 0)
    (hB₀ : Bᴴ * (signMatrix s : Matrix n n ℂ) * B = 0) :
    ∃ κ ∈ (maxCompactU s : Set (USign s)), (κ : Matrix n n ℂ) * A = B := by
  -- An isotropic subspace is the graph of an isometry between the coordinates of sign 1 and those
  -- of sign -1: the rows of either sign of such a frame have the Gram matrix ½.
  let rows (ε : ℤˣ) (X : Matrix n p ℂ) : Matrix {i : n // s i = ε} p ℂ := X.submatrix (↑) id
  have h_half (ε : ℤˣ) {X : Matrix n p ℂ} (hX : Xᴴ * X = 1) (hX₀ : Xᴴ * signMatrix s * X = 0) :
      (2 : ℂ) • (rows ε X)ᴴ * rows ε X = 1 := by
    have h_sum : (2 : ℂ) • (rows ε X)ᴴ * rows ε X =
        Xᴴ * X + (ε : ℂ) • (Xᴴ * signMatrix s * X) := by
      ext a b
      simp only [rows, signMatrix, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        conjTranspose_apply, submatrix_apply, id, diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      rw [← Finset.sum_subtype (Finset.univ.filter (s · = ε)) (by simp)
        fun i ↦ 2 * star (X i a) * X i b, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        rcases Int.units_eq_one_or (s i) with h | h <;> simp [h, two_mul, add_mul]
    rw [h_sum, hX, hX₀, smul_zero, add_zero]
  -- So for each sign a unitary matrix carries the rows of A to the rows of B.
  have h_witt (ε : ℤˣ) : ∃ g : U (1 : Matrix {i : n // s i = ε} {i : n // s i = ε} ℂ),
      g.val.val * rows ε A = rows ε B := by
    refine witt ⟨.I, by simp⟩ (by simp) isUnit_one ⟨_, h_half ε hA hA₀⟩ ⟨_, h_half ε hB hB₀⟩ ?_
    have h_two := (h_half ε hA hA₀).trans (h_half ε hB hB₀).symm
    simpa [Matrix.smul_mul, smul_right_inj (two_ne_zero' ℂ)] using h_two
  choose g hg using h_witt
  -- The two matrices are the diagonal blocks of κ.
  let σ : n ≃ Σ ε : ℤˣ, {i : n // s i = ε} := (Equiv.sigmaFiberEquiv s).symm
  let K : Matrix n n ℂ := (blockDiagonal' fun ε ↦ (g ε).val.val).submatrix σ σ
  have h_unitary : Kᴴ * K = 1 := by
    have h_block (ε : ℤˣ) : (g ε).val.valᴴ * (g ε).val.val = 1 := by simpa using mem_U.1 (g ε).prop
    simp [K, ← blockDiagonal'_mul, h_block, ← Pi.one_def]
  have h_comm : signMatrix s * K = K * signMatrix s := by
    ext i j
    by_cases h : s i = s j
    · simp [signMatrix, h, mul_comm]
    · simp [signMatrix, K, σ, blockDiagonal'_apply, h]
  have h_form : Kᴴ * signMatrix s * K = signMatrix s := by
    rw [Matrix.mul_assoc, h_comm, ← Matrix.mul_assoc, h_unitary, Matrix.one_mul]
  have h_mem : U.of IsHermitianInvolution.isUnit K h_form ∈ maxCompactU s := by
    simpa [maxCompactU, Subgroup.mem_subgroupOf, mem_U] using h_unitary
  refine ⟨_, h_mem, ?_⟩
  ext i j
  -- Row i of κ A is the row i of the block of sign s i.
  calc (K * A) i j
      = ∑ k : Σ ε : ℤˣ, {i : n // s i = ε},
          (blockDiagonal' fun ε ↦ (g ε).val.val) ⟨s i, i, rfl⟩ k * A k.2 j :=
        Fintype.sum_equiv σ _ _ fun _ ↦ rfl
    _ = ((g (s i)).val.val * rows (s i) A) ⟨i, rfl⟩ j := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single (s i)]
        · simp [Matrix.mul_apply, rows]
        · exact fun ε _ hε ↦ by simp [blockDiagonal'_apply_ne _ _ _ hε.symm]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
    _ = B i j := congrFun (congrFun (hg (s i)) ⟨i, rfl⟩) j

/-- For a Witt decomposition `H` of `W` with isotropic frame `k`, every `g` in the adelic unitary
group `G E s` of `W` has a right translate `g * κ`. Here `κ` lies in the maximal compact subgroup
K_∞K₀, and `g * κ` acts on `k` by some `b` in GL_p(𝔸) (`H.ActsOnFrame`: g κ k = k b). This `b` is
block triangular for the weights `wt : p → ℕ`. -/
lemma exists_mem_maxCompact_actsOnFrame (g : G E s) (wt : p → ℕ) :
    ∃ κ ∈ maxCompact E s, ∃ b : GL p (𝔸 E),
      b.val.BlockTriangular wt ∧ H.ActsOnFrame (g * κ) b.val := by
  -- Apply `iwasawa_of_witt` at each infinite place, with orthonormal frames (Gram–Schmidt), and
  -- at the finite places, with frames that are integral and left invertible over Ô (Witt's
  -- theorem over Ô is `witt_Ô`); then glue the components.
  have h_inf_exists (w : NumberField.InfinitePlace E) :
      ∃ κ ∈ (maxCompactU s : Set (USign s)), ∃ b ∈ (parabolic wt : Subgroup (GL p ℂ)),
        (g.fst w * κ).val.val * H.kAdelic.map (evalInf w) = H.kAdelic.map (evalInf w) * b.val := by
    have h_form : H.lCoord.map (evalInf w) = (H.kAdelic.map (evalInf w))ᴴ * signMatrix s := by
      simp [← ext_iff, lCoord, stdForm, signMatrix]
    exact H.iwasawa_of_witt (P := fun X ↦ Xᴴ * X = 1) (evalInf w) (g.fst w)
      (exists_orthonormal_mul wt) exists_unitary_mul_eq_of_isotropic h_form
  choose κ hκ b hb h_inf using h_inf_exists
  let fin : 𝔸 E →+* 𝔸f E := RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)
  obtain ⟨κ', hκ', b', hb', h_fin⟩ :
      ∃ κ' ∈ stdLevel E n, ∃ b' ∈ (parabolic wt : Subgroup (GL p (𝔸f E))),
        (g.snd * κ').val.val * H.kAdelic.map fin = H.kAdelic.map fin * b'.val := by
    have h_form : H.lCoord.map fin = (H.kAdelic.map fin)ᴴ * (1 : Matrix n n (𝔸f E)) := by
      simp [← ext_iff, fin, lCoord, stdForm]
    have h_witt {X Y : Matrix n p (𝔸f E)} (hX : IsPrimitiveMatrix (Ô E) X)
        (hY : IsPrimitiveMatrix (Ô E) Y) (hX₀ : Xᴴ * (1 : Matrix n n (𝔸f E)) * X = 0)
        (hY₀ : Yᴴ * (1 : Matrix n n (𝔸f E)) * Y = 0) : ∃ κ' ∈ stdLevel E n, κ'.val.val * X = Y :=
      witt_Ô hX hY (by simpa using hX₀.trans hY₀.symm)
    exact H.iwasawa_of_witt fin g.snd
      (fun hX ↦ isValuationPair_Ô.exists_isPrimitiveMatrix_mul hX wt) h_witt h_form
  have h_frame : H.ActsOnFrame (g * (κ, κ')) (mkAdelicGL (b, b')).val := by
    refine matrix_ext_𝔸 (fun w ↦ ?_) ?_
    · rw [Matrix.map_mul, Matrix.map_mul]
      exact h_inf w
    · rw [Matrix.map_mul, Matrix.map_mul]
      exact h_fin
  have h_triangular : (mkAdelicGL (b, b')).val.BlockTriangular wt := fun i j hij ↦
    Prod.ext (funext fun w ↦ hb w hij) (hb' hij)
  exact ⟨(κ, κ'), ⟨fun w _ ↦ hκ w, hκ'⟩, mkAdelicGL (b, b'), h_triangular, h_frame⟩

end New.Space.Splitting

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cyclotomic.OddSha
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.OddPart end GRHReadable.New.OddPart
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Detecting unramified cocycles and a uniform bound for a model of the odd part of Ш

Let E be a number field inside ℚ(μ_N) and let l be a prime. Polynomially many elements of the
absolute Galois group of E detect the locally constant cocycles of a Tate twist that take values in
O / lⁿ and are unramified outside l. For a CM field E inside ℚ(μ_N), this gives one integer X of
explicit size whose valuation bounds the length of a module of odd cocycles at every prime l.

## Overview of this theory

For a CM field `E` inside `ℚ(μ_N)`, and `O` the integers of a finite extension of `ℚ_ℓ` with enough
roots of unity for the characters mod `N`, `New.Selmer.shaOdd` is a module of cocycles of `Gal(Ω/E)`
with values in `O/ℓⁿ(-e)`, modelled on the odd part of `Ш¹(E, O/ℓⁿ(-e))`; no comparison with `Ш¹` is
proved. For `e = 0` it consists of the everywhere unramified homomorphisms. Here `ℓ` is a prime and
`e, n ≥ 0`.

* `New.exists_length_shaOdd_le`: for each `t ≥ 0` there is an integer `X`, depending on `E`, `N` and
  `t`, with `0 < X ≤ 2^(4T²⁷) h_E`. Here `T = N + t + 3` and `h_E` is the class number of `E`. The
  length of `New.Selmer.shaOdd` over `O` is at most `v_O(X)` for all `ℓ`, `O`, `n` and all `e < t`.

No equality of characteristic ideals (the main conjecture of Mazur and Wiles) is proved.

Proof outline: 1. `Voronoi`: `New.OddPart.exists_isStickelbergerBound` gives, for `e ≥ 1`, an
integer `0 < X ≤ 2^((N+e+3)⁶)` satisfying `New.OddPart.IsStickelbergerBound N e X`. This is a
bounded divisibility of twisted Stickelberger sums.

2. `Stickelberger`: `New.OddPart.exists_isJacobiFamily` fixes a prime `p`, a place `B` above `p` and
   any `c ∈ ℕ`. It builds a map `J` from `ℚ/ℤ` to units, a variant of Jacobi sums. For `p ≡ 1 mod M`
   and `Mx = 0`, `J(x)` is a unit at places not above `p`. It has absolute value one in every
   complex embedding. Its order at `B` is `New.OddPart.floorDiff c x`. It also satisfies Galois and
   product relations.
3. `Kolyvagin.DerivativeCocycles`: `New.OddPart.exists_isKolyvaginSystem` builds
   `cyc^(e+1)ψ`-cocycles `κ_S : G_ℚ → O/ℓⁿ`. Here `cyc` is the `ℓ`-adic cyclotomic character and `ψ`
   a Dirichlet character mod `N`. The sets `S` range over subsets of a finite set `P` of primes
   `≡ 1 mod cNℓⁿ`, and `p ≡ 1 mod Nℓⁿ∏P`. For `q ∈ P ∖ S` and a place `A` above `q`, the value of
   `κ_S` at a Frobenius at `A` is a value of `κ_{S∪{q}}` on inertia at `A`.
4. `Kolyvagin.ReciprocityComponentBounds`: take `e ≥ 1` and `cycᵉψ` odd. Then `4X²` kills
   `New.OddPart.component`, a set of cocycles `G_ℚ → O/ℓ^ν` attached to `cycᵉψ`
   (`New.OddPart.nsmul_component_eq_zero`, an analogue of Stickelberger's theorem). If moreover
   `ℓ > N + e + 3`, there are `v_ℓ(X) + 1` elements of `G_ℚ` with the following property: a cocycle
   in the component vanishing at all of them is zero
   (`New.OddPart.exists_detecting_points_component`).
5. `OddSha`: for `e > 0`, the group is split by characters `ψ`, and step 4 gives an integer killing
   `New.Selmer.shaOdd`. A bounded number of suitable elements of `G_E` suffice to test whether a
   cocycle is zero. For small `ℓ` this uses ray classes, and for large `ℓ` it uses step 4. Together
   these bound the length. For `e = 0`, the class number `h_E` serves.

## Main definitions and results

* `New.OddPart.exists_detecting_points_cocycles`: the detecting set and the bound on its size.
* `New.OddPart.nsmul_shaOdd_eq_zero_of_isStickelbergerBound`: an integer that kills
  `New.Selmer.shaOdd` for e ≠ 0, at every prime l.
* `New.OddPart.length_shaOdd_le_of_le_sq`, `New.OddPart.length_shaOdd_le_of_sq_lt`: the bounds on
  the length for small and for large primes l.

Notions from other files:
* `Ω`: the fixed algebraic closure of ℚ; `Gal(Ω/E)` is its group of automorphisms
  over `E`, the absolute Galois group of `E`.
* `New.Selmer.tateTwist`: the rank-one representation O(−e), the character cyc^{−e} with values in
  O, as 1 × 1 matrices.
* `New.conjGal`: the endomorphism g ↦ c g c of Gal(Ω / E), where c is `New.cmConj`, the complex
  conjugation fixed in Gal(Ω / ℚ); a cocycle z is odd if z (c g c) = -z g.

## Relation to the literature

For large `l` a bound of this kind follows from the Iwasawa main conjecture of Mazur and Wiles; only
an upper bound for the length at finite level, by an integer of explicit size, is proved here. One
non-zero integer serves at all primes, 2 included; small primes are handled by a crude count of
generators of the ray class group. Source: B. Mazur, A. Wiles, Class fields of abelian extensions of
Q, Invent. Math. 76 (1984); C. Greither, Ann. Inst. Fourier 42 (1992), Thm 3.2.
-/

/-! ## Few Galois elements detecting unramified cocycles -/

/-!
## A uniform explicit bound on a model of the odd part of Ш for CM subfields of ℚ(μ_N)

For e = 0 the class number serves. For e > 0 a cocycle is split into components over ℚ by characters
mod N. The odd components are killed by an integer of Stickelberger type, and few points detect the
cocycle.

Conventions: `New.Selmer.shaOdd` is the module of locally constant cocycles that are unramified
outside l, vanish on `New.Selmer.shaLocalSet` above l and, for e ≠ 0, are odd.
`New.cyclotomicPowDirichlet l e ψ` is the character cyc ^ e · ψ of Gal(Ω / ℚ).
`New.OddPart.component` is the module of cocycles for its inverse with the matching local
conditions.
-/

section OddShaBound

open _root_.Module _root_.IsDiscreteValuationRing _root_.GRHReadable.New _root_.GRHReadable.New.OddPart _root_.GRHReadable.New.Selmer _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.DirichletCharacter _root_.NeZero _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.MulAut _root_.NumberField _root_.Pointwise _root_.GRHReadable.Function _root_.Function

/-- The last step of splitting by characters. Let `x` be odd: `x (conjGal g) = -x g`, where
`conjGal g = c g c` for the complex conjugation `c`. Let finitely many maps `z ψ` satisfy
`∑ ψ, z ψ (ι h) = φ(N) x (conjGal h) - φ(N) x h` for all `h`, `z ψ (ι (conjGal g)) = z ψ (ι g)`, and
`conjGal (conjGal g) = g`. Then `4 φ(N)` kills `x`. -/
lemma four_mul_totient_smul_eq_zero_of_sum_eq {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E Ω] {N l n : ℕ} {O : Type} [CommRing O]
    {x : Gal(Ω/E) → Unit → QuotSpan (l ^ n : O)} (hx_odd : ∀ g : Gal(Ω/E), x (conjGal g) = -x g)
    {ι : Gal(Ω/E) → Gal(Ω/ℚ)} {Ψ : Type} [Fintype Ψ] {z : Ψ → Gal(Ω/ℚ) → QuotSpan (l ^ n : O)}
    (h_sum : ∀ h : Gal(Ω/E), ∑ ψ : Ψ, z ψ (ι h) =
      ((φ N : ℕ) : QuotSpan (l ^ n : O)) * x (conjGal h) () -
        ((φ N : ℕ) : QuotSpan (l ^ n : O)) * x h ())
    (h_even : ∀ (ψ : Ψ) (g : Gal(Ω/E)), z ψ (ι (conjGal g)) = z ψ (ι g))
    (h_conj_conj : ∀ g : Gal(Ω/E), conjGal (conjGal g) = g) :
    (4 * φ N) • x = 0 := by
  ext g u
  -- Compare `g` with `c = conjGal g`: `φ(N) (x c - x g) = φ(N) (x g - x c)`, and `x c = -x g`.
  have hx_sum : x g () + x (conjGal g) () = 0 := by rw [hx_odd g, Pi.neg_apply, add_neg_cancel]
  have h_even_sum : ∑ ψ : Ψ, z ψ (ι (conjGal g)) = ∑ ψ : Ψ, z ψ (ι g) :=
    Fintype.sum_congr _ _ fun ψ ↦ h_even ψ g
  rw [h_sum, h_sum, h_conj_conj] at h_even_sum
  change (4 * φ N) • x g () = 0
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  linear_combination h_even_sum + 2 * ((φ N : ℕ) : QuotSpan (l ^ n : O)) * hx_sum

/-- Let `x` on `Gal(Ω/E)` vanish on the inertia groups at places of `E` prime to `l` and on
`shaLocalSet l E e`, where `e ≠ 0`. Let `g` lie in an inertia group at a place prime to `l`, or in
`shaLocalSet l ℚ 1` (a decomposition group above `l`, with trivial cyclotomic character). Then `x`
vanishes at each `w` whose image in `Gal(Ω/ℚ)` is the conjugate `u g u⁻¹`. -/
lemma apply_eq_zero_of_toAlgAut_eq_conj {E : Type} [Field E] [NumberField E] [IsCMField E]
    [Algebra E Ω] {l e : ℕ} [ThePrime l] (he : e ≠ 0) {V : Type} [Zero V] {x : Gal(Ω/E) → V}
    (h_above : ∀ g ∈ shaLocalSet l E e, x g = 0)
    (h_unram : ∀ g ∈ inertiaAbove (placesDividing E l)ᶜ, x g = 0) {g : Gal(Ω/ℚ)}
    (h_local : g ∈ inertiaAbove (placesDividing ℚ l)ᶜ ∪ shaLocalSet l ℚ 1) (u : Gal(Ω/ℚ))
    {w : Gal(Ω/E)} (hw : MulSemiringAction.toAlgAut Gal(Ω/E) ℚ Ω w = conj u g) :
    x w = 0 := by
  obtain ⟨v₀, hv₀, A, hA, h_ine⟩ | ⟨A, h_val, h_dec, h_one⟩ := h_local
  -- Inertia away from `l`: `x` is unramified at the place `v` of `E` under `u • A`.
  · obtain ⟨v, hv, h_under⟩ : ∃ v : FinPlace E, IsPlaceOver (u • A) v ∧ v.below ℚ = v₀ :=
      (hA.smul u).exists_above
    have hv_compl : v ∈ (placesDividing E l)ᶜ := by simpa [← h_under, placesDividing] using hv₀
    -- The image `conj u g` of `w` lies in the inertia group at `u • A`.
    have h_mem : MulSemiringAction.toAlgAut Gal(Ω/E) ℚ Ω w ∈ inertiaGroup Gal(Ω/ℚ) (u • A) := by
      rw [hw]
      exact h_ine.conj u
    exact h_unram _ ⟨v, hv_compl, _, hv, h_mem⟩
  -- Decomposition group above `l` with trivial cyclotomic character: `w` lies in `shaLocalSet`.
  · have h_cyc_one : cyclotomicChar Ω l w = 1 := by
      change cyclotomicChar Ω l (MulSemiringAction.toAlgAut Gal(Ω/E) ℚ Ω w) = 1
      simp [hw, h_one]
    have h_val_lt : (u • A).valuation l < 1 := by
      simpa using (smul_apply_smul_lt_one_iff u).mpr h_val
    have h_mem : MulSemiringAction.toAlgAut Gal(Ω/E) ℚ Ω w ∈ decompGroup Gal(Ω/ℚ) (u • A) := by
      rw [hw]
      exact conj_mem_decompGroup_smul h_dec
    refine h_above w ⟨u • A, h_val_lt, ?_⟩
    rw [ite_eq_right he]
    exact ⟨h_mem, h_cyc_one⟩

end OddShaBound
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Haar measures on the Bessel unipotent groups 𝖴⁰ ⊆ 𝖴 and σ-finiteness on G₁

Let `𝔰` be a shape and let 𝖴⁰ ⊆ 𝖴 be the Bessel unipotent subgroups (`New.Shape.Form.besselU0`,
`New.Shape.Form.besselU`) of the unitary group `𝔰.G₁`, which is `(𝔰.middleGram 1).G` (so 𝖴⁰ is
`(𝔰.middleGram 1).besselU0`). The elements of 𝖴 are block upper unitriangular for the levels of the
basis indices, and 𝖴⁰ also fixes the frame e_0, …, e_{ϱ-1}, z. The measures `New.Shape.besselHaar₀`
on 𝖴⁰ and `New.Shape.besselHaar` on 𝖴 are images of Lebesgue measure under explicit
parametrisations.

## Main definitions and results

* `New.RealPlace.injective_freeEntries_besselU0`, `New.RealPlace.injective_freeEntries_besselU`: the
  free entries (`New.RealPlace.freeEntries`: the entries at the free positions in the rows e_a, plus
  the imaginary parts at (e_a, e*_a)) are injective on 𝖴⁰ and on 𝖴.
* `New.RealPlace.measurePreserving_freeEntries_besselHaar₀`,
  `New.RealPlace.measurePreserving_freeEntries_besselHaar`: the free entries carry these measures to
  Lebesgue measure.
* `New.RealPlace.isUnimodularHaar_besselHaar₀`: `New.Shape.besselHaar₀` is a two-sided Haar measure
  (`New.RealPlace.IsUnimodularHaar`). An instance gives the same for `New.Shape.besselHaar`.
* `New.RealPlace.eichlerVectors`, `New.RealPlace.eichlerScalars`: the matrices ω and μ that describe
  an element of 𝖴⁰ as an Eichler map with matrix entries (`New.RealPlace.eichlerMatrix`).
* `New.RealPlace.homogeneousBall`: the balls ‖ω‖ ≤ ρ, ‖μ‖ ≤ ρ² in 𝖴⁰. Radii add under multiplication
  (`New.RealPlace.mul_mem_homogeneousBall`), and the volume is proportional to a power of the radius
  (`New.RealPlace.besselHaar₀_homogeneousBall`).
* `New.RealPlace.exists_tube`: there is a compact set whose slices along 𝖴⁰ have controlled measure
  (`New.RealPlace.IsTube`).

Notions from other files:
* `New.Shape.G₁`: The unitary group of the complex hermitian form made of ϱ hyperbolic planes, the
  standard positive form on κ, and one vector z with h(z, z) = −1.
* `New.Shape.BesselIndex`: The index set of the basis e_a; x_i (i in κ), z; e*_a, where a runs over
  `Fin ϱ`. The level is a at e_a, ϱ on the middle block and 2ϱ − a at e*_a (a counted from 0).

## Relation to the literature

No Bessel model is constructed here. This file gives coordinates and Lebesgue–Haar measure on the
unipotent radical and on its subgroup fixing the frame, balls and tubes for the latter, and the
σ-finiteness of Haar measures on the ambient unitary group. Source for the setting: H. Xue, Bessel
models for real unitary groups: the tempered case, Duke Math. J. 172 (2023) 995-1031; R.
Beuzart-Plessis, Astérisque 418 (2020).
-/

/-!
## Unimodular Haar measures on 𝖴 and 𝖴⁰, dilations and tubes

Right translations act on the free entries by volume preserving maps
(`New.RealPlace.exists_measurePreserving_freeEntries`), which gives right invariance. Conjugations
by the Bessel subgroup keep Haar measure (`New.RealPlace.measurePreserving_conj_bessel`) because
dilations (`New.RealPlace.exists_dilation`) conjugate each element of 𝖴 into one fixed ball.
`New.RealPlace.IsUnimodularHaar.of_freeEntries` combines the two for a subgroup of 𝖴 cut out by
prescribing entries.
-/

section UnipotentMeasure

namespace New.RealPlace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.GRHReadable.New.BesselIndex _root_.Matrix.Norms.L2Operator _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Fintype _root_.Complex _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Floors.FloorGroups _root_.Fin _root_.Matrix.Fin

variable {𝔰 : Shape}

/-! ### The dilation and conjugation invariance -/

/-! ### Lebesgue measure in the free entries is a two-sided Haar measure -/

open scoped _root_.Classical in
/-- The free-entry coordinates (`New.RealPlace.freeEntries` at `New.RealPlace.IsFreeEntry₀`: the
entries in row e_a and column x_i or e*_b with b > a, together with the imaginary parts at (e_a,
e*_a)) carry `New.Shape.besselHaar₀`, the image of Lebesgue measure under
`New.RealPlace.unipotentOf`, to Lebesgue measure. -/
theorem measurePreserving_freeEntries_besselHaar₀ :
    MeasurePreserving (fun u : (𝔰.middleGram (1 : ℂ)).besselU0 ↦
      freeEntries IsFreeEntry₀ (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) 𝔰.besselHaar₀ := by
  obtain ⟨E, c, hE, hc_cont, h_coord⟩ := exists_freeEntries_unipotentOf_eq_shear (𝔰 := 𝔰)
  -- The shear translates each fibre of the first projection, so it preserves volume.
  have h_shear : MeasurePreserving fun q : 𝔰.UnipotentParams ↦ (q.1, q.2 + c q.1) :=
    .skew_product (.id _) (g := fun a b ↦ b + c a) (Continuous.measurable (by fun_prop))
      (.of_forall fun a ↦ map_add_right_eq_self _ _)
  have h_param : MeasurePreserving fun q : 𝔰.UnipotentParams ↦
      freeEntries IsFreeEntry₀ (unipotentOf q).val.val :=
    (hE.comp h_shear).congr (by fun_prop) (.of_forall fun q ↦ (h_coord q).symm)
  exact .map_of_comp h_param (by fun_prop) (by fun_prop)

/-- `New.Shape.besselHaar₀` is a two-sided Haar measure on 𝖴⁰ with a cutoff for the action on G₁,
in the sense of `New.RealPlace.IsUnimodularHaar`. -/
instance isUnimodularHaar_besselHaar₀ : IsUnimodularHaar 𝔰.besselHaar₀ :=
  .of_freeEntries mem_besselU0_iff_apply isFreeEntry₀_iff_level besselS_le_normalizer_besselU0
    inf_le_left injective_freeEntries_besselU0 measurePreserving_freeEntries_besselHaar₀

open scoped _root_.Classical in
/-- Let 𝖴 be the Bessel unipotent group of G₁ (`New.Shape.Form.besselU` for
`New.Shape.middleGram 1`). Its elements are the isometries of the hermitian form made of ϱ
hyperbolic planes (basis e_a, e*_a), the standard positive form on κ and a vector z with
h(z, z) = −1, that are block upper unitriangular in the basis e_0, …, e_{ϱ-1}, x_i, z,
e*_{ϱ-1}, …, e*_0. The free-entry coordinates (`New.RealPlace.freeEntries` at
`New.RealPlace.IsFreeEntry`) carry `New.Shape.besselHaar` on 𝖴 to Lebesgue measure. These
coordinates are the complex entries in row e_a and column e_b or e*_b with b > a, or any middle
column x_i or z, together with the imaginary parts of the entries at (e_a, e*_a). -/
theorem measurePreserving_freeEntries_besselHaar :
    MeasurePreserving (fun u : (𝔰.middleGram (1 : ℂ)).besselU ↦
      freeEntries IsFreeEntry (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) 𝔰.besselHaar := by
  -- `besselHaar` is the image of a product measure under `(x, u) ↦ u * liftUnitriangular x`.
  -- `regroup` sends the free entries of a matrix to its frame entries above the diagonal and its
  -- free entries for 𝖴⁰, and preserves volume.
  obtain ⟨regroup, h_regroup, h_apply⟩ := exists_measurableEquiv_freeEntries_eq_prod (𝔰 := 𝔰)
  let coord (x : UpperEntries 𝔰.n) (u : (𝔰.middleGram 1).besselU0) :=
    freeEntries IsFreeEntry₀ (u.val * liftUnitriangular x).val.val
  have h_fibre (x : UpperEntries 𝔰.n) : 𝔰.besselHaar₀.map (coord x) = volume := by
    -- In the coordinates of 𝖴⁰, right translation by `liftUnitriangular x` is a volume preserving
    -- `T`.
    obtain ⟨T, hT, hT_act⟩ := exists_measurePreserving_freeEntries mem_besselU0_iff_apply
      isFreeEntry₀_iff_level (liftUnitriangular_mem_besselU x)
    exact ((hT.comp measurePreserving_freeEntries_besselHaar₀).congr (by fun_prop)
      (.of_forall fun u ↦ (hT_act u u.property).symm)).map_eq
  have h_skew : MeasurePreserving (fun q ↦ (q.1, coord q.1 q.2)) (volume.prod 𝔰.besselHaar₀) :=
    .skew_product (.id _) (by fun_prop) (.of_forall h_fibre)
  let entries (q : UpperEntries 𝔰.n × (𝔰.middleGram 1).besselU0) :=
    freeEntries IsFreeEntry (q.2.val * liftUnitriangular q.1).val.val
  have h_eq (q) : (q.1, coord q.1 q.2) = regroup (entries q) := by
    rw [h_apply]
    refine Prod.ext (funext fun y ↦ ?_) rfl
    -- The frame block of `u * liftUnitriangular x` is that of `liftUnitriangular x`, whose entries
    -- above the diagonal are `x`.
    change q.1 y = frameMatrix (q.2.val * liftUnitriangular q.1) y.val.1 y.val.2
    rw [frameMatrix_mul (liftUnitriangular_mem_besselU q.1)]
    simp [mem_besselU0_iff.1, unitriangularMatrix, y.2]
  have h_entries : MeasurePreserving entries (volume.prod 𝔰.besselHaar₀) :=
    h_regroup.comp_left_iff.1 (h_skew.congr (by fun_prop) (.of_forall h_eq))
  exact .map_of_comp h_entries (by fun_prop) (by fun_prop)

/-- `New.Shape.besselHaar` is a two-sided Haar measure on 𝖴 with a cutoff for the action on G₁, in
the sense of `New.RealPlace.IsUnimodularHaar`. -/
instance instIsUnimodularHaarBesselHaar : IsUnimodularHaar 𝔰.besselHaar :=
  .of_freeEntries mem_besselU isFreeEntry_iff_level besselS_le_normalizer_besselU le_rfl
    injective_freeEntries_besselU measurePreserving_freeEntries_besselHaar

/-!
### Balls in 𝖴⁰ and tubes along 𝖴⁰

Write e, x, e* for the rows of basis vectors (e_a), (x_i), (e*_a); there are ϱ = n − 1 vectors e_a
and k = |κ| vectors x_i. An element of 𝖴⁰ acts like an Eichler map with matrix entries: it is given
by a k×ϱ matrix ω and a ϱ×ϱ matrix μ with μ + μᴴ = ωᴴ ω. The inverse of (ω, μ) is (−ω, μᴴ), so the
balls are symmetric.
-/

end New.RealPlace

end UnipotentMeasure

/-! ## σ-finiteness of Haar measures on G₁ -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.SphereFibres
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The spheres of ℂ^κ as fibres of the standard form

* `New.Floors.exists_isDisintegration_le_sphereDensity`: in rank at least two, the volume of ℂ^κ
  disintegrates along y ↦ y* y into a measurable family of measures on the spheres, whose mass on a
  box is bounded.

Notions from other files:
* `New.Floors.Place.IsDisintegration`: a family of measures, indexed by the skew scalars, whose
  integrals of compactly supported continuous functions are finite and continuous in the index and
  which integrates over the index to a given measure, the index recording the value of a form.
* `New.Floors.lintegral_eq_polar`: polar coordinates on ℂ^κ by the unitary group. The squared norm
  r has density `sphereDensity k r / 2`, where `sphereDensity k r` = 2 π^k r^(k-1) / (k-1)!.

## Relation to the literature
Elementary: polar coordinates.
-/

namespace New.Floors

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ProbabilityTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Real _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.RealPlace

/-- Let κ have k ≥ 2 elements. Over the complex place the volume of ℂ^κ disintegrates along the
standard form y ↦ y* y into an s-finite kernel l from the skew (purely imaginary) numbers β to ℂ^κ:
the integral of f (y* y, y) over the volume is the iterated integral of f (-2 i β, y) against l β
and then β, and for continuous compactly supported g ≥ 0 the integral of g against l β is finite
and continuous in β. Moreover the mass that l β gives to the vectors with entries of modulus at
most R is at most `sphereDensity k (k R²)`, where `sphereDensity k r` = 2 π^k r^(k-1) / (k-1)!. -/
theorem exists_isDisintegration_le_sphereDensity {κ : Type} [Fintype κ] [DecidableEq κ]
    (hκ : 1 < card κ) :
    ∃ l : Kernel (skewAdjoint ℂ) (κ → ℂ), IsSFiniteKernel l ∧
      complexPlace.IsDisintegration volume (1 : Matrix κ κ ℂ) l ∧
      ∀ (β : skewAdjoint ℂ) (R : ℝ), l β {y : κ → ℂ | ∀ i : κ, ‖y i‖ ≤ R} ≤
        ENNReal.ofReal (sphereDensity (card κ) (card κ * R ^ 2)) := by
  -- For `β = t i` the sphere of squared radius `r = 2 t ≥ 0` is the orbit of `√r` times a basis
  -- vector. It gets the invariant measure of mass `sphereDensity (card κ) r`, the mass being zero
  -- for `r < 0`, and by polar coordinates these measures integrate to the volume.
  have h_card_pos : 0 < card κ := by lia
  obtain ⟨i₀⟩ : Nonempty κ := card_pos_iff.1 h_card_pos
  let point (r : ℝ) (h : U (1 : Matrix κ κ ℂ)) : κ → ℂ := h.val.val *ᵥ √r • Pi.single i₀ 1
  let mass (r : ℝ) : ENNReal := .ofReal (sphereDensity (card κ) r⁺)
  have h_form {r : ℝ} (hr : 0 ≤ r) (h : U (1 : Matrix κ κ ℂ)) :
      star (point r h) ⬝ᵥ (1 : Matrix κ κ ℂ) *ᵥ point r h = r := by
    rw [U.form_mulVec_mulVec]
    simp [star_trivial √r, ← Complex.ofReal_mul, mul_self_sqrt hr]
  have h_zero {r : ℝ} (hr : r ≤ 0) : mass r = 0 := by
    simp [mass, sphereDensity, posPart_eq_zero.2 hr, Nat.sub_ne_zero_of_lt hκ]
  obtain ⟨l, _, hl⟩ : ∃ l : Kernel (skewAdjoint ℂ) (κ → ℂ), IsSFiniteKernel l ∧
      ∀ β : skewAdjoint ℂ, l β = volume.map (point (2 * β.val.im)) :=
    exists_kernel_eq_map volume
      (K := fun p : skewAdjoint ℂ × U 1 ↦ point (2 * p.1.val.im) p.2) (by fun_prop)
  have h_lintegral (β : skewAdjoint ℂ) {F : (κ → ℂ) → ENNReal} (hF : Measurable F) :
      ∫⁻ x : κ → ℂ, F x ∂l.withDensity (fun β _ ↦ mass (2 * β.val.im)) β =
        mass (2 * β.val.im) * ∫⁻ h : U (1 : Matrix κ κ ℂ), F (point (2 * β.val.im) h) := by
    rw [Kernel.withDensity_apply _ (by fun_prop), withDensity_const, hl, lintegral_smul_measure,
      lintegral_map hF (by fun_prop), smul_eq_mul]
  refine ⟨l.withDensity fun β _ ↦ mass (2 * β.val.im),
    Kernel.IsSFiniteKernel.withDensity l fun _ _ ↦ ENNReal.ofReal_ne_top,
    ⟨fun {g} hg _ ↦ ?_, fun f hf ↦ ?_⟩, fun β R ↦ ?_⟩
  · -- the integrands are continuous on the compact unitary group
    let integrand (β : skewAdjoint ℂ) (h : U (1 : Matrix κ κ ℂ)) : NNReal :=
      (sphereDensity (card κ) (2 * β.val.im)⁺).toNNReal * g (point (2 * β.val.im) h)
    have h_integral (β : skewAdjoint ℂ) :
        ∫⁻ x : κ → ℂ, g x ∂l.withDensity (fun β _ ↦ mass (2 * β.val.im)) β =
          ∫⁻ h : U (1 : Matrix κ κ ℂ), integrand β h := by
      rw [h_lintegral β (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
      rfl
    simp only [h_integral]
    exact continuous_lintegral_and_lt_top isCompact_univ (F := integrand) (by fun_prop)
      fun β h _ ↦ mem_univ h
  · -- polar coordinates, then the substitution `r = 2 t`
    simp (disch := fun_prop) only [h_lintegral]
    rw [lintegral_eq_polar i₀ (by fun_prop), ← lintegral_indicator measurableSet_Ioi,
      lintegral_eq_lintegral_two_mul (.indicator (by fun_prop) measurableSet_Ioi),
      complexPlace_skewMeasure, lintegral_map (by fun_prop) (by fun_prop)]
    refine lintegral_congr fun t ↦ ?_
    have h_im : ((t : ℂ) * Complex.I).im = t := by simp
    obtain ht | ht := le_or_gt (2 * t) 0
    · rw [indicator_of_notMem (notMem_Ioi.2 ht), h_im, h_zero ht, mul_zero, zero_mul]
    · have h_level : complexPlace.skewUnit⁻¹.val * (t * Complex.I) = (2 * t : ℝ) := by
        simp [field]
      have h_point (h : U (1 : Matrix κ κ ℂ)) :
          f (star (point (2 * t) h) ⬝ᵥ (1 : Matrix κ κ ℂ) *ᵥ point (2 * t) h, point (2 * t) h) =
            f (((2 * t : ℝ) : ℂ), point (2 * t) h) := by
        rw [h_form ht.le h]
      rw [indicator_of_mem (mem_Ioi.2 ht), ← mul_assoc, h_level, ENNReal.ofReal_div_of_pos two_pos,
        ENNReal.ofReal_ofNat, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
      simp only [h_im, mass, posPart_eq_self.2 ht.le]
      rw [← lintegral_congr h_point]
  · -- if the box meets the sphere of squared radius `2 * β.val.im`, that is at most `card κ * R²`
    rw [Kernel.withDensity_apply _ (by fun_prop), withDensity_const, hl, Measure.smul_apply,
      smul_eq_mul, Measure.map_apply (by fun_prop) (by measurability)]
    obtain h_empty | ⟨h, hh⟩ :=
      (point (2 * β.val.im) ⁻¹' {y : κ → ℂ | ∀ i : κ, ‖y i‖ ≤ R}).eq_empty_or_nonempty
    · simp [h_empty]
    obtain hr | hr := le_total (2 * β.val.im) 0
    · simp [h_zero hr]
    have h_le : 2 * β.val.im ≤ card κ * R ^ 2 := by
      have h_norm : star (point (2 * β.val.im) h) ⬝ᵥ point (2 * β.val.im) h =
          (2 * β.val.im : ℝ) := by
        rw [← h_form hr h, one_mulVec]
      simpa [h_norm] using re_star_dotProduct_self_le hh
    grw [prob_le_one, mul_one]
    simp only [mass, sphereDensity, posPart_eq_self.2 hr]
    gcongr

end New.Floors
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.dsCoeff_one _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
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

/-! ## Triangular factors -/

namespace New.DiscreteSeries

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {h : ℕ}

/-- Let `l = 2λ` be a parameter of gap `h` (in particular with distinct entries), and let `b'` and
`b` be block diagonal and invertible, with `b'` lower and `b` upper triangular in the order of
decreasing `l`. Let `c = l.splitCoeff` be Flensted-Jensen's integral at `(a, a⁻¹ g)` for a block
diagonal `a` with `a⁻¹ g` accretive, on the open set `New.splittable ε` of the products `p z qᴴ`
with `p`, `q` invertible and block diagonal and `z` accretive (`z + zᴴ > 0`). Then for `g` in this
set, `c (b' g b) = b' ^ Λ b ^ Λ c g`, where `b ^ Λ = ∏ i, b i i ^ Λ i` and `Λ = l.lowestKType` is
the highest weight of the lowest `K`-type. -/
theorem splitCoeff_triangular_mul_mul_triangular {l : HCParam ε} (hl : l.HasGap h)
    {b' g b : Matrix n n ℂ} (hb'_mem : b' ∈ blockDiagAlg ε) (hb' : IsBorelMatrix l b')
    (hb_mem : b ∈ blockDiagAlg ε) (hb : IsBorelMatrix (-l) b) (hg : g ∈ splittable ε) :
    l.splitCoeff (b' * g * b) =
      diagChar l.lowestKType b' * diagChar l.lowestKType b * l.splitCoeff g := by
  -- Replace `p`, `q` by `b' p`, `bᴴ q` in the integral; both factors come out of the minors.
  obtain ⟨p, hp, q, hq, z, hp_det, hq_det, hz, rfl⟩ := mem_splittable_iff.1 hg
  have hb_adj_mem : bᴴ ∈ blockDiagAlg ε := conjTranspose_mem_blockDiagAlg hb_mem
  have hb_adj : IsBorelMatrix l bᴴ := isBorelMatrix_conjTranspose hb
  have h_minors {a x : Matrix n n ℂ} (ha_mem : a ∈ blockDiagAlg ε) (ha : IsBorelMatrix l a)
      (hx : x.det ≠ 0) (k : maxCompactU ε) : weightMinors l.lowestKType (a * x * k) =
        diagChar l.lowestKType a * weightMinors l.lowestKType (x * k) := by
    rw [mul_assoc]
    exact hl.isKDominant_lowestKType.weightMinors_oppBorel_mul hl.neg.injective
      (by simp [hx, GeneralLinearGroup.det_ne_zero]) ha_mem (by rwa [neg_neg])
  have h_char : conj (diagChar l.lowestKType bᴴ) = diagChar l.lowestKType b := by simp [diagChar]
  have h_split : b' * (p * z * qᴴ) * b = b' * p * z * (bᴴ * q)ᴴ := by simp [mul_assoc]
  have hb'p : (b' * p).det ≠ 0 := by simp [hb'.right, hp_det]
  have hbq : (bᴴ * q).det ≠ 0 := by simp [hb.right, hq_det]
  rw [h_split, splitCoeff_mul_mul_conjTranspose hl hp hq hp_det hq_det hz,
    splitCoeff_mul_mul_conjTranspose hl (mul_mem hb'_mem hp) (mul_mem hb_adj_mem hq) hb'p hbq hz,
    ← mul_div_assoc, ← integral_const_mul]
  -- Both sides now have the same denominator, and the integrands agree at each `k`.
  congr 1
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  simp only [h_minors hb'_mem hb' hp_det, h_minors hb_adj_mem hb_adj hq_det, map_mul, h_char]
  ring

/-- Let `l = 2λ` be a parameter of gap `h` (in particular with distinct entries), and
let `b'` and `b` be block diagonal and invertible, `b'` lower and `b` upper triangular in the order
of decreasing `l`. If `y` and `b' y b` are accretive (positive definite Hermitian part), then
Flensted-Jensen's coefficient `c = l.flenstedJensen 1` satisfies `c (b' y b) = b' ^ Λ b ^ Λ c y`,
where `b ^ Λ = ∏ i, b i i ^ Λ i` for the highest weight `Λ` of the lowest `K`-type. -/
theorem flenstedJensen_triangular_mul_mul_triangular {l : HCParam ε} (hl : l.HasGap h)
    {b' y b : Matrix n n ℂ} (hb'_mem : b' ∈ blockDiagAlg ε) (hb' : IsBorelMatrix l b')
    (hb_mem : b ∈ blockDiagAlg ε) (hb : IsBorelMatrix (-l) b) (hy : y.IsAccretive)
    (hb'yb : (b' * y * b).IsAccretive) :
    l.flenstedJensen 1 (b' * y * b) =
      diagChar l.lowestKType b' * diagChar l.lowestKType b * l.flenstedJensen 1 y := by
  -- At an accretive matrix the left factor `1` is admissible.
  have h_value {x : Matrix n n ℂ} (hx : x.IsAccretive) : l.flenstedJensen 1 x = l.splitCoeff x := by
    simpa using (splitCoeff_eq_flenstedJensen hl (one_mem _) (by simpa using hx)).symm
  rw [h_value hy, h_value hb'yb]
  exact splitCoeff_triangular_mul_mul_triangular hl hb'_mem hb' hb_mem hb
    ⟨1, one_mem _, by simpa using hy⟩

end New.DiscreteSeries

/-! ## c_λ as a smooth function on U(diag ε) -/

/-! ## The Casimir eigenvalue of c_λ -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.WeylKernel
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-! ### Schur matrices and substitution -/

variable [IsDomain R] [CharZero R]

/-- Let `toPoly n κ` be the map on the Weyl module `WeylIndexFamily n κ → ℂ` sending ξ to Σ_i (Gξ)_i
b_i. Here G is the Gram matrix `weylGramOver` (the integer matrix `New.weylGram` mapped into ℂ), and
b_i = `nablaBasis ℂ n κ i` are the basis minor products. Over ℂ, its range is exactly the module
`New.nablaFamily ℂ n κ` of Borel semi-invariant polynomials of the weight given by κ. -/
lemma range_toPoly : (toPoly n κ).range = nablaFamily ℂ n κ :=
  -- The Gram matrix is invertible, so the range is that of `nablaCombination κ`, the span of the
  -- basis.
  ((toLinearEquiv' _ weylGramOver_posDef.isUnit.invertible).range_comp _).trans
    range_nablaCombination

end New

end Gram

/-!
## Zariski density of the unitary group and Schur's lemma

`New.weylEval n κ y` is the vector of the values at the array `y` of the basis minor products.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.Branching.NormBound
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

variable [DecidableEq Φ]

/-- The evaluation vectors at the arrays whose square parts have `∏ τ, det ^ d τ ≠ 0` span the
Weyl module. -/
lemma span_weylEval_eq_top (d : Φ → ℕ) :
    Submodule.span ℂ (Set.range fun y : {y : (Σ τ : Φ, n τ) × ℕ → ℂ //
      ∏ τ : Φ, (squarePart (rowEquivFin n) y τ).det ^ d τ ≠ 0} ↦ weylEval n κ₀ y.val) = ⊤ := by
  -- A linear form that kills these vectors vanishes.
  rw [← Submodule.dualAnnihilator_eq_bot_iff, Submodule.eq_bot_iff]
  intro F hF
  refine ext_weylEval (L' := 0) (s := Set.univ) d (fun y _ h_det ↦ ?_) Set.infinite_univ
  have h_eval : eval y (detPow ℂ n d) = ∏ τ : Φ, (squarePart (rowEquivFin n) y τ).det ^ d τ := by
    simp only [← det_submatrix_equiv_self (rowEquivFin n _).symm (squarePart (rowEquivFin n) y _)]
    simp [detPow, minor, squarePart, RingHom.map_det, Matrix.map, submatrix]
  exact (Submodule.mem_dualAnnihilator F).1 hF _
    (Submodule.subset_span ⟨⟨y, by rwa [← h_eval]⟩, rfl⟩)

end New.GL

end Contraction

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.SeriesBounds
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrality of exponentials, logarithms and roots of power series

The file first shows that, over an algebraically closed valued field, there is an integral point at
which finitely many given polynomials are at least as large as all their coefficients. It then
bounds the coefficients of power series built by exponentials, logarithms and roots over `ℂ_[p]`.
There `v` denotes the additive valuation with `v(p) = 1`, so that `‖c‖ = p ^ (-v(c))`, and `v(g)`
for a series `g` is the infimum of the valuations of its coefficients. `expSubst g` is `exp ℂ_[p]`
substituted at `g`, written `exp g`, and `logOf f` is `log ℂ_[p]`, the series of `log (1 + X)`,
substituted at `f - 1`, written `log f`. For `g(0) = 0` it proves that `exp g` is integral when
`v(g) ≥ 1 / (p - 1)`, gives a divisibility criterion for `exp g - 1`, and shows that `exp g` lies in
a ring `𝒪[[T]]` if its `m`-th power does, for `m` prime to `p`.

The imported notions used in the statements are these.

* `seriesToCp` is the inclusion of the series with integral coefficients into all series over
  `ℂ_[p]`. Its range consists of the series whose coefficients have norm at most `1`.
* `IsSeriesGenerator B T` says that `T = X + ⋯` and that `B` is the ring of all integral series in
  `T`, written `B = 𝒪[[T]]`.

## Main definitions and results

* `New.exists_val_coeff_le_val_eval`: at one integral point, finitely many polynomials are at least
  as large as all their coefficients.
* `New.norm_coeff_expSubst_le_one`: `exp g` is integral if `g(0) = 0` and `v(g) ≥ 1 / (p - 1)`,
  degree by degree.
* `New.norm_coeff_expSubst_sub_one_le`, `New.IsSeriesGenerator.mem_of_expSubst_smul_eq`: for
  `v(c) ≥ 1 / (p - 1)` and `g(0) = 0`, the number `c` divides `exp g - 1` if it divides `g`, and,
  for `c ≠ 0` and in a ring `𝒪[[T]]`, `c` divides `g` if it divides `exp g - 1`.
* `New.IsSeriesGenerator.expSubst_mem_of_pow_mem`: if `g(0) = 0` and `(exp g) ^ m ∈ 𝒪[[T]]` with `m`
  prime to `p`, then `exp g ∈ 𝒪[[T]]`.

## Relation to the literature

Known result: the Gauss norm equals the supremum norm on the unit polydisc over an algebraically
closed valued field. Source: Bosch, Güntzer and Remmert, *Non-Archimedean Analysis*.

Known result: the integrality of the `p`-adic exponential and logarithm on series of large enough
valuation, and of the binomial series with exponent in `ℤ_p`.
-/

/-!
## A general integral point

Each polynomial is a constant times a polynomial with nonzero reduction. As the residue field is
infinite, there is a point at which none of the reductions vanishes.
-/

/-!
## Bounds for exponentials, logarithms and roots

The bounds come from Legendre's formula for `v(j!)` and from the binomial series over `ℤ_p`.
-/

section SeriesBounds

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.IsUltrametricDist

namespace New
variable {p : ℕ} [Fact p.Prime]

section Bounds

/-- Let `g(0) = 0`. If the coefficients of `g` in degrees `≤ l` have norm at most
`p ^ (-1 / (p - 1))`, that is, valuation at least `1 / (p - 1)`, then `exp g`, written `expSubst g`,
is integral in these degrees.

A consequence of the upper bound `v(j!) ≤ j / (p - 1)` given by Legendre's formula, applied to the
terms `g ^ j / j!` of the exponential series. -/
lemma norm_coeff_expSubst_le_one {σ : Type} {g : MvPowerSeries σ ℂ_[p]}
    (hg_zero : g.constantCoeff = 0) {l : ℕ}
    (hg : ∀ m : σ →₀ ℕ, m.degree ≤ l → ‖g.coeff m‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    {m : σ →₀ ℕ} (hm : m.degree ≤ l) : ‖(expSubst g).coeff m‖ ≤ 1 := by
  refine norm_coeff_subst_le hg_zero (by positivity) hg (fun j ↦ ?_) hm
  -- The coefficients of `g ^ j` have valuation at least `j / (p - 1) ≥ v(j!)`.
  have h_fac : ((p : ℝ) ^ (-(1 / (p - 1)) : ℝ)) ^ j ≤ ‖(j.factorial : ℂ_[p])‖ := by
    rw [← Real.rpow_mul_natCast p.cast_nonneg, neg_mul, one_div_mul_eq_div]
    exact rpow_le_norm_factorial
  simpa [coeff_exp, inv_mul_eq_div] using div_le_one_of_le₀ h_fac (norm_nonneg _)

end Bounds

end New

end SeriesBounds
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.KummerChartDeRham
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kummer charts: the different, the primes φ^a E of A_inf and their images in B_dR

Fix a Kummer chart `k` (`New.Lift.KummerChart`) with ring `S ⊆ A_inf` and distinguished element `E`.
The file studies the elements p_a = φ^a E and δ = zτ of A_inf and bounds the different of the chart.

## Main definitions and results

* `New.Lift.KummerChart.exists_derivative_dvd_p_pow`: a bound for the different.
* `New.Lift.phiInvToBdR`: the map `r ↦ φ^{-a} r` from `A_inf` to `B_dR`.
* `New.Lift.KummerChart.phiInvToBdR_mem_hodgeFil_one_iff`,
  `New.Lift.KummerChart.phiInvToBdR_frobE_zpow_mem_hodgeFil`: it sends `r` to an element of positive
  order exactly when `φ^a E` divides `r`, and the `m`-th power of the image of `φ^a E` has order at
  least `m`.
* `New.Lift.KummerChart.valueField`: the subfield `𝒦_a` of `B_dR` in which values are taken.
* `New.Lift.KummerChart.sum_phiInvToBdR_map_mul_mem_of_mem_valueField`: `S`-linear maps `A_inf → S`
  preserve linear relations over `𝒦_a`.
* `New.Lift.KummerChart.smul_sub_mem_hodgeFil_of_valueField`: if `φ^a E` divides `gs − s` for all
  `s` in `S`, then `g` fixes the elements of `𝒦_a` of order at least `0` modulo `t`; more generally,
  the same holds for the sums `∑ l, t l s` and `∑ l, t l x`, with the `t l` in the Galois monoid.

Notions from other files:
* `New.Period.Ainf`: the ring A_inf of p-typical Witt vectors over the tilt O^♭ of the ring O_C of
  integers of C_p.
* `New.Period.tau`, `New.Period.xi`: τ = [ε^(1/p)] − 1, with φ τ = μ = [ε] − 1, and ξ = μ/τ.
* `New.Lift.FrobGroup`: the group ℤ × Γ, acting on A_inf by (n, g) ↦ φ^n j(g).
* `New.Lift.Chart.S`, `New.Lift.Chart.bicommutant`: for a chart, the Λ-subalgebra S of A_inf that is
  the image of the chart's map Λ[[X]] → A_inf, with `k.coord₀ : A_inf → S` an S-linear retraction of
  A_inf onto S, and the subalgebra S_B of B^+, the closure of S[E/p] with p inverted.
* `New.Period.hodgeFil`: the step Fil^n = t^n B_dR^+ of the filtration of B_dR, for n in ℤ.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.Polynomial _root_.GRHReadable.New.Lift.FrobGroup _root_.ValuationRing _root_.NeZero

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ] (a : ℕ)

/-! ### The primes p_a = φ^a E and the element δ = zτ -/

lemma val_frobE : (k.frobE a).val = φ ^ a • k.E := by
  rw [phi_pow_smul]
  exact k.coe_phi_pow a k.E

/-- The prime p does not divide p_a = φ^a E in A_inf. -/
lemma not_p_dvd_val_frobE : ¬↑p ∣ (k.frobE a).val := by
  -- Undoing `φ ^ a` would give `p ∣ E`, and `E` divides `ξ`.
  rintro ⟨y, hy⟩
  have h_E : k.E.val = ↑p * ((φ ^ a)⁻¹ • y) := by
    simpa [val_frobE, ← eq_inv_smul_iff] using hy
  exact not_p_dvd_xi ((Dvd.intro _ h_E.symm).trans k.associated_E_xi.dvd)

/-- The image in W(C^♭) of p_a = φ^a(E), as a unit; it is invertible because p does not divide
p_a in A_inf. -/
def frobEUnit : WittCFlatˣ := (isUnit_algebraMap_wittCFlat_of_not_p_dvd
  (not_p_dvd_val_frobE a)).unit

variable {a : ℕ}
  {b : ℕ}

@[simp high]
lemma frobE_ne_zero : (k.frobE a).val ≠ 0 := fun h ↦ not_p_dvd_val_frobE a (by simp [h])

/-! ### The action of Γ' on the chart -/

end New.Lift.KummerChart

/-! ## The fields 𝒦_a in B_dR and linearity of coordinate maps over them -/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.Algebra _root_.IntermediateField _root_.IntermediateField.algebraAdjoinAdjoin _root_.GRHReadable.New.Period.BdRPlus _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.GRHReadable.Finset _root_.Finset

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  (a : ℕ) {n : ℤ} {x y : BdR} {r : Ainf}

/-- The ring homomorphism `A_inf → B_dR` that sends `r` to the image of `φ^{-a} r`. -/
def phiInvToBdR : Ainf →+* BdR :=
  (algebraMap Ainf BdR).comp (MulSemiringAction.toRingHom (FrobGroup Γ) Ainf (φ ^ a)⁻¹)

variable {a}

omit [KummerChart Γ] in
@[simp] lemma phiInvToBdR_eq_zero_iff : phiInvToBdR a r = 0 ↔ r = 0 := by
  simp [phiInvToBdR, inv_smul_eq_iff]

namespace KummerChart

@[simp]
lemma coord₀_one : k.coord₀ 1 = 1 := k.coord₀_coe 1

end KummerChart

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.SplitHecke
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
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

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.New.Gf _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.RingHom

variable {n A W W' E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E] [IsCMField E]
  [CommRing A] [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module A W']
  {w u : FinPlace E} (π : Representation A (Gf E n) W) {π' : Representation A (Gf E n) W'} {v : W}

variable {π} {σ : A →+* A}

/-! ### The operators on spherical vectors -/

/-- For `w` split and `v` spherical at `w`, the vector `T_{w̄,j} v` is the action on `v`, through
`GL_n(E_w)`, of the indicator function of the inverse of the double coset of `diag (ϖ 1_j, 1)`. -/
lemma heckeSplit_star (hw : w.IsSplit) (j : ℕ) (hv : v ∈ sphericalAt π w) :
    heckeSplit π hw.star j v =
      heckeFun (π.comp (ofSplitPlace hw)) (localIntGL n w)
        (fun g : GL n (LocField w) ↦ (basicDoubleCoset n w j).indicator 1 g⁻¹) v := by
  -- Transport the operator along `φ : GL_n(E_w̄) → G_f → GL_n(E_w)`, which by `atPlace_star` is
  -- the conjugate transpose inverse; `heckeFun_comp` asks for the facts below.
  let φ : GL n (LocField (star w)) →* GL n (LocField w) :=
    (atPlace w).comp (ofSplitPlace (n := n) hw.star)
  have h_right_inv : ∀ (g : GL n (LocField w)) (k : localIntGL n w),
      (basicDoubleCoset n w j).indicator (1 : GL n (LocField w) → A) (g * k)⁻¹ =
        (basicDoubleCoset n w j).indicator 1 g⁻¹ := by simp
  have h_finite : HasFiniteCosets (localIntGL n (star w))
    ((basicDoubleCoset n (star w) j).indicator (1 : GL n (LocField (star w)) → A)) := by simp
  -- `φ` is onto: the groups embedded at `w` and at `w̄` have the same image.
  have h_surj : Function.Surjective φ := by
    intro g
    obtain ⟨a, ha⟩ := (range_ofSplitPlace hw.star).ge
      (supportedOn_star.ge (ofSplitPlace_mem_supportedOn (n := n) hw g))
    exact ⟨a, by simp [φ, ha]⟩
  -- `φ` matches the maximal compact subgroups.
  have h_level (g : GL n (LocField (star w))) :
    φ g ∈ localIntGL n w ↔ g ∈ localIntGL n (star w) := by
    simp [φ, ← atPlace_star_mem_iff]
  -- The two actions agree: both elements are supported at `w, w̄` with the same `w`-component.
  have h_act (g : GL n (LocField (star w))) :
      π (ofSplitPlace hw.star g) v = π (ofSplitPlace hw (φ g)) v := by
    have h_eq : ofSplitPlace hw.star g = ofSplitPlace hw (φ g) :=
      eq_of_supportedOn (supportedOn_star.le (ofSplitPlace_mem_supportedOn hw.star g))
        (ofSplitPlace_mem_supportedOn hw (φ g)) (by simp [φ])
    rw [h_eq]
  -- The conditions defining `basicDoubleCoset` are stable under the conjugate transpose.
  have h_fun (g : GL n (LocField (star w))) :
      (basicDoubleCoset n (star w) j).indicator (1 : GL n (LocField (star w)) → A) g =
        (basicDoubleCoset n w j).indicator 1 (φ g)⁻¹ := by
    -- `(φ g)⁻¹` is the conjugate transpose of `g`, which keeps the three conditions.
    -- (`-coe_units_inv`: the inverse must stay on the unit for `map_inv` to move it inside.)
    have h_mem : (φ g)⁻¹ ∈ basicDoubleCoset n w j ↔ g ∈ basicDoubleCoset n (star w) j := by
      simp [φ, basicDoubleCoset, ← map_inv, atPlace_star (star_star _), -coe_units_inv,
        ← mapMatrix_apply, ← map_det]
      aesop
    exact Set.indicator_eq_indicator h_mem.symm rfl
  rw [heckeSplit_eq_heckeFun]
  exact heckeFun_comp φ h_right_inv ((mem_sphericalAt_iff hw).mp hv) h_finite h_surj h_level h_act
    h_fun

/-- The adjoint of `T_{w,j}` is `T_{w̄,j}`. Let `w` be split, let `v` and `v'` be spherical at `w`
for `π` and `π'`, and let `B` be an invariant pairing of `π` with `π'`, `σ`-semilinear in the first
variable. Then `B (T_{w,j} v) v' = B v (T_{w̄,j} v')`. -/
lemma heckeSplit_adjoint (hw : w.IsSplit) (j : ℕ) {Z : Type*} [AddCommMonoid Z] [Module A Z]
    (B : W →ₛₗ[σ] W' →ₗ[A] Z) {v' : W'} (hv : v ∈ sphericalAt π w) (hv' : v' ∈ sphericalAt π' w)
    (hB : ∀ (g : Gf E n) (x : W) (y : W'), B (π g x) (π' g y) = B x y) :
    B (heckeSplit π hw j v) v' = B v (heckeSplit π' hw.star j v') := by
  -- The adjoint is the action at `w` of the inverse double coset, which is `T_{w̄,j}` by
  -- `heckeSplit_star`.
  have h_adj : B (heckeSplit π hw j v) v' = B v (heckeFun (π'.comp (ofSplitPlace hw))
    (localIntGL n w) (fun g ↦ σ ((basicDoubleCoset n w j).indicator 1 g⁻¹)) v') :=
    ((isHeckeFunction_basicDoubleCoset j).heckeFun_adjoint B ((mem_sphericalAt_iff hw).mp hv)
      (fun g ↦ hB (ofSplitPlace hw g)) ((mem_sphericalAt_iff hw).mp hv')).right
  -- `σ` fixes the values `0` and `1` of the indicator function.
  have h_sigma : (fun g : GL n (LocField w) ↦ σ ((basicDoubleCoset n w j).indicator 1 g⁻¹)) =
      fun g ↦ (basicDoubleCoset n w j).indicator 1 g⁻¹ := funext fun g ↦ by simp [indicator]
  rw [h_adj, h_sigma, heckeSplit_star hw j hv']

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
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.Modules
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kisin modules of Kummer charts: lattices with jump sets, letter projectors, invariant forms

For a Kummer chart `k : New.Lift.KummerChart Γ` there is a ring S ⊂ A_inf, the image of Λ⟦X⟧ with
Λ = W(𝔽_{p^f}), and a subgroup Γ' of Γ. Kisin modules are defined inside `L.Ambient = W(C^♭) ⊗ L`
for a lattice L with prescribed jump sets. The objects are functorial in L and compatible with
Frobenius and with Γ'. They split according to the letters `i ∈ 𝔽_{p^f}ˣ`, on which the root of
unity ζ of the coefficients acts as the Teichmüller lift `ω i = letterTeich i`.

## Main definitions and results

* `New.Lift.KummerChart.Letter`: the letters, the units i of 𝔽_{p^f}. For coefficients O with
  ζ^(p^f − 1) = 1 (`New.Lift.KummerChart.Coeffs`), the letter i cuts out the part
  `New.Lift.KummerChart.JumpLattice.letterPart` where ζ = [i].
* `New.Lift.KummerChart.JumpLattice`: a lattice L, crystalline over Γ', with a finite set
  `jumpSet i` of integers for each letter that holds its jumps at the embeddings above i.
* `New.Lift.KummerChart.JumpLattice.forms`: forms, A_inf-linear maps to B_dR that are Γ'-equivariant
  on 1 ⊗ L.
* `New.Lift.KummerChart.JumpLattice.kisinAinf`, `New.Lift.KummerChart.JumpLattice.kisinModule`,
  `New.Lift.KummerChart.JumpLattice.kisinLoc`: an A_inf-module cut out by forms, the Kisin module N,
  and N with all φ^a E inverted.
* `New.Lift.KummerChart.JumpLattice.mem_letterPart_iff_letterProj`,
  `New.Lift.KummerChart.JumpLattice.sum_letterProj`: `e i = letterProj i` projects onto the letter
  `i`, and the `e i` sum to the identity.
* `New.Lift.KummerChart.JumpLattice.exists_span_formsOfType_mod_pred`: the functionals of type `u`
  at `i`, modulo those of type `u - 1`, are spanned over Q̄_p by at most `L.jumpMultiplicity i u` of
  them.
* `New.Lift.KummerChart.JumpLattice.formsOfType_subset_pred_of_notMem`: if `n ∉ L.jumpSet i`, the
  functionals of type `n` at `i` are of type `n - 1`.

Notions from other files:
* `New.Lift.KummerChart`: a chart Λ⟦X⟧ → A_inf (ring `S`, element `E` generating ker θ,
  `frobE a` = φ^a(E)) together with a subgroup Γ' of Γ whose fixed field it belongs to.
* `New.Lift.GalLattice`: a finite free O-module with an O-linear representation of Γ.
* `New.Period.WittCFlat`: the ring W(C^♭) of p-typical Witt vectors over the fraction field C^♭ of
  the tilt O^♭ of the ring of integers of C_p.
* `New.Period.overZp`: a representation of Γ on a module T over a Z_p-algebra R, regarded as a
  Z_p-linear representation.
* `New.Period.jump`: the multiplicity of a Hodge–Tate jump u of a representation at an embedding γ
  of the coefficients into ℂ_p.

## Relation to the literature

Known result: Hodge–Tate weights of Kisin modules. This is the analogue, for the Kisin module of one
Kummer chart inside A_inf, of the statements on Wach modules in the literature. This file proves
only the bounds on the weights, not that the Galois action is trivial modulo the variable. It holds
per unramified embedding of the coefficients, and it gives only upper bounds by the multiplicity of
each jump.
Source: L. Berger, Limites de représentations cristallines, Compositio Math. 140 (2004), 1473–1498,
§III; N. Wach, Représentations p-adiques potentiellement cristallines, Bull. SMF 124 (1996),
375–400.

See also `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

noncomputable section

/-!
## Letters, lattices with jump sets, forms and Kisin modules

* `New.Lift.saturateBy`: the saturation of a submodule P by a submonoid M, the x with mx in P for
  some m in M.
* `New.Lift.KummerChart.Letter`, `New.Lift.KummerChart.Coeffs`,
  `New.Lift.KummerChart.JumpLattice`: the letters, rings of coefficients with a root ζ, and
  lattices with jump sets.
* `New.Lift.KummerChart.JumpLattice.letterOp`, `letterPart`, `letterProj`: the operator ω(i)⁻¹ζ,
  the part at the letter i, and the projector onto it.

Conventions: `New.Lift.FrobGroup Γ` = ℤ × Γ acts on W(C^♭) ⊗ L, with φ the Frobenius;
`DiagTensor.mk 1 t` is 1 ⊗ t; `hodgeFil n` is tⁿB_dR^+; E is an element of S, a generator of ker θ,
and `k.frobE a` is φ^a E.
-/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.WittVector _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.Fintype _root_.Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X] {Q : Submodule R X}

/-- The actions of ℤ_p and of A_inf on W(C^♭) commute. -/
instance instSMulCommClassPadicIntAinfWittCFlat : SMulCommClass ℤ_[p] Ainf WittCFlat := inferInstance

/-! ### Saturation of a submodule -/

/-- The saturation of a submodule P of X by a submonoid M: the x in X with mx in P for some m in
M. -/
def saturateBy (M : Submonoid R) (P : Submodule R X) : Submodule R X :=
  -- the preimage of the `M`-torsion of `X ⧸ P`, with its carrier written out
  ((torsion' R (X ⧸ P) M).comap P.mkQ).copy {x : X | ∃ r ∈ M, r • x ∈ P}
    (by simp [← Quotient.mk_smul])

/-- Induction on the saturation by the monoid generated by the f(a): a property that holds on Q
and passes from f(a)·x to x holds on all of the saturation. -/
@[elab_as_elim]
lemma saturateBy_induction {ι : Sort*} {x : X} {f : ι → R} {C : X → Prop}
    (hx : x ∈ saturateBy (Submonoid.closure (range f)) Q) (h₀ : ∀ x ∈ Q, C x)
    (h₁ : ∀ (a : ι) (x : X), C (f a • x) → C x) : C x := by
  obtain ⟨r, hr, hrx⟩ : ∃ r ∈ Submonoid.closure (range f), r • x ∈ Q := hx
  -- Induction on the number of factors `f a` in `r`, where `r • x ∈ Q`.
  induction hr using Submonoid.closure_induction_right generalizing x with
  | one => exact h₀ x (by simpa using hrx)
  | mul_right r _ s hs ih =>
    obtain ⟨a, rfl⟩ := hs
    exact h₁ a x (ih (by simpa [mul_smul] using hrx))

namespace KummerChart

/-! ### Letters, coefficients and lattices with jump sets -/

/-- The letters of a Kummer chart: the multiplicative group of the field with p^f elements in
O^♭. A letter i singles out the embeddings g of a ring of coefficients into ℂ_p with g(ζ) = θ([i]),
[i] the Teichmüller lift; these are the embeddings above i, and φ^a sends [i] to [i^(p^a)]. -/
def Letter : Type := (flatFq k.f)ˣ
  deriving CommGroup, Finite, IsCyclic

/-- The letters form a finite type. -/
instance instFintypeLetter : Fintype Letter := .ofFinite _

/-- The number `p ^ f - 1` of letters is invertible in `ℤ_[p]`, being a unit modulo `p`. -/
instance instInvertiblePadicIntCastCardLetter : Invertible (card Letter : ℤ_[p]) :=
  IsUnit.invertible <| .of_map PadicInt.toZMod _ <| by
    simp [↓card_eq_nat_card, Letter, Nat.card_units, NeZero.pos, ZMod.natCast_self]

/-- The permutation i ↦ i^p of the letters, the units of the field with p^f elements. -/
def letterFrob : Equiv.Perm Letter :=
  (Units.mapEquiv (frobeniusEquiv (flatFq k.f) p).toMulEquiv).toEquiv

/-- The multiplicative map sending a letter to its Teichmüller lift in the Witt vectors of the
field with p^f elements, viewed in the ring S of the chart. -/
def letterTeich : Letter →* k.S :=
  (algebraMap (WittFq k.f) k.S).toMonoidHom.comp ((teichmuller p).comp (Units.coeHom (flatFq k.f)))

/-- The elements ζ of O with ζ^q = 1, where q = p^f − 1 is the number of letters of the chart. -/
abbrev LetterRoot (O : Type*) [Monoid O] : Type _ := {ζ : O // ζ ^ Nat.card Letter = 1}

/-- A ring of coefficients: a finite free Z_p-algebra O with an element ζ, ζ^{p^f−1} = 1, which
cuts out the letters. -/
structure Coeffs where
  /-- The ring of coefficients O. -/
  (O : Type)
  /-- O is a commutative ring. -/
  [commRing : CommRing O]
  /-- O is a ℤ_p-algebra. -/
  [padicIntegerRing : PadicIntegerRing O p]
  /-- An element ζ of O with ζ^(p^f − 1) = 1. -/
  ζ : LetterRoot O

attribute [instance] Coeffs.commRing Coeffs.padicIntegerRing

-- A ring of coefficients is read as its underlying type.
instance instCoeSortCoeffsType : CoeSort Coeffs Type := ⟨Coeffs.O⟩

/-- A lattice with jump sets: a finite free O-module with an action of Γ, crystalline over Γ', with,
for each letter i, a finite set of integers that contains its jumps at every embedding g of O with
g(ζ) = θ(ω(i)). -/
structure JumpLattice (O : Coeffs) extends toGalLattice : GalLattice O Γ where
  /-- For each letter, a finite set of integers that holds the jumps at that letter. -/
  jumpSet : Letter → Finset ℤ
  /-- One set of integers for each embedding of O. -/
  embJumps : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ
  /-- The lattice is crystalline over Γ' and has its jumps at each embedding in the set given for
  that embedding. -/
  inClass : InClass (Filter.map k.subgroup.subtype ⊤) ⊥ embJumps toGalLattice
  /-- The set at a letter i contains the set of every embedding g with g(ζ) = θ(ω(i)). -/
  embJumps_subset {g : O →ₐ[ℤ_[p]] ℂ_[p]} {i : Letter} :
      g O.ζ = (theta (k.letterTeich i)).1 → embJumps g ⊆ jumpSet i

variable {k} {O : Coeffs} {L : JumpLattice O} (L' : JumpLattice O) (i : Letter) (l a : ℕ) (u : ℤ)

/-- The letter a steps before i: the image of i under the a-th power of the inverse of the
permutation x ↦ x^p, so that φ^a sends its Teichmüller lift to that of i. -/
@[simp]
abbrev Letter.stepBack : Letter := (k.letterFrob ^ a)⁻¹ i

/-- The standard exponent at the step `a` for the level `l` and the weight `u`: `0` for `a < l`
and `-u` for `a ≥ l`. -/
@[grind]
def stdOrders : ℤ := if a < l then 0 else -u

namespace JumpLattice

/-! ### Forms and the Kisin module -/

/-- The module W(C^♭)⊗L for the lattice underlying L. -/
abbrev Ambient : Type := DiagTensor (Rep.of (overZp L.ρ))

/-- For an O-linear map F: L → L' of lattices, the W(C^♭)-linear map W(C^♭) ⊗ L → W(C^♭) ⊗ L'
obtained by extension of scalars. -/
abbrev wittMap (F : L.Carrier →ₗ[O] L'.Carrier) : L.Ambient →ₗ[WittCFlat] L'.Ambient :=
  DiagTensor.map F

/-- The type of A_inf-linear maps from W(C^♭) ⊗ L to B_dR. -/
abbrev Functional : Type := L.Ambient →ₗ[Ainf] BdR

/-- The action of m ∈ ℤ × Γ on W(C^♭) ⊗ L is semilinear: m • (r • x) = (m • r) • (m • x). -/
lemma frobGroup_smul_smul (m : FrobGroup Γ) (r : Ainf) (x : L.Ambient) :
    m • r • x = (m • r) • m • x := smul_distrib_smul m r x

/-- The action of an element m of ℤ × Γ on W(C^♭) ⊗ L, as a map semilinear for the action of m
on A_inf. -/
@[simps]
def semilinearAct (m : FrobGroup Γ) :
    L.Ambient →ₛₗ[MulSemiringAction.toRingHom (FrobGroup Γ) Ainf m] L.Ambient where
  toFun x := m • x
  map_add' := smul_add m
  map_smul' := frobGroup_smul_smul m

/-! ### Equivariant maps -/

/-- A Γ-equivariant O-linear map L → L' between lattices over the same coefficients O. -/
abbrev Hom : Type := L.ρ.IntertwiningMap L'.ρ

/-- For an equivariant map F : L → L', the W(C^♭)-linear map W(C^♭)⊗L → W(C^♭)⊗L' obtained by
extension of scalars. -/
abbrev Hom.wittMap {L' : JumpLattice O} (F : L.Hom L') : L.Ambient →ₗ[WittCFlat] L'.Ambient :=
  L.wittMap L' F.toLinearMap

/-- Scalar multiplication on L by the root of unity ζ of the coefficient ring O, as an
equivariant map from L to itself. -/
def mulZeta : L.Hom L := ⟨LinearMap.lsmul O L.Carrier O.ζ, by aesop⟩

/-- The endomorphism ω(i)⁻¹ζ of W(C^♭) ⊗ L, with ζ acting through L and ω(i), the Teichmüller
lift of the letter i, as a scalar. -/
def letterOp : L.Ambient →ₗ[WittCFlat] L.Ambient := k.letterTeich i⁻¹ • L.mulZeta.wittMap

/-- The endomorphism q⁻¹ Σ_{n<q} (ω(i)⁻¹ζ)^n of W(C^♭) ⊗ L, q = p^f − 1; as ζ^q = 1 it
projects to the part at the letter i. -/
def letterProj : L.Ambient →ₗ[WittCFlat] L.Ambient :=
  ⅟(card Letter : ℤ_[p]) • ∑ n ∈ Finset.range (card Letter), L.letterOp i ^ n

/-- For an A_inf-linear μ: W(C^♭) ⊗ L → B_dR, the map μ ∘ φ^{−a}, semilinear for φ^{−a}: A_inf →
B_dR. -/
def valueAt (μ : L.Functional) : L.Ambient →ₛₗ[phiInvToBdR a] BdR where
  toAddHom := μ.toAddHom.comp (semilinearAct (φ ^ a)⁻¹).toAddHom
  map_smul' := by simp [phiInvToBdR, smul_def']

end JumpLattice

end KummerChart

end New.Lift

/-!
## Letter projectors, functoriality, and forms of a given type

A functional is an `A_inf`-linear map `L.Ambient → B_dR`. It is invariant (`forms`) if it is
`Γ'`-equivariant on `1 ⊗ L`. It is of type `u` at `i` (`formsOfType`) if moreover it maps
`letterProj i (1 ⊗ L)` into `t ^ (-u) B_dR⁺`.
-/

namespace New.Lift.KummerChart.JumpLattice

open _root_.GRHReadable.New.Period _root_.WittVector _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.RingHom _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Algebra

variable {p : ℕ}
  [ThePrime p]
  [Γ : GroupOverGp p]
  {k : KummerChart Γ}
  {O : Coeffs}
  {L L' : JumpLattice O}
  {l a b : ℕ}
  {i i' : Letter}
  {n : ℤ}
  {x : L.Ambient}
  (F : L.Hom L')
  (m : FrobGroup Γ)
  {μ : L.Functional}

/-- The map `W(C^♭) ⊗ L → W(C^♭) ⊗ L'` induced by an equivariant `F` commutes with the action of
`m` in ℤ × Γ. -/
@[simp] lemma Hom.wittMap_smul (x : L.Ambient) : F.wittMap (m • x) = m • F.wittMap x := by
  induction x using DiagTensor.induction with
  | h_mk a t => simp [F.isIntertwining]
  | h_add x y hx hy => simp [hx, hy]

/-! ### The projectors to the letters -/

/-- The n-th power of `letterOp i`, that is of ω(i)⁻¹ζ, on a pure tensor `a ⊗ t`. -/
@[simp]
lemma letterOp_pow_mk (n : ℕ) (a : WittCFlat) (t : Rep.of (overZp L.ρ)) :
    (L.letterOp i ^ n) (no_index (DiagTensor.mk a t)) =
      k.letterTeich i⁻¹ ^ n • .mk a (O.ζ.val ^ n • t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    simp [letterOp, pow_succ', mulZeta, smul_smul, mul_comm]

/-- The map induced by an equivariant `F : L → L'` commutes with the projectors to the letter i. -/
@[simp] lemma Hom.wittMap_letterProj (x : L.Ambient) :
    F.wittMap (L.letterProj i x) = L'.letterProj i (F.wittMap x) := by
  induction x using DiagTensor.induction with
  | h_mk a t => simp [letterProj]
  | h_add x y hx hy => simp [hx, hy]

/-! ### Small facts on the Kisin module and the constants -/

@[simp]
lemma frobEUnit_smul : k.frobEUnit a • x = (k.frobE a).val • x := (rfl)

/-! ### Invariant functionals and their conjugates -/

/-- An element g of Γ, embedded in ℤ × Γ, acts on A_inf through `toGp g`. -/
@[simp]
lemma inr_smul {r : Ainf} (g : Γ) : inr g • r = toGp g • r := rfl

/-- The conjugate of an A_inf-linear map μ: W(C^♭) ⊗ L → B_dR by g in Γ, namely
x ↦ (toGp g)⁻¹ · μ(g x). -/
@[simps]
noncomputable def conjForm (μ : L.Functional) (g : Γ) : L.Functional :=
  ⟨⟨fun x ↦ (toGp g)⁻¹ • μ (inr g • x), by simp⟩, by simp [smul_distrib_smul]⟩

/-! ### The letters decompose the module -/

/-! ### Functionals of given type and Hodge–Tate jumps -/

end New.Lift.KummerChart.JumpLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Mass
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Masses of definite hermitian lattices and ideal zeta bounds for adelic Gauss sums

The mass `New.mass E l` is the sum of `1 / #Aut` over the double cosets `Γ \ G_f / K₀` of the
definite space `New.stdSpace E (Fin l)`. Here `G_f` is the unitary group over the finite adeles, `Γ`
(`New.stdRatPoints`) its rational points, `K₀` (`New.stdLevel`) the stabiliser of the standard
lattice, and `New.classSum` the weighted sum over these double cosets. If `E` is stably unramified,
the class sum in rank `j + 1` of the number of vectors of norm `1` is the mass in rank `j`. The file
also bounds adelic Gauss sums, integrated over the characters, by a value of the ideal zeta function
of a ring.

## Main definitions and results

* `New.classSum_card_norm_one_eq_mass`: let `E` be stably unramified (`New.HasPrimitiveRoot5040`:
  `E` contains a primitive root of unity of order `5040`, so it is unramified over its maximal real
  subfield at all finite places). Then the class sum in rank `j + 1` of the number of lattice
  vectors of norm `1` is the mass in rank `j`.
* `New.idealZeta`: the sum ζ_R(s) of [R : I]^(−s) over the ideals I of finite index of a ring R.
* `New.lintegral_le_idealZeta_mul`: let ζ_R(μ) ≤ 2. An integral is at most ζ_R(μ)·V if almost every
  point x of the domain lies in some set S(I), for an ideal I of finite index, with
  [R : I]^μ · f(x) · (measure of S(I)) ≤ V, for the integrand f.
* `New.lintegral_gauss_sum_le_idealZeta`: if ζ_Ô(μ) ≤ 2 and 2(μ + 1) ≤ n, the integral over b of
  |∫_{Ô^n} ψ_f(b(w*w − Γ)/2) dw| is at most ζ_Ô(μ)·vol(Ô^n).

Notions from other files:
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.

## Relation to the literature

Part of a known result, the mass formula for unimodular hermitian lattices: masses in consecutive
ranks are compared through the class sums of norm one vectors. See
`Lib.SiegelWeil.OneVector.SiegelClassSum`.

Part of a known result, Siegel's formula for representing a number by a hermitian form, with
bounds on the local densities: the Gauss sums are bounded at all finite places at once, by sorting
the characters by their conductor ideal. See `Lib.SiegelWeil.OneVector.SiegelClassSum`.
-/

/-!
## Positivity of masses and class sums of norm one vectors

Both class sums are computed by `New.classSum_card_orbit`, the second with Witt's theorem.
-/

section MassBasic

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.U _root_.Fintype _root_.GRHReadable.Function _root_.Function

namespace New

variable {E : Type*} [Field E] [CMType E] {κ : Type*} [Fintype κ] [DecidableEq κ]

variable (E κ)

open _root_.Pointwise in
/-- For a finite type `κ`, the class sum of `1` over the rational points of the standard definite
space of basis `κ` and the stabiliser `stdLevel E κ` of its standard lattice is the mass in rank
`card κ`, the class sum of `1` for the basis `Fin (card κ)`. -/
lemma classSum_stdRatPoints_eq_mass :
    classSum stdRatPoints (stdLevel E κ) (1 : Gf E κ → ℝ) = mass E (card κ) := by
  -- Renumbering the basis is an isomorphism that matches both pairs of subgroups. We apply the
  -- orbit count to the action on a single point.
  let ι : Gf E (Fin (card κ)) ≃* Gf E κ :=
    reindex (equivFin κ).symm (submatrix_one_equiv (equivFin κ))
  have ι_apply (g : Gf E (Fin (card κ))) (i j : κ) :
      (ι g).val i j = g.val (equivFin κ i) (equivFin κ j) := rfl
  have h_rat : stdRatPoints = stdRatPoints.comap ι.toMonoidHom := Subgroup.ext fun g ↦ by
    rw [Subgroup.mem_comap, mem_stdRatPoints_iff, mem_stdRatPoints_iff]
    simp [ι_apply, reindex_equiv (equivFin κ)]
  have h_int : stdLevel E (Fin (card κ)) = (stdLevel E κ).comap ι.toMonoidHom := by
    simp [SetLike.ext_iff, mem_stdLevel, ι_apply, reindex_equiv (equivFin κ)]
  have h_stab : MulAction.stabilizer (Gf E κ) () = ι.toMonoidHom.range := by simp [SetLike.ext_iff]
  -- Both orbits of the point are the whole one-point set.
  have h_count : (1 : Gf E κ → ℝ) = fun g : Gf E κ ↦
      ((MulAction.orbit (stdRatPoints : Subgroup (Gf E κ)) () ∩
        g • MulAction.orbit (stdLevel E κ) ()).ncard : ℝ) := by
    simp [funext_iff, MulAction.orbit, Set.range_const]
  rw [mass, h_count]
  exact classSum_card_orbit _ _ () ι.toMonoidHom ι.injective h_stab h_rat h_int

/-- For a CM field `E` and every `l`, the mass `mass E l` of the genus of `O_E^l` is positive. This
mass is the sum of `1/#(Γ ∩ g K₀ g⁻¹)` over the classes `Γ g K₀` in the finite adelic unitary group
of rank `l`, where `Γ` is the image of `U_l(E)` and `K₀` the stabiliser of `Ô^l`. -/
lemma mass_pos (l : ℕ) : 0 < mass E l := classSum_one_pos

variable {E κ}

variable (E)

open _root_.MulAction _root_.Pointwise in
/-- Let `E` be a CM field containing a primitive root of unity of order `5040`
(`HasPrimitiveRoot5040`). Let `Γ` be the image of the rational unitary group `U_{j+1}(E)` in the
finite adelic unitary group `G_f`, and let `K₀ = stdLevel` be the stabiliser of the standard lattice
`Ô^(j+1)`. Summing over the double cosets `Γ g K₀`, with weights `1 / #(Γ ∩ g K₀ g⁻¹)`, the number
of `y` in `E^(j+1)` with `star y ⬝ᵥ y = 1` and `g⁻¹ y ∈ Ô^(j+1)` (`normOneLatticeVectors`) gives
`mass E j`, the same weighted count of classes in rank `j`. -/
lemma classSum_card_norm_one_eq_mass [HasPrimitiveRoot5040 E] (j : ℕ) :
    classSum stdRatPoints (stdLevel E (Fin j ⊕ Unit))
        (fun g : Gf E (Fin j ⊕ Unit) ↦ ((normOneLatticeVectors g).ncard : ℝ)) =
      mass E j := by
  -- The vectors counted form `Γ e ∩ g K₀ e` for the last basis vector `e`, whose stabiliser is the
  -- group of rank `j`.
  let e : Fin j ⊕ Unit → 𝔸f E := Pi.single (.inr ()) 1
  have h_count (g : Gf E (Fin j ⊕ Unit)) : (normOneLatticeVectors g).ncard =
      (orbit (stdRatPoints : Subgroup (Gf E (Fin j ⊕ Unit))) e ∩
        g • orbit (stdLevel E (Fin j ⊕ Unit)) e).ncard := by
    rw [← image_normOneLatticeVectors_eq_orbit_inter,
      (algebraMap E (𝔸f E)).injective.comp_left.injOn.ncard_image]
  -- The embedding `a ↦ diag(a, 1)` of the group of rank `j`.
  let ι : Gf E (Fin j) →* Gf E (Fin j ⊕ Unit) := blockSumOne.comp (.inl _ (Gf E Unit))
  -- A unitary matrix fixes `e` if and only if it is a block sum with `1`.
  have h_stab : stabilizer (Gf E (Fin j ⊕ Unit)) e = ι.range := by
    ext g
    rw [show g ∈ ι.range ↔ g.val.val.toCols₂ = fromRows 0 1 from
      mem_range_sum_left (fromBlocks_one (l := Fin j) (m := Unit)) isUnit_one]
    change g.val.val *ᵥ e = e ↔ _
    -- Both sides prescribe the entries of the last column of `g`.
    simp [e, funext_iff, ← ext_iff, Unique.forall_iff]
  -- `diag(a, 1)` is rational, or integral, exactly when `a` is.
  have h_rat : stdRatPoints = stdRatPoints.comap ι := Subgroup.ext fun g ↦ by
    rw [Subgroup.mem_comap, mem_stdRatPoints_iff, mem_stdRatPoints_iff]
    simp [ι, sum]
  have h_int : stdLevel E (Fin j) = (stdLevel E (Fin j ⊕ Unit)).comap ι := by
    simp [ι, mem_stdLevel, sum, SetLike.ext_iff]
  simpa only [h_count, mass] using classSum_card_orbit (Gf E (Fin j ⊕ Unit)) (Gf E (Fin j)) e ι
    (by simp [ι, sum, Injective, Gf, Units.ext_iff]) h_stab h_rat h_int

end New

end MassBasic

/-!
## Ideal zeta functions and integrals of adelic Gauss sums

`New.Ô` is the ring of integral finite adeles, `New.stdLattice` the lattice Ô^n, `New.ψf` the
standard additive character, and `New.volÔ` the volume of Ô.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.VacuumProjections
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Heisenberg.OrthogonalSum end GRHReadable.New.Heisenberg.OrthogonalSum
namespace GRHReadable.New.Heisenberg.Rep end GRHReadable.New.Heisenberg.Rep
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Vacuum projections and the finite part of the Weil representation

This file studies the projection P^S = `New.Space.projOn` S on the vectors that are vacua above a
set S of finite places. It shows that P^S is a self-adjoint projection and relates it to the
Heisenberg operators and to the Weil representation. It defines the finite part
`New.Space.finitePart` and shows that this subspace is stable under ϱ_f, under the projections and
under the finite unitary group. It also shows that the translates of the vacuum by representatives
modulo Ô^n form an orthonormal spanning family of the finite part.

The Weil representation ω of the adelic unitary group acts on 𝒮(V) = `New.𝒮`, together with the
Heisenberg operators ϱ(y) = `New.Space.ϱ` y. The operators of finite vectors,
ϱ_f = `New.Space.finHeisenbergOp`, are normalised to represent Ô^n = `New.stdLattice`:
ϱ_f(y) = `semichar` y • ϱ(`finVec` y), where finVec y has real part 0 and finite part αy (α the
finite idele of the Weil data) and `semichar` y is a root of unity, and vac = `New.Space.vacElem` is
the vacuum; ψ₀ = `selfDualAddChar E` is a character of 𝔸f E trivial on Ô, `half` is ½, and
`traceOneAdele` t satisfies t + t̄ = 1. For a set S of finite places of E, P^S = `New.Space.projOn`
S is the mean of ϱ_f(`idem` T • y) over y ∈ Ô^n, where `idem` T is the finite adele equal to 1 above
T and 0 elsewhere, for T = S ∪ S̄ = `Set.conjClosure` S; it projects onto the vectors that are vacua
above S. The finite part `New.Space.finitePart` is the span of the ϱ_f-translates of vac.

## Main definitions and results

* `New.Space.omega_projOn`, `New.Space.projOn_omega`: ω(g) commutes with P^S if g is integral on S;
  P^S ω(g) is a scalar on the image of P^S if g is supported above S.
* The finite part is stable under ϱ_f, under the projections `New.Space.projOn` and under the finite
  unitary group (`New.Space.omega_mem_finitePart`). The real vacuum projection `New.Space.projReal`
  fixes it.
* `New.Space.dataInner_finHeisenbergOp_rep_vacElem`, `New.Space.span_finHeisenbergOp_rep_vacElem`:
  the translates of vac by representatives of the classes modulo Ô^n are orthonormal and span the
  finite part.
* `New.Space.exists_eq_smul_omega_vacElem`: a vector of the finite part fixed by the lattice `g Ô^n`
  is a multiple of `ω(g) vacElem`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Space.vacElem`: The vacuum: the function e (Gaussian times twisted lattice indicator) as an
  element of 𝒮(V).

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` and `Lib.Weil.Fock.OscillatorPair` for sources.
-/

noncomputable section

namespace New.Space

/-!
## Projections on vacua above a set of places and at infinity

* `New.Space.projOn_projOn`, `New.Space.dataInner_projOn`, `New.Space.projOn_val`: P^S is a
  self-adjoint projection and multiplies values by an indicator function.

`New.Space.integrated` v f = v ⊗ f = ∫ v(y) ϱ(y) f over real vectors y, for v in Fock space. In the
statements, `v` is a vector of this Fock space. So is `w`, except where it is bound as a finite
place of E (as in `∀ w ∈ S`).
-/

section Projections

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.AddChar _root_.AddChar _root_.Prod _root_.GRHReadable.New.Heisenberg _root_.Rep _root_.GRHReadable.New.Heisenberg.Rep _root_.GRHReadable.New.Gf _root_.GRHReadable.Circle _root_.Circle _root_.GRHReadable.New.Fock _root_.GRHReadable.New.stdLattice _root_.Sum _root_.GRHReadable.New.Heisenberg.OrthogonalSum _root_.Set.Sum _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) {S : Set (FinPlace E)}
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (v : Model (realHeisenberg (realSigns E s))) (w : Model (realHeisenberg (realSigns E s)))
  (f f' : 𝒮 V) (L : 𝒮 V →L[ℂ] Y)

/-! ### The projection above a set of finite places -/

/-! ### Real data and the vacuum -/

/-! ### Values of the projection, and the Weil operators on its image -/

/-- Let `g` be in the finite adelic unitary group `Gf E n`, and `q` a coset of the standard lattice
Ô^n modulo its elements x with gx in Ô^n. Then the vector `finHeisenbergOp (g *ᵥ x) vacElem`, the
operator ϱ_f(gx) applied to the vacuum of 𝒮(V), is the same for every representative `x` of `q` as
for `q.out`. This vector is the term of `omega_vacElem_sum` at `q`. -/
lemma finHeisenbergOp_mulVec_out_vacElem {g : Gf E n}
    {q : stdLattice E n ⧸
      ((stdLattice E n).comap (g : Matrix n n (𝔸f E)).mulVecLin).addSubgroupOf (stdLattice E n)}
    {x : stdLattice E n} (hx : QuotientAddGroup.mk x = q) :
    V.finHeisenbergOp (g *ᵥ q.out.val) V.vacElem = V.finHeisenbergOp (g *ᵥ x.val) V.vacElem := by
  have h_mem : g *ᵥ (-x.val + q.out.val) ∈ stdLattice E n :=
    QuotientAddGroup.eq.mp (hx.trans q.out_eq'.symm)
  rw [← V.finHeisenbergOp_mulVec_add_vacElem x.property
    (add_mem (neg_mem x.property) q.out.property) h_mem, add_neg_cancel_left]

end Projections

/-!
## The finite part of the Weil representation

* `New.Space.isLocallyConstant_rho_finVec`, `New.Space.eventually_omega_eq_self`: vectors of the
  finite part are smooth for the finite Heisenberg group and for the finite unitary group.

A point of the unitary group is a pair (infinite, finite), so `V.ω (1, g)` is the action of a finite
point `g`.
-/

section FinitePart

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.stdLattice _root_.IsLocallyConstant _root_.Filter

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {f : 𝒮 V} (x : n → 𝔸f E)

attribute [local semireducible] _root_.GRHReadable.New.Space.finitePart in
/-- Let g be in G_f and f in the finite part 𝒮_f. If all operators `New.Space.finHeisenbergOp` at
gy, y in Ô^n, fix f, then f is a complex multiple of ω(g)vac. -/
lemma exists_eq_smul_omega_vacElem {g : Gf E n} (hf : f ∈ V.finitePart)
    (h_fix : ∀ y ∈ stdLattice E n, V.finHeisenbergOp ((g : Matrix n n (𝔸f E)) *ᵥ y) f = f) :
    ∃ c : ℂ, f = c • V.ω (1, g) V.vacElem := by
  -- `f' = ω(g⁻¹) f` is fixed by the lattice and by `V.projReal`, so it is a multiple of the vacuum:
  -- `⟨vacElem, f'⟩ vacElem = projReal (projOn univ f')` by `dataInner_vacElem_smul_vacElem`.
  let f' : 𝒮 V := V.ω (1, g⁻¹) f
  have h_fin : V.projOn univ f' = f' := by
    refine V.map_projOn_eq_const (ContinuousLinearMap.id ℂ (𝒮 V)) fun y hy ↦ ?_
    simpa using congrArg (V.ω (1, g⁻¹)) (h_fix y hy)
  have h_real : V.projReal f' = f' := projReal_eq_self_of_mem_finitePart (omega_mem_finitePart _ hf)
  have h_vac : V.dataInner V.vacElem f' • V.vacElem = f' := by
    rw [dataInner_vacElem_smul_vacElem, h_fin, h_real]
  refine ⟨V.dataInner V.vacElem f', ?_⟩
  calc f = V.ω (1, g) f' := by simp [f', rep_apply_apply, Prod.mk_one_one]
    _ = V.ω (1, g) (V.dataInner V.vacElem f' • V.vacElem) := by rw [h_vac]
    _ = V.dataInner V.vacElem f' • V.ω (1, g) V.vacElem := by rw [map_smul]

end FinitePart

end New.Space

namespace New

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Appendix.DiscreteSeries.OneMinor
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.dsCoeff_one _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# One minor near the identity

Estimates for one principal minor `det_S`, in terms of the blocks that cross the set `S` of indices,
that is, the entries `(i, j)` with exactly one of `i`, `j` in `S`: its size on a unitary matrix
(`norm_principalMinor_sq_le_exp`), and its form on `kᴴ ĝ k` for `k` unitary and block diagonal and
`ĝ = reducedExp ε o Z` for a small `Z` in the Lie algebra of `U(J)`, with `o` injective and
`o i < o j` whenever `i ∈ S` and `j ∉ S` (`exists_principalMinor_conj_reducedExp_eq_cexp`): up to an
error, `exp (tr P Z + ‖[P, Z]‖² / 4)`, where `P` is the projection to `S` and `‖[P, Z]‖` is the norm
of the two blocks of `Z` that cross `S`. A third estimate for one minor is
`exists_det_one_add_proj_mul_eq_exp` in `New.Appendix.DiscreteSeries.MinorSecondOrder`.

The matrix `ĝ` differs from `exp Z` by unipotent factors. Block diagonal triangular factors multiply
Flensted-Jensen's coefficient by a character of their diagonal if the matrices involved are
accretive (`flenstedJensen_triangular_mul_mul_triangular`), so for small `Z` the coefficient is the
same at `ĝ` and at `exp Z` (`flenstedJensen_reducedExp`).

All norms of matrices are Frobenius norms, and `ε : n → ℤˣ` is a vector of signs. Notation:
* `principalMinor X p`, `coordProj p`: the principal minor `det_S X` and the diagonal projection for
  the set `S` of indices satisfying `p`.
* `blockDiagAlg ε`: the matrices that vanish at `(i, j)` whenever `ε i ≠ ε j`.
* `lowerMask ε o Z`: the matrix that keeps the entries `(i, j)` of `Z` with `o j < o i` and
  `ε i = ε j`.

## Relation to the literature

See `New.Appendix.DiscreteSeries.Periods` for related work.
-/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Matrix.Norms.Frobenius _root_.Complex _root_.ComplexConjugate _root_.ComplexOrder

namespace New.DiscreteSeries

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o : n → ℤ}
  {A B P Q X Y Z k u : Matrix n n ℂ} {δ ζ : ℝ} {p : n → Prop} [DecidablePred p]

/-! ### The size of one minor -/

/-- The square of `|det Y|` is at most `exp (tr (Yᴴ Y - 1))`; this trace is real. -/
lemma norm_det_sq_le_exp (Y : Matrix n n ℂ) :
    ‖Y.det‖ ^ 2 ≤ Real.exp (Yᴴ * Y - 1).trace.re := by
  -- Use `x ≤ exp (x - 1)` on the eigenvalues `x ≥ 0` of `Yᴴ Y`.
  have hY : (Yᴴ * Y).IsHermitian := isHermitian_conjTranspose_mul_self Y
  have nonneg : ∀ i, 0 ≤ hY.eigenvalues i := eigenvalues_conjTranspose_mul_self_nonneg Y
  have trace_eq : (Yᴴ * Y - 1).trace.re = ∑ i, (hY.eigenvalues i - 1) := by
    rw [trace_sub, hY.trace_eq_sum_eigenvalues]
    simp
  calc ‖Y.det‖ ^ 2 = ‖(Yᴴ * Y).det‖ := by
        rw [det_mul, det_conjTranspose, norm_mul, norm_star, sq]
    _ = ∏ i, hY.eigenvalues i := by
        simp [hY.det_eq_prod_eigenvalues, abs_of_nonneg (nonneg _)]
    _ ≤ ∏ i, Real.exp (hY.eigenvalues i - 1) :=
        prod_le_prod₀ (fun i _ ↦ nonneg i) fun i _ ↦ by
          linarith [Real.add_one_le_exp (hY.eigenvalues i - 1)]
    _ = Real.exp (Yᴴ * Y - 1).trace.re := by rw [trace_eq, Real.exp_sum]

/-- The principal minor of `X` on the indices satisfying `p` is `det (1 + P (X - 1))`, where `P` is
the diagonal projection to these indices. -/
lemma principalMinor_eq_det_coordProj (X : Matrix n n ℂ) (p : n → Prop) [DecidablePred p] :
    principalMinor X p = (1 + coordProj p * (X - 1)).det := by
  rw [principalMinor_eq_det, coordProj, sub_eq_add_neg, ← mul_neg, neg_sub]

/-- For a unitary matrix `k` and an orthogonal projection `P`, the crossing block
`M = (1 - P) k P` satisfies `Mᴴ M = P - P kᴴ P k P`. -/
lemma conjTranspose_mul_self_one_sub_mul_mul (hP : IsStarProjection P) (hk : kᴴ * k = 1) :
    ((1 - P) * k * P)ᴴ * ((1 - P) * k * P) = P - P * kᴴ * P * k * P := by
  have hPP : P * P = P := hP.isIdempotentElem
  have hP_adj : Pᴴ = P := hP.isSelfAdjoint
  simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hP_adj]
  linear_combination (norm := noncomm_ring) P * kᴴ * hPP * k * P + P * hk * P + hPP

/-- For a unitary matrix `k` and an orthogonal projection `P`, the Frobenius norms of the
commutator and of the block `(1 - P) k P` satisfy `‖[P, k]‖² = 2 ‖(1 - P) k P‖²`. -/
lemma norm_lie_sq_of_unitary (hP : IsStarProjection P) (hk : kᴴ * k = 1) :
    ‖⁅P, k⁆‖ ^ 2 = 2 * ‖(1 - P) * k * P‖ ^ 2 := by
  have hk' : k * kᴴ = 1 := mul_eq_one_symm hk
  have hPP : P * P = P := hP.isIdempotentElem
  have hP_adj : Pᴴ = P := hP.isSelfAdjoint
  -- Both sides are `2 (tr P - tr (P kᴴ P k))`.
  have lie_eq : ⁅P, k⁆ᴴ * ⁅P, k⁆ = kᴴ * (P * k) - kᴴ * (P * k * P) - P * kᴴ * P * k + P := by
    rw [Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hP_adj]
    linear_combination (norm := noncomm_ring) kᴴ * hPP * k + P * hk * P + hPP
  have trace_conj : (kᴴ * (P * k)).trace = P.trace := by
    rw [trace_mul_comm, mul_assoc, hk', mul_one]
  have trace_left : (kᴴ * (P * k * P)).trace = (P * kᴴ * P * k).trace := by
    simp only [← mul_assoc, trace_mul_comm _ P]
  have trace_right : (P * kᴴ * P * k * P).trace = (P * kᴴ * P * k).trace := by
    simp only [trace_mul_comm _ P, ← mul_assoc, hPP]
  have block_eq : ((1 - P) * k * P)ᴴ * ((1 - P) * k * P) = P - P * kᴴ * P * k * P :=
    conjTranspose_mul_self_one_sub_mul_mul hP hk
  rw [← ofReal_inj, ofReal_mul, ← trace_star_mul_self_eq_norm_sq,
    ← trace_star_mul_self_eq_norm_sq, lie_eq, block_eq]
  simp only [trace_add, trace_sub, trace_conj, trace_left, trace_right, ofReal_ofNat]
  ring

/-- Size of one minor: let `k` be a unitary matrix, `S` the set of indices satisfying `p`, and
`P = coordProj p` the diagonal projection to `S`. Then the principal minor of `k` on `S` satisfies
`|det_S k|² ≤ exp (-‖[P, k]‖² / 2)`. -/
theorem norm_principalMinor_sq_le_exp (p : n → Prop) [DecidablePred p] (hk : kᴴ * k = 1) :
    ‖principalMinor k p‖ ^ 2 ≤ Real.exp (-(‖⁅coordProj p, k⁆‖ ^ 2 / 2)) := by
  -- With `M = (1 - P) k P` and `Y = (1 - P) + P k P` we have `det_S k = det Y` and
  -- `Yᴴ Y = (1 - P) + P kᴴ P k P = 1 - Mᴴ M`, while `‖[P, k]‖² = 2 ‖M‖²`.
  have hP : IsStarProjection (coordProj p) := isStarProjection_coordProj p
  set P : Matrix n n ℂ := coordProj p
  have hPP : P * P = P := hP.isIdempotentElem
  let M : Matrix n n ℂ := (1 - P) * k * P
  let Y : Matrix n n ℂ := 1 - P + P * k * P
  have minor_eq : principalMinor k p = Y.det := by
    have Y_eq : Y = 1 + P * (k - 1) * P := by
      simp [Y, mul_sub, sub_mul, hPP, sub_add_eq_add_sub, add_sub_assoc]
    rw [principalMinor_eq_det_coordProj, Y_eq, det_one_add_mul_comm (P * (k - 1)), ← mul_assoc, hPP]
  have Y_sq : Yᴴ * Y = 1 - P + P * kᴴ * P * k * P := by
    simp [Y, hP.isSelfAdjoint.star_eq, ← star_eq_conjTranspose, add_mul, mul_add, mul_sub, sub_mul,
      ← mul_assoc, mul_assoc _ P P, hPP]
  have gram_eq : Yᴴ * Y - 1 = -(Mᴴ * M) := by
    rw [Y_sq, conjTranspose_mul_self_one_sub_mul_mul hP hk]
    abel
  calc ‖principalMinor k p‖ ^ 2 ≤ Real.exp (Yᴴ * Y - 1).trace.re := by
        rw [minor_eq]
        exact norm_det_sq_le_exp Y
    _ = Real.exp (-‖M‖ ^ 2) := by
        rw [gram_eq, trace_neg, trace_star_mul_self_eq_norm_sq, neg_re, ofReal_re]
    _ = Real.exp (-(‖⁅P, k⁆‖ ^ 2 / 2)) := by
        rw [norm_lie_sq_of_unitary hP hk, mul_div_cancel_left₀ _ two_ne_zero]

/-! ### Unipotent factors -/

/-- Let the integer vector `o` order the indices, and let the matrix `u` be strictly lower
triangular for this order, that is, its entry `(i, j)` vanishes whenever `o i ≤ o j`. Then at these
positions the entry of `exp u` is the entry of the identity matrix. In particular, the diagonal
entries of `exp u` are `1`. -/
lemma exp_apply_eq_one_apply_of_le (hu : ∀ i j : n, o i ≤ o j → u i j = 0) {i j : n}
    (hij : o i ≤ o j) :
    NormedSpace.exp u i j = (1 : Matrix n n ℂ) i j := by
  -- The positive powers of `u` are strictly triangular, so only the first term of the series stays.
  have pow_apply_eq_zero (m : ℕ) : ∀ a b : n, o a ≤ o b → (u ^ (m + 1)) a b = 0 := by
    induction m with
    | zero => simpa using hu
    | succ m ih =>
      intro a b hab
      rw [pow_succ, mul_apply]
      refine sum_eq_zero fun c _ ↦ ?_
      rcases le_total (o a) (o c) with hac | hca
      · rw [ih a c hac, zero_mul]
      · rw [hu c b (hca.trans hab), mul_zero]
  have entry_series : HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹ • u ^ m) i j)
      (NormedSpace.exp u i j) :=
    Pi.hasSum.1 (Pi.hasSum.1 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) u) i) j
  have higher_term : ∀ m ≠ 0, ((m.factorial : ℂ)⁻¹ • u ^ m) i j = 0
    | 0, hm => absurd rfl hm
    | m + 1, _ => by rw [Matrix.smul_apply, pow_apply_eq_zero m i j hij, smul_zero]
  simpa using entry_series.unique (hasSum_single 0 higher_term)

/-- The entry `(i, j)` of `exp (-u)` with `o i ≤ o j` is that of the identity matrix, where
`u = lowerMask ε o Z` keeps the entries `(i, j)` of `Z` with `ε i = ε j` and `o j < o i`. -/
lemma exp_neg_lowerMask_apply_of_le (ε : n → ℤˣ) (Z : Matrix n n ℂ) {i j : n} (hij : o i ≤ o j) :
    NormedSpace.exp (-lowerMask ε o Z) i j = (1 : Matrix n n ℂ) i j := by
  exact exp_apply_eq_one_apply_of_le (fun a b hab ↦ by simp [hab.not_gt]) hij

/-- The matrix `exp (-u)` is block diagonal for the signs `ε`, where `u = lowerMask ε o Z` keeps
the entries `(i, j)` of `Z` with `ε i = ε j` and `o j < o i`. -/
lemma exp_neg_lowerMask_mem_blockDiagAlg (ε : n → ℤˣ) (o : n → ℤ) (Z : Matrix n n ℂ) :
    NormedSpace.exp (-lowerMask ε o Z) ∈ blockDiagAlg ε := by
  have block : -lowerMask ε o Z ∈ blockDiagAlg ε :=
    mem_blockDiagAlg.2 fun i j hij ↦ by simp [hij]
  exact mem_blockDiagAlg_iff_commute.2 (mem_blockDiagAlg_iff_commute.1 block).exp_right

/-- The matrix `exp (-u)` is invertible and lower triangular for the order `o`
(`IsBorelMatrix (-o)`), where `u = lowerMask ε o Z` keeps the entries `(i, j)` of `Z` with
`ε i = ε j` and `o j < o i`. -/
lemma isBorelMatrix_exp_neg_lowerMask (ε : n → ℤˣ) (o : n → ℤ) (Z : Matrix n n ℂ) :
    IsBorelMatrix (-o) (NormedSpace.exp (-lowerMask ε o Z)) := by
  refine ⟨fun i j hij ↦ ?_, by simp [det_exp]⟩
  have lt : o i < o j := neg_lt_neg_iff.1 hij
  rw [exp_neg_lowerMask_apply_of_le ε Z lt.le, one_apply_ne (ne_of_apply_ne o lt.ne)]

/-- The product `diagChar w (exp (-u)) = ∏ i, exp (-u) i i ^ w i` over the diagonal entries of
`exp (-u)` is `1`, where `u = lowerMask ε o Z` keeps the entries `(i, j)` of `Z` with `ε i = ε j`
and `o j < o i`. -/
lemma diagChar_exp_neg_lowerMask (ε : n → ℤˣ) (o w : n → ℤ) (Z : Matrix n n ℂ) :
    diagChar w (NormedSpace.exp (-lowerMask ε o Z)) = 1 := by
  exact prod_eq_one fun i _ ↦ by
    rw [exp_neg_lowerMask_apply_of_le ε Z le_rfl, one_apply_eq, _root_.one_zpow]

/-- The matrix `ĝ = exp (-u) exp Z exp (-v)`, where `u = lowerMask ε (-o) Z` and
`v = lowerMask ε o Z` are the strictly lower and strictly upper triangular parts, in the order of
decreasing `o`, of the block diagonal (compact) part of `Z` for the signs `ε`. -/
noncomputable def reducedExp (ε : n → ℤˣ) (o : n → ℤ) (Z : Matrix n n ℂ) : Matrix n n ℂ :=
  NormedSpace.exp (-lowerMask ε (-o) Z) * NormedSpace.exp Z * NormedSpace.exp (-lowerMask ε o Z)

/-- Let `ĝ = reducedExp ε o Z = exp (-u) exp Z exp (-v)`, where `u = lowerMask ε (-o) Z` and
`v = lowerMask ε o Z` keep the entries of `Z` at equal signs that are strictly triangular in the
one or the other direction for the order `o`. Then `det ĝ = exp (tr Z)`, as `u` and `v` have trace
`0`. -/
lemma det_reducedExp : (reducedExp ε o Z).det = cexp Z.trace := by
  have trace_zero (c : n → ℤ) : (-lowerMask ε c Z).trace = 0 := by simp [trace]
  simp only [reducedExp, det_mul, det_exp, trace_zero, exp_zero, one_mul, mul_one]

/-- If `X` and `Y` are within `ρ` and `σ` of the identity in the Frobenius norm, then their product
is within `ρ σ + ρ + σ` of it. -/

lemma norm_mul_sub_one_le {ρ σ : ℝ} (hX : ‖X - 1‖ ≤ ρ) (hY : ‖Y - 1‖ ≤ σ) :
    ‖X * Y - 1‖ ≤ ρ * σ + ρ + σ := by
  rw [show X * Y - 1 = (X - 1) * (Y - 1) + (X - 1) + (Y - 1) by noncomm_ring]
  exact norm_add_le_of_le (norm_add_le_of_le (norm_mul_le_of_le hX hY) hX) hY

/-- Let `ε` be a vector of signs; a matrix is block diagonal if its entry `(i, j)` vanishes whenever
`ε i ≠ ε j`. Let the integer vector `l = 2λ : HCParam ε` be a doubled Harish-Chandra parameter of
gap `h`: its entries are distinct and congruent to `card n - 1` mod 2, and `|λ i - λ j| ≥ h`
whenever `ε i ≠ ε j`. Let `Z` have Frobenius norm at most `1 / 20`. Flensted-Jensen's coefficient
`l.flenstedJensen 1 z` is the integral of `|m_Λ k|² / m_{-λ-ρ} (kᴴ z k)` over the group `K` of
unitary block diagonal matrices `k`, divided by the integral of `|m_Λ k|²`. Here `m_w` is the
product of principal minors `weightMinors w`, `Λ` is the highest weight of the lowest `K`-type, `ρ`
is the half sum of the roots positive for `l`, and the argument `1` is the matrix `g` in the general
numerator `m_Λ (g k) conj (m_Λ k)`. This coefficient takes the same value at `z = exp Z` and at
`z = reducedExp ε l Z = exp (-u) exp Z exp (-v)`. Here `u = lowerMask ε (-l) Z` keeps the entries
`(i, j)` of `Z` with `ε i = ε j` and `l i < l j`, and `v = lowerMask ε l Z` keeps those with
`ε i = ε j` and `l j < l i`. -/
lemma flenstedJensen_reducedExp {ε : n → ℤˣ} {Z : Matrix n n ℂ} {h : ℕ} {l : HCParam ε}
    (hl : l.HasGap h) (hZ : ‖Z‖ ≤ 1 / 20) :
    l.flenstedJensen 1 (reducedExp ε l Z) = l.flenstedJensen 1 (NormedSpace.exp Z) := by
  -- The matrices `exp Z` and `b' * exp Z * b` are near `1`, hence accretive.
  have near {A : Matrix n n ℂ} (hA : ‖A‖ ≤ ‖Z‖) : ‖NormedSpace.exp A - 1‖ ≤ 1 / 10 :=
    calc ‖NormedSpace.exp A - 1‖ ≤ 2 * ‖A‖ := norm_exp_sub_one_le (by linarith)
      _ ≤ 1 / 10 := by linarith
  have near_tri (c : n → ℤ) : ‖NormedSpace.exp (-lowerMask ε c Z) - 1‖ ≤ 1 / 10 :=
    near ((norm_neg _).trans_le norm_entryMask_le)
  set b' : Matrix n n ℂ := NormedSpace.exp (-lowerMask ε (-l) Z)
  set b : Matrix n n ℂ := NormedSpace.exp (-lowerMask ε l Z)
  have near_exp : ‖NormedSpace.exp Z - 1‖ ≤ 1 / 10 := near le_rfl
  have near_left : ‖b' * NormedSpace.exp Z - 1‖ ≤ 1 / 4 :=
    (norm_mul_sub_one_le (near_tri (-l)) near_exp).trans (by norm_num)
  have near_both : ‖b' * NormedSpace.exp Z * b - 1‖ ≤ 1 / 2 :=
    (norm_mul_sub_one_le near_left (near_tri l)).trans (by norm_num)
  have accretive {A : Matrix n n ℂ} (hA : ‖A - 1‖ ≤ 1 / 2) : A.IsAccretive :=
    isAccretive_of_norm_sub_one_lt (hA.trans_lt (by norm_num))
  have hb'_mem : b' ∈ blockDiagAlg ε := exp_neg_lowerMask_mem_blockDiagAlg ε (-l) Z
  have hb'_tri : IsBorelMatrix l b' := by
    simpa only [neg_neg] using isBorelMatrix_exp_neg_lowerMask ε (-l) Z
  have hb'_char : diagChar l.lowestKType b' = 1 :=
    diagChar_exp_neg_lowerMask ε (-l) l.lowestKType Z
  have hb_mem : b ∈ blockDiagAlg ε := exp_neg_lowerMask_mem_blockDiagAlg ε l Z
  have hb_tri : IsBorelMatrix (-l) b := isBorelMatrix_exp_neg_lowerMask ε l Z
  have hb_char : diagChar l.lowestKType b = 1 := diagChar_exp_neg_lowerMask ε l l.lowestKType Z
  rw [reducedExp, flenstedJensen_triangular_mul_mul_triangular hl hb'_mem hb'_tri hb_mem hb_tri
    (accretive (near_exp.trans (by norm_num))) (accretive near_both), hb'_char, hb_char, one_mul,
    one_mul]

/-- The absolute value of an entry of a matrix is at most the Frobenius norm of the matrix. -/

lemma norm_apply_le (X : Matrix n n ℂ) (i j : n) : ‖X i j‖ ≤ ‖X‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq_eq_sum]
  exact (single_le_sum (fun b _ ↦ sq_nonneg ‖X i b‖) (mem_univ j)).trans
    (single_le_sum (fun a _ ↦ sum_nonneg fun b _ ↦ sq_nonneg ‖X a b‖) (mem_univ i))

/-- The entry `(i, j)` of the commutator of `X` with the diagonal projection to the indices
satisfying `p` has the norm of `X i j` if exactly one of `p i`, `p j` holds, else it is `0`. -/
lemma norm_lie_coordProj_apply (X : Matrix n n ℂ) (i j : n) :
    ‖⁅coordProj p, X⁆ i j‖ = if p i ↔ p j then 0 else ‖X i j‖ := by
  by_cases hi : p i <;> by_cases hj : p j <;> simp [coordProj, Ring.lie_def, hi, hj]

/-- Keeping only the entries `(i, j)` with `r i j`, by `entryMask r`, commutes with taking the
commutator with the diagonal projection `coordProj p`. -/
lemma lie_coordProj_entryMask (r : n → n → Prop) [DecidableRel r] :
    ⁅coordProj p, entryMask r X⁆ = entryMask r ⁅coordProj p, X⁆ := by
  ext i j
  by_cases hij : r i j <;> simp [coordProj, Ring.lie_def, hij]

/-- Conjugation by a unitary matrix `k` moves an orthogonal projection `P` by `‖[P, k]‖`. -/
lemma norm_conj_sub_eq (hP : IsStarProjection P) (hk : kᴴ * k = 1) :
    ‖k * P * kᴴ - P‖ = ‖⁅P, k⁆‖ := by
  have factor : k * P * kᴴ - P = -(k * ⁅P, k⁆ᴴ) := by
    rw [Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      show Pᴴ = P from hP.isSelfAdjoint]
    linear_combination (norm := noncomm_ring) mul_eq_one_symm hk * P
  rw [factor, norm_neg, frobenius_norm_mul_of_unitary hk, ← star_eq_conjTranspose, norm_star]

/-- Let `A`, `P`, `Q` be complex square matrices, with the Frobenius norm. If `‖A‖ ≤ δ`, the norm of
the commutator `[P, A]` grows by at most `2 δ ‖Q - P‖` when `Q` replaces `P`. -/
lemma norm_lie_le_add {A P Q : Matrix n n ℂ} {δ : ℝ} (hA : ‖A‖ ≤ δ) :
    ‖⁅Q, A⁆‖ ≤ ‖⁅P, A⁆‖ + 2 * δ * ‖Q - P‖ :=
  calc ‖⁅Q, A⁆‖ = ‖⁅P, A⁆ + ((Q - P) * A - A * (Q - P))‖ := by
        simp only [Ring.lie_def]
        congr 1
        noncomm_ring
    _ ≤ ‖⁅P, A⁆‖ + (‖Q - P‖ * δ + δ * ‖Q - P‖) :=
        norm_add_le_of_le le_rfl
          (norm_sub_le_of_le (norm_mul_le_of_le le_rfl hA) (norm_mul_le_of_le hA le_rfl))
    _ = ‖⁅P, A⁆‖ + 2 * δ * ‖Q - P‖ := by ring

/-- Let `k` be a unitary matrix and let `P = coordProj p` be the diagonal projection to the indices
satisfying `p`. The absolute values of the diagonal entries of `k P kᴴ - P` have sum at most
`‖[P, k]‖²`, the squared Frobenius norm of the commutator. -/
lemma sum_norm_conj_coordProj_sub_le {k : Matrix n n ℂ} {p : n → Prop} [DecidablePred p]
    (hk : kᴴ * k = 1) :
    ∑ a : n, ‖(k * coordProj p * kᴴ - coordProj p) a a‖ ≤ ‖⁅coordProj p, k⁆‖ ^ 2 := by
  have factor : k * coordProj p * kᴴ - coordProj p = -(⁅coordProj p, k⁆ * kᴴ) := by
    rw [Ring.lie_def]
    linear_combination (norm := noncomm_ring) coordProj p * mul_eq_one_symm hk
  -- An entry of `[P, k]` is `0` or has the norm of the entry of `k`.
  have entry (a b : n) : ‖⁅coordProj p, k⁆ a b * kᴴ b a‖ = ‖⁅coordProj p, k⁆ a b‖ ^ 2 := by
    rw [norm_mul, norm_lie_coordProj_apply, conjTranspose_apply, norm_star]
    split_ifs <;> simp [sq]
  rw [factor, frobenius_norm_sq_eq_sum]
  refine sum_le_sum fun a _ ↦ ?_
  rw [Matrix.neg_apply, norm_neg, mul_apply]
  exact norm_sum_le_of_le _ fun b _ ↦ (entry a b).le

/-- Let `o` be injective, let `k` be unitary and block diagonal for the signs `ε`, and let
`‖Z‖ ≤ δ` in the Frobenius norm. Let `P = coordProj p` be the diagonal projection to the indices
satisfying `p`, and let `u = lowerMask ε (-o) Z` and `v = lowerMask ε o Z` be the two strictly
triangular parts of `Z` inside the blocks of `ε`. Then the trace of `k P kᴴ (-u + Z - v)` differs
from the trace of `P Z` by at most `δ ‖[P, k]‖²`. -/
lemma norm_trace_conj_coordProj_mul_sub_le (ho : o.Injective) (hZ_le : ‖Z‖ ≤ δ) (hk : kᴴ * k = 1)
    (hk_mem : k ∈ blockDiagAlg ε) :
    ‖(k * coordProj p * kᴴ * (-lowerMask ε (-o) Z + Z + -lowerMask ε o Z)).trace -
        (coordProj p * Z).trace‖ ≤
      δ * ‖⁅coordProj p, k⁆‖ ^ 2 := by
  -- Inside the blocks `Z - u - v` is diagonal, and `Q = k P kᴴ` vanishes outside the blocks, so
  -- only the diagonal of `Q` matters.
  set Q : Matrix n n ℂ := k * coordProj p * kᴴ with hQ
  have Q_mem : Q ∈ blockDiagAlg ε := by
    rw [hQ, ← inv_eq_left_inv hk]
    exact mul_mem (mul_mem hk_mem (diagonal_mem_blockDiagAlg _)) (blockDiagAlg.inv_mem hk_mem)
  set W : Matrix n n ℂ := -lowerMask ε (-o) Z + Z + -lowerMask ε o Z with hW
  have off_diagonal (a b : n) (hab : b ≠ a) : Q a b * W b a = 0 := by
    by_cases hε : ε a = ε b
    · rcases lt_or_gt_of_ne (ho.ne hab) with lt | lt <;> simp [hW, hε, lt, lt.not_gt]
    · simp [mem_blockDiagAlg.1 Q_mem a b hε]
  have trace_Q : (Q * W).trace = ∑ a : n, Q a a * Z a a := by
    refine sum_congr rfl fun a _ ↦ ?_
    rw [diag_apply, mul_apply, Fintype.sum_eq_single a (off_diagonal a)]
    simp [hW]
  have trace_P : (coordProj p * Z).trace = ∑ a : n, coordProj p a a * Z a a := by
    simp [coordProj, trace]
  calc ‖(Q * W).trace - (coordProj p * Z).trace‖
      = ‖∑ a, (Q - coordProj p) a a * Z a a‖ := by
        simp only [trace_Q, trace_P, ← sum_sub_distrib, Matrix.sub_apply, sub_mul]
    _ ≤ ∑ a, ‖(Q - coordProj p) a a‖ * δ :=
        norm_sum_le_of_le _ fun a _ ↦
          norm_mul_le_of_le le_rfl ((norm_apply_le Z a a).trans hZ_le)
    _ ≤ δ * ‖⁅coordProj p, k⁆‖ ^ 2 := by
        grw [← sum_mul, sum_norm_conj_coordProj_sub_le hk, mul_comm]
        exact (norm_nonneg _).trans hZ_le

/-- Multiplication on the right by an orthogonal projection does not increase the Frobenius
norm. -/

lemma norm_mul_proj_le {ρ : ℝ} (hP : IsStarProjection P) (hX : ‖X‖ ≤ ρ) : ‖X * P‖ ≤ ρ := by
  rw [← norm_star, star_mul, hP.isSelfAdjoint.star_eq]
  exact norm_proj_mul_le hP (by rwa [norm_star])

/-- The block `P A (1 - P)` of a matrix `A`, which maps the kernel of an orthogonal projection `P`
to its range, has Frobenius norm at most that of the commutator `[P, A] = P A - A P`. -/
lemma norm_cross_le (hP : IsStarProjection P) : ‖P * A * (1 - P)‖ ≤ ‖⁅P, A⁆‖ := by
  have hPP : P * P = P := hP.isIdempotentElem
  rw [show P * A * (1 - P) = P * ⁅P, A⁆ by
    rw [Ring.lie_def]
    linear_combination (norm := noncomm_ring) -hPP * A]
  exact norm_proj_mul_le hP le_rfl

/-- For an orthogonal projection `P`, consider the block `P A (1 - P)` of a matrix `A`, which maps
the kernel of `P` to its range. If `‖A‖ ≤ δ` in the Frobenius norm, then these blocks for two
orthogonal projections `P` and `Q` differ in Frobenius norm by at most `2 δ ‖Q - P‖`. -/
lemma norm_cross_sub_le (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hA : ‖A‖ ≤ δ) :
    ‖Q * A * (1 - Q) - P * A * (1 - P)‖ ≤ 2 * δ * ‖Q - P‖ :=
  calc ‖Q * A * (1 - Q) - P * A * (1 - P)‖
      = ‖(Q - P) * A * (1 - Q) - P * A * (Q - P)‖ := by
        congr 1
        noncomm_ring
    _ ≤ ‖(Q - P) * A * (1 - Q)‖ + ‖P * A * (Q - P)‖ := norm_sub_le _ _
    _ ≤ ‖Q - P‖ * δ + δ * ‖Q - P‖ :=
        add_le_add (norm_mul_proj_le hQ.one_sub (norm_mul_le_of_le le_rfl hA))
          (norm_mul_le_of_le (norm_proj_mul_le hP hA) le_rfl)
    _ = 2 * δ * ‖Q - P‖ := by ring

/-- Let `P` and `Q` be orthogonal projections and let `A` and `B` be matrices with `‖A‖, ‖B‖ ≤ δ`
and `‖[P, A]‖, ‖[Q, B]‖ ≤ ζ`. Then `crossTrace Q A B = tr (Q A (1 - Q) B)` differs from
`crossTrace P A B` by at most `4 δ ‖Q - P‖ ζ`. -/
lemma norm_crossTrace_sub_le (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hA : ‖A‖ ≤ δ)
    (hB : ‖B‖ ≤ δ) (hPA : ‖⁅P, A⁆‖ ≤ ζ) (hQB : ‖⁅Q, B⁆‖ ≤ ζ) :
    ‖crossTrace Q A B - crossTrace P A B‖ ≤ 4 * δ * ‖Q - P‖ * ζ := by
  -- The term is the trace of `R A (1 - R)` times `(1 - R) B R`, for `R = P` or `R = Q`.
  have crossTrace_eq {R : Matrix n n ℂ} (hR : IsStarProjection R) :
      crossTrace R A B = (R * A * (1 - R) * ((1 - R) * B * (1 - (1 - R)))).trace := by
    rw [sub_sub_cancel, ← mul_assoc, trace_mul_comm _ R]
    simp only [← mul_assoc, hR.isIdempotentElem.eq, mul_assoc _ (1 - R) (1 - R),
      hR.one_sub.isIdempotentElem.eq, crossTrace]
  have second_le : ‖(1 - Q) * B * (1 - (1 - Q))‖ ≤ ζ := by
    have lie_one_sub : ⁅1 - Q, B⁆ = -⁅Q, B⁆ := by simp only [Ring.lie_def]; noncomm_ring
    grw [norm_cross_le hQ.one_sub, lie_one_sub, norm_neg, hQB]
  have second_move : ‖(1 - Q) * B * (1 - (1 - Q)) - (1 - P) * B * (1 - (1 - P))‖ ≤
      2 * δ * ‖Q - P‖ := by
    simpa only [sub_sub_sub_cancel_left, norm_sub_rev P] using
      norm_cross_sub_le hP.one_sub hQ.one_sub hB
  calc ‖crossTrace Q A B - crossTrace P A B‖
      = ‖((Q * A * (1 - Q) - P * A * (1 - P)) * ((1 - Q) * B * (1 - (1 - Q)))).trace +
          (P * A * (1 - P) *
            ((1 - Q) * B * (1 - (1 - Q)) - (1 - P) * B * (1 - (1 - P)))).trace‖ := by
        rw [crossTrace_eq hP, crossTrace_eq hQ, sub_mul (Q * A * (1 - Q)), trace_sub,
          mul_sub (P * A * (1 - P)), trace_sub, sub_add_sub_cancel]
    _ ≤ 2 * δ * ‖Q - P‖ * ζ + ζ * (2 * δ * ‖Q - P‖) :=
        norm_add_le_of_le (norm_trace_mul_le (norm_cross_sub_le hP hQ hA) second_le)
          (norm_trace_mul_le ((norm_cross_le hP).trans hPA) second_move)
    _ = 4 * δ * ‖Q - P‖ * ζ := by ring

/-- Let `P` and `Q` be orthogonal projections, and let `A₁`, `A₂`, `A₃` be matrices of Frobenius
norm at most `δ` whose commutators with `P` and with `Q` have Frobenius norm at most `ζ`. Then
`crossTraceSum Q A₁ A₂ A₃`, the sum of `tr (Q Aᵢ (1 - Q) Aⱼ)` over `i ≤ j` with the terms `i = j`
halved, differs from `crossTraceSum P A₁ A₂ A₃` by at most `18 δ ‖Q - P‖ ζ`, with `‖Q - P‖` the
Frobenius norm. -/
lemma norm_crossTraceSum_sub_le {A₁ A₂ A₃ : Matrix n n ℂ} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hA₁ : ‖A₁‖ ≤ δ) (hA₂ : ‖A₂‖ ≤ δ) (hA₃ : ‖A₃‖ ≤ δ)
    (hP₁ : ‖⁅P, A₁⁆‖ ≤ ζ) (hP₂ : ‖⁅P, A₂⁆‖ ≤ ζ) (hP₃ : ‖⁅P, A₃⁆‖ ≤ ζ)
    (hQ₁ : ‖⁅Q, A₁⁆‖ ≤ ζ) (hQ₂ : ‖⁅Q, A₂⁆‖ ≤ ζ) (hQ₃ : ‖⁅Q, A₃⁆‖ ≤ ζ) :
    ‖crossTraceSum Q A₁ A₂ A₃ - crossTraceSum P A₁ A₂ A₃‖ ≤ 18 * δ * ‖Q - P‖ * ζ := by
  let move (A B : Matrix n n ℂ) : ℂ := crossTrace Q A B - crossTrace P A B
  let bound : ℝ := 4 * δ * ‖Q - P‖ * ζ
  have move_le {A B : Matrix n n ℂ} (hA : ‖A‖ ≤ δ) (hB : ‖B‖ ≤ δ) (hPA : ‖⁅P, A⁆‖ ≤ ζ)
      (hQB : ‖⁅Q, B⁆‖ ≤ ζ) : ‖move A B‖ ≤ bound :=
    norm_crossTrace_sub_le hP hQ hA hB hPA hQB
  calc ‖crossTraceSum Q A₁ A₂ A₃ - crossTraceSum P A₁ A₂ A₃‖
      = ‖(move A₁ A₁ + move A₂ A₂ + move A₃ A₃) / 2 +
          move A₁ A₂ + move A₁ A₃ + move A₂ A₃‖ := by
        simp only [crossTraceSum, move]
        ring_nf
    _ ≤ (‖move A₁ A₁‖ + ‖move A₂ A₂‖ + ‖move A₃ A₃‖) / 2 +
          ‖move A₁ A₂‖ + ‖move A₁ A₃‖ + ‖move A₂ A₃‖ := by
        grw [norm_add_le, norm_add₃_le, norm_div, norm_add₃_le, Complex.norm_two]
    _ ≤ 9 / 2 * bound := by
        linarith [move_le hA₁ hA₁ hP₁ hQ₁, move_le hA₂ hA₂ hP₂ hQ₂, move_le hA₃ hA₃ hP₃ hQ₃,
          move_le hA₁ hA₂ hP₁ hQ₂, move_le hA₁ hA₃ hP₁ hQ₃, move_le hA₂ hA₃ hP₂ hQ₃]
    _ = 18 * δ * ‖Q - P‖ * ζ := by ring

/-- For the coordinate projection `P` onto the indices satisfying `p`, the trace
`crossTrace P A B = tr (P A (1 - P) B)` is the sum of `A i j * B j i` over `i` inside and `j`
outside the set. -/
lemma crossTrace_coordProj :
    crossTrace (coordProj p) A B =
      ∑ i : n, ∑ j : n, if p i ∧ ¬p j then A i j * B j i else 0 := by
  simp only [crossTrace, trace, diag_apply, mul_apply (M := coordProj p * A * (1 - coordProj p))]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases hi : p i <;> by_cases hj : p j <;> simp [coordProj, mul_sub, hi, hj]

/-- Let `P` be the coordinate projection onto the indices satisfying `p`. Passing from `Z` to
`-lowerMask ε o Z`, minus its strictly triangular part for the order `o` inside the blocks of `ε`,
does not increase the Frobenius norm of the commutator with `P`. -/
lemma norm_lie_coordProj_neg_lowerMask_le :
    ‖⁅coordProj p, -lowerMask ε o Z⁆‖ ≤ ‖⁅coordProj p, Z⁆‖ := by
  have lie_eq : ⁅coordProj p, -lowerMask ε o Z⁆ = -⁅coordProj p, lowerMask ε o Z⁆ := by
    simp only [Ring.lie_def, mul_neg, neg_mul, neg_sub']
  rw [lie_eq, norm_neg, lie_coordProj_entryMask]
  exact norm_entryMask_le

/-- Let `Z` lie in the Lie algebra of `U(J)`, where `J` is the diagonal matrix of the signs `ε`.
Then `Z` is skew-Hermitian on the entries at equal signs (the compact part) and Hermitian on the
entries at opposite signs (the noncompact part). -/
lemma apply_of_mem_unitaryLie (hZ : Z ∈ unitaryLie (signMatrix ε)) (i j : n) :
    Z i j = if ε i = ε j then -conj (Z j i) else conj (Z j i) := by
  have lie_eq : Zᴴ * signMatrix ε + signMatrix ε * Z = 0 := hZ
  have entry : conj (Z j i) * ε j + ε i * Z i j = 0 := by
    simpa [signMatrix] using congrFun₂ lie_eq i j
  refine mul_left_cancel₀ (Int.cast_ne_zero.2 (ε j).ne_zero : ((ε j : ℤ) : ℂ) ≠ 0) ?_
  split_ifs with hε
  · rw [hε] at entry
    linear_combination entry
  · rw [Int.units_ne_iff_eq_neg.1 hε, Units.val_neg, Int.cast_neg] at entry
    linear_combination -entry

/-- Let `Z` lie in the Lie algebra of `U(J)`, that is, `Zᴴ J + J Z = 0`, where `J = signMatrix ε` is
the diagonal matrix of the signs `ε`. Let `P = coordProj p` be the diagonal projection to the set
`S` of indices satisfying `p`. Then the squared Frobenius norm `‖[P, Z]‖²` of the commutator is
twice the sum of `|Z j i|²` over `i` in `S` and `j` outside `S`, because `|Z i j| = |Z j i|`. -/
lemma norm_lie_coordProj_sq_of_mem_unitaryLie {ε : n → ℤˣ} {Z : Matrix n n ℂ} {p : n → Prop}
    [DecidablePred p] (hZ : Z ∈ unitaryLie (signMatrix ε)) :
    ‖⁅coordProj p, Z⁆‖ ^ 2 = 2 * ∑ i : n, ∑ j : n, if p i ∧ ¬p j then ‖Z j i‖ ^ 2 else 0 := by
  have norm_swap (i j : n) : ‖Z i j‖ = ‖Z j i‖ := by
    rw [apply_of_mem_unitaryLie hZ i j]
    split_ifs <;> simp
  have entry (i j : n) : ‖⁅coordProj p, Z⁆ i j‖ ^ 2 =
      (if p j ∧ ¬p i then ‖Z i j‖ ^ 2 else 0) + if p i ∧ ¬p j then ‖Z j i‖ ^ 2 else 0 := by
    rw [norm_lie_coordProj_apply, norm_swap j i]
    by_cases hi : p i <;> by_cases hj : p j <;> simp [hi, hj]
  simp only [frobenius_norm_sq_eq_sum, entry, sum_add_distrib]
  rw [sum_comm, two_mul]

/-- Let `P = coordProj p` be the diagonal projection to the indices satisfying `p`, on which `o` is
smaller than on the other indices, and let `Z` lie in the Lie algebra of `U(J)`, where
`J = signMatrix ε` is the diagonal matrix of the signs `ε`. Let `(A₁, A₂, A₃) = (-u, Z, -v)`, where
`u = lowerMask ε (-o) Z` and `v = lowerMask ε o Z` are the two strictly triangular parts of `Z`
inside the blocks of `ε`. Then `crossTraceSum P A₁ A₂ A₃`, the sum of `tr (P Aᵢ (1 - P) Aⱼ)` over
`i ≤ j` with the terms `i = j` halved, is a quarter of the squared Frobenius norm of the
commutator `[P, Z]`. -/
lemma crossTraceSum_coordProj_eq (ho_lt : ∀ i j : n, p i → ¬p j → o i < o j)
    (hZ : Z ∈ unitaryLie (signMatrix ε)) :
    crossTraceSum (coordProj p) (-lowerMask ε (-o) Z) Z (-lowerMask ε o Z) =
      (‖⁅coordProj p, Z⁆‖ ^ 2 / 4 : ℝ) := by
  classical
  -- `compact` and `noncompact` are the squared norms of the entries of `Z` with row outside and
  -- column inside the set, at equal and at opposite signs. Each of the six terms is a combination
  -- of these two numbers.
  let part (q : n → n → Prop) : ℂ :=
    ∑ i : n, ∑ j : n, if p i ∧ ¬p j then (if q i j then (‖Z j i‖ : ℂ) ^ 2 else 0) else 0
  let compact : ℂ := part fun i j ↦ ε i = ε j
  let noncompact : ℂ := part fun i j ↦ ε i ≠ ε j
  have term {A B : Matrix n n ℂ} (c d : ℂ)
      (h_eq : ∀ i j : n, o i < o j → ε i = ε j → A i j * B j i = c * ‖Z j i‖ ^ 2)
      (h_ne : ∀ i j : n, ε i ≠ ε j → A i j * B j i = d * ‖Z j i‖ ^ 2) :
      crossTrace (coordProj p) A B = c * compact + d * noncompact := by
    simp only [crossTrace_coordProj, compact, noncompact, part, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    by_cases hij : p i ∧ ¬p j
    · by_cases hε : ε i = ε j <;> simp [hij, hε, h_eq i j (ho_lt i j hij.1 hij.2), h_ne i j]
    · simp [hij]
  have skew (i j : n) (hε : ε i = ε j) : Z i j * Z j i = -‖Z j i‖ ^ 2 := by
    rw [apply_of_mem_unitaryLie hZ i j, ite_eq_left hε, neg_mul, conj_mul']
  have hermitian (i j : n) (hε : ε i ≠ ε j) : Z i j * Z j i = ‖Z j i‖ ^ 2 := by
    rw [apply_of_mem_unitaryLie hZ i j, ite_eq_right hε, conj_mul']
  have term_self (c : n → ℤ) : crossTrace (coordProj p) (-lowerMask ε c Z) (-lowerMask ε c Z) =
      0 * compact + 0 * noncompact :=
    term 0 0 (fun i j _ _ ↦ by rcases le_total (c i) (c j) with le | le <;> simp [le.not_gt])
      fun i j hε ↦ by simp [hε]
  have term₂₂ : crossTrace (coordProj p) Z Z = -1 * compact + 1 * noncompact :=
    term (-1) 1 (fun i j _ hε ↦ by simp [skew i j hε]) fun i j hε ↦ by simp [hermitian i j hε]
  have term₁₂ : crossTrace (coordProj p) (-lowerMask ε (-o) Z) Z = 1 * compact + 0 * noncompact :=
    term 1 0 (fun i j lt hε ↦ by simp [lt, hε, skew i j hε]) fun i j hε ↦ by simp [hε]
  have term₂₃ : crossTrace (coordProj p) Z (-lowerMask ε o Z) = 1 * compact + 0 * noncompact :=
    term 1 0 (fun i j lt hε ↦ by simp [lt, hε, skew i j hε]) fun i j hε ↦ by simp [hε.symm]
  have term₁₃ : crossTrace (coordProj p) (-lowerMask ε (-o) Z) (-lowerMask ε o Z) =
      -1 * compact + 0 * noncompact :=
    term (-1) 0 (fun i j lt hε ↦ by simp [lt, hε, skew i j hε]) fun i j hε ↦ by simp [hε]
  have norm_sq_eq : ((‖⁅coordProj p, Z⁆‖ ^ 2 : ℝ) : ℂ) = 2 * (compact + noncompact) := by
    simp only [norm_lie_coordProj_sq_of_mem_unitaryLie hZ, compact, noncompact, part,
      ← sum_add_distrib, ofReal_mul, ofReal_sum]
    congr! 3 with i _ j _
    by_cases hε : ε i = ε j <;> simp [hε, apply_ite ofReal]
  rw [crossTraceSum, term_self, term_self, term₂₂, term₁₂, term₁₃, term₂₃, ofReal_div, norm_sq_eq,
    ofReal_ofNat]
  ring

/-- For a unitary matrix `k`, the principal minor of `kᴴ X k` on the indices satisfying `p` is
`det (1 + k P kᴴ (X - 1))`, where `P` is the coordinate projection onto these indices. -/
lemma principalMinor_conj_eq_det (hk : kᴴ * k = 1) :
    principalMinor (kᴴ * X * k) p = (1 + k * coordProj p * kᴴ * (X - 1)).det := by
  rw [principalMinor_eq_det_coordProj, mul_assoc k, mul_assoc k, det_one_add_mul_comm k]
  congr 1
  linear_combination (norm := noncomm_ring) coordProj p * hk

/-- For `δ, κ, ζ ≥ 0` and `ζ ≤ x + κ`, the error terms of
`exists_principalMinor_conj_reducedExp_eq_cexp` satisfy `δ κ² + 18 δ κ ζ + 10⁴ δ ζ² ≤ 10⁵ δ (x² +
κ²)`. -/
lemma mul_sq_add_add_le_mul_sq_add_sq {x κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (hζ : 0 ≤ ζ)
    (hζ_le : ζ ≤ x + κ) :
    δ * κ ^ 2 + 18 * δ * κ * ζ + 10 ^ 4 * δ * ζ ^ 2 ≤ 10 ^ 5 * δ * (x ^ 2 + κ ^ 2) :=
  calc δ * κ ^ 2 + 18 * δ * κ * ζ + 10 ^ 4 * δ * ζ ^ 2
      ≤ δ * κ ^ 2 + 18 * δ * κ * (x + κ) + 10 ^ 4 * δ * (x + κ) ^ 2 := by gcongr
    _ ≤ 10 ^ 5 * δ * (x ^ 2 + κ ^ 2) := by
        nlinarith [mul_nonneg hδ (sq_nonneg (x - κ)), mul_nonneg hδ (sq_nonneg x),
          mul_nonneg hδ (sq_nonneg κ)]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `o` be injective, let `S` be the set of indices satisfying `p`, on which `o` is smaller than
on the other indices, and let `P = coordProj p` be the coordinate projection onto `S`. Let `Z` lie
in the Lie algebra of `U(J)`, where `J = signMatrix ε` is the diagonal matrix of the signs `ε`, with
`‖Z‖ ≤ δ ≤ 1 / 20`, and let `k` be unitary and block diagonal for the signs `ε`. Then the principal
minor on `S` of `kᴴ ĝ k`, where `ĝ = reducedExp ε o Z = exp (-u) exp Z exp (-v)` for the two
strictly triangular parts `u`, `v` of `Z` inside the blocks of `ε`, is
`exp (tr (P Z) + ‖[P, Z]‖² / 4 + r)` with `‖r‖ ≤ 10⁵ δ (‖[P, Z]‖² + ‖[P, k]‖²)`. -/
theorem exists_principalMinor_conj_reducedExp_eq_cexp (ho : o.Injective)
    (ho_lt : ∀ i j : n, p i → ¬p j → o i < o j)
    (hZ : Z ∈ unitaryLie (signMatrix ε)) (hδ : δ ≤ 1 / 20) (hZ_le : ‖Z‖ ≤ δ) (hk : kᴴ * k = 1)
    (hk_mem : k ∈ blockDiagAlg ε) :
    ∃ r : ℂ, principalMinor (kᴴ * reducedExp ε o Z * k) p =
        cexp ((coordProj p * Z).trace + (‖⁅coordProj p, Z⁆‖ ^ 2 / 4 : ℝ) + r) ∧
      ‖r‖ ≤ 10 ^ 5 * δ * (‖⁅coordProj p, Z⁆‖ ^ 2 + ‖⁅coordProj p, k⁆‖ ^ 2) := by
  -- The minor is the determinant in `exists_det_one_add_proj_mul_eq_exp` for the three exponents
  -- `A₁`, `Z`, `A₃` of `ĝ` and `Q = k P kᴴ`, with `ζ = |[P, Z]| + 2 δ |[P, k]|`. The two sums in
  -- the exponent are compared with their values at `P` in place of `Q`.
  have hP : IsStarProjection (coordProj p) := isStarProjection_coordProj p
  set P : Matrix n n ℂ := coordProj p
  let Q : Matrix n n ℂ := k * P * kᴴ
  set x : ℝ := ‖⁅P, Z⁆‖
  set κ : ℝ := ‖⁅P, k⁆‖
  let ζ : ℝ := x + 2 * δ * κ
  let A₁ : Matrix n n ℂ := -lowerMask ε (-o) Z
  let A₃ : Matrix n n ℂ := -lowerMask ε o Z
  have hA₁ : ‖A₁‖ ≤ δ := (norm_neg _).trans_le (norm_entryMask_le.trans hZ_le)
  have hA₃ : ‖A₃‖ ≤ δ := (norm_neg _).trans_le (norm_entryMask_le.trans hZ_le)
  have hP₁ : ‖⁅P, A₁⁆‖ ≤ x := norm_lie_coordProj_neg_lowerMask_le
  have hP₃ : ‖⁅P, A₃⁆‖ ≤ x := norm_lie_coordProj_neg_lowerMask_le
  have hQ : IsStarProjection Q :=
    hP.map (Unitary.conjStarAlgAut ℂ _ ⟨k, hk, mul_eq_one_symm hk⟩)
  have hQP : ‖Q - P‖ = κ := norm_conj_sub_eq hP hk
  have hκ_nonneg : 0 ≤ κ := norm_nonneg _
  have hδ_nonneg : 0 ≤ δ := (norm_nonneg Z).trans hZ_le
  have hx_le : x ≤ ζ := le_add_of_nonneg_right (by positivity)
  have hζ_le : ζ ≤ x + κ := add_le_add_right (mul_le_of_le_one_left hκ_nonneg (by linarith)) x
  have lie_Q_le {A : Matrix n n ℂ} (hA : ‖A‖ ≤ δ) (hPA : ‖⁅P, A⁆‖ ≤ x) : ‖⁅Q, A⁆‖ ≤ ζ := by
    grw [norm_lie_le_add (P := P) hA, hPA, hQP]
  let second (R : Matrix n n ℂ) : ℂ := crossTraceSum R A₁ Z A₃
  obtain ⟨rest, det_eq, rest_le⟩ : ∃ rest : ℂ,
      (1 + Q * (NormedSpace.exp A₁ * NormedSpace.exp Z * NormedSpace.exp A₃ - 1)).det =
          cexp ((Q * (A₁ + Z + A₃)).trace + second Q + rest) ∧
        ‖rest‖ ≤ 10 ^ 4 * δ * ζ ^ 2 :=
    exists_det_one_add_proj_mul_eq_exp hQ hδ hA₁ hZ_le hA₃ (lie_Q_le hA₁ hP₁)
      (lie_Q_le hZ_le le_rfl) (lie_Q_le hA₃ hP₃)
  have first_le : ‖(Q * (A₁ + Z + A₃)).trace - (P * Z).trace‖ ≤ δ * κ ^ 2 :=
    norm_trace_conj_coordProj_mul_sub_le ho hZ_le hk hk_mem
  have second_eq : second P = (x ^ 2 / 4 : ℝ) := crossTraceSum_coordProj_eq ho_lt hZ
  have second_le : ‖second Q - second P‖ ≤ 18 * δ * κ * ζ := by
    rw [← hQP]
    exact norm_crossTraceSum_sub_le hP hQ hA₁ hZ_le hA₃ (hP₁.trans hx_le) hx_le
      (hP₃.trans hx_le) (lie_Q_le hA₁ hP₁) (lie_Q_le hZ_le le_rfl) (lie_Q_le hA₃ hP₃)
  refine ⟨((Q * (A₁ + Z + A₃)).trace - (P * Z).trace) + (second Q - second P) + rest, ?_, ?_⟩
  · rw [principalMinor_conj_eq_det hk, reducedExp, det_eq, ← second_eq]
    congr 1
    ring
  · calc ‖((Q * (A₁ + Z + A₃)).trace - (P * Z).trace) + (second Q - second P) + rest‖
        ≤ δ * κ ^ 2 + 18 * δ * κ * ζ + 10 ^ 4 * δ * ζ ^ 2 :=
          norm_add_le_of_le (norm_add_le_of_le first_le second_le) rest_le
      _ ≤ 10 ^ 5 * δ * (x ^ 2 + κ ^ 2) :=
          mul_sq_add_add_le_mul_sq_add_sq hδ_nonneg hκ_nonneg ((norm_nonneg _).trans hx_le) hζ_le

end New.DiscreteSeries
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.ExponentLattices
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lattices with prescribed orders, depth steps and the depth lemma

This file studies lattices with prescribed orders in W(C^♭) ⊗ L, for a lattice datum L over a
Kummer chart k with ring S = Λ⟦z⟧ ⊆ A_inf, coordinate z, p_a = φ^a(E), δ = zτ and Galois group Γ'.
Here τ = `tau` is the element [ε^{1/p}] − 1 of A_inf, `valueAt a μ` is μ ∘ φ^{−a} with values in
B_dR, and `hodgeFil n` is tⁿB_dR^+. `L.withOrders i c` consists of the x in the A_inf-span
`L.kisinLocAinf` at the letter i with `valueAt a μ x ∈ hodgeFil (c a u)` for all a, all u in
`L.jumpSet (i.stepBack a)` and all forms μ of type u at the letter `i.stepBack a`; such x are said
to have orders c at i. An element x of the Kisin module `L.kisinLoc` (all φ^a E inverted) has
depth n at p_a for a form μ if `valueAt a μ x` is a constant modulo `hodgeFil n`. Such an x at the
letter i has depth o a u at p_a for all a, all u in `L.jumpSet (i.stepBack a)` and all forms of
type u at `i.stepBack a` if and only if gx − x has orders o at i for every g in Γ'
(`New.Lift.KummerChart.JumpLattice.mem_invariantsMod_withOrders_iff`). The depth lemma gives an
operator p^c + υ ∑ (t_l − 1)/δ, with t_l in Γ', that sends elements of depth n to elements whose
value is a constant modulo `hodgeFil (n + 1)`.

## Main definitions and results

* `New.Lift.KummerChart.JumpLattice.withOrders`: the elements with orders at least c(a, u) at p_a
  on the jumps u.
* `New.Lift.KummerChart.JumpLattice.valueAt_mem_of_hodgeFil_le`: the gap rule, bounds for forms
  whose type need not be a jump.
* `New.Lift.KummerChart.JumpLattice.invariantsMod`: the x with gx − x in Q for all g in Γ'.
* `New.Lift.KummerChart.JumpLattice.mem_withOrders_improvedOrders`: an element with orders lo
  that is invariant modulo the elements with orders hi has the orders
  `New.Lift.KummerChart.JumpLattice.improvedOrders lo hi`.
* `New.Lift.KummerChart.JumpLattice.exists_valueAt_sub_mem_hodgeFil_succ`: the depth lemma, with c =
  `k.cost a n`.

Notions from other files:
* `New.Lift.KummerChart.galMonoid`: the group Γ' as a submonoid of `FrobGroup Γ` = ℤ × Γ, whose
  first factor is generated by the Frobenius `φ`.
* `New.Lift.thetaPhiInv`: the ring map θ ∘ φ^{−a} from A_inf to O_C, with kernel generated by p_a.
* `New.Lift.KummerChart.JumpLattice.kisinLocAinf`, `New.Lift.KummerChart.JumpLattice.kisinLoc`: the
  A_inf-module A_inf·𝒩 and the S-module 𝒩 in `L.Ambient` = W(C^♭) ⊗ L, where 𝒩 is the Kisin module
  with all p_a inverted (`New.Lift.KummerChart.JumpLattice.span_kisinLoc` shows that the first,
  defined as a saturation, is the span of the second).
* `New.Lift.KummerChart.JumpLattice.formsOfType`: the A_inf-linear maps `L.Ambient → B_dR` that are
  Γ'-equivariant on 1 ⊗ L and send its projection to the letter i into t^{−u}B_dR^+.
* `New.Lift.KummerChart.valueField`: the subfield `𝒦_a` of `B_dR` generated over
  `localFieldOf k.subgroup` by the images of `S_B = k.bicommutant ⊆ B⁺` and of `φ^{-a} S`.
* `New.Lift.KummerChart.Letter`: the units of the field with p^f elements. The letter `i.stepBack a`
  is the one whose p^a-th power is i, `L.letterPart i` is the part of `L.Ambient` on which the root
  of unity ζ of the coefficient ring acts as the Teichmüller lift of i, and `L.jumpSet i` is a
  finite set of integers, called the jumps at i, that contains the Hodge–Tate jumps of L above i.

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` for related work. See
`Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

section ExponentLattices

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.MulAction _root_.Pointwise _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.NeZero _root_.MulSemiringAction _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Algebra _root_.LinearMap

variable {p : ℕ} [P : ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  {O : Coeffs} {L : JumpLattice O} (a : ℕ) (i : Letter) (c : ℕ → ℤ → ℤ) {l : ℕ} {n u : ℤ}

/-! ### Steps in the Galois group of the chart and their costs -/

namespace JumpLattice

/-! ### Lattices with given orders -/

variable {a i c}
  {L' : JumpLattice O}
  {c' : ℕ → ℤ → ℤ}
  {μ : L.Functional}
  {x : L.Ambient}

@[simp]
lemma valueAt_zero : L.valueAt 0 μ x = μ x := by simp [valueAt]

/-! ### Divisibility of `g x - x` by `zTau` -/


/-! ### Frobenius, values and retractions -/

/-! ### The gap rule and depth -/

end JumpLattice

end New.Lift.KummerChart

end ExponentLattices

/-! ## Invariants modulo a submodule and the depth lemma -/

namespace New.Lift.KummerChart.JumpLattice

open _root_.GRHReadable.New.Period _root_.Submodule _root_.DistribSMul _root_.algebraMap

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O} {a : ℕ} {i : Letter} {n : ℤ} {x : L.Ambient}
  (Q : Submodule Ainf L.Ambient)

/-- The order `hi a u` where `0 < lo a u` and `min (hi a u) 0` elsewhere. An element with
orders `lo` that is invariant modulo the elements with orders `hi` has these orders
(`mem_withOrders_improvedOrders`). -/
@[simp]
abbrev improvedOrders (lo hi : ℕ → ℤ → ℤ) (a : ℕ) (u : ℤ) : ℤ :=
  min (hi a u) (if 0 < lo a u then hi a u else 0)

end New.Lift.KummerChart.JumpLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.HodgeExpansion
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Exponents of lattice elements in a Hodge basis and the length of one step on a line

Let `L` be a crystalline lattice over a Kummer chart `k` with prime `p` and residue degree
`f = k.f`. A letter is a unit of the field with `p ^ f` elements; it singles out some of the
embeddings of the coefficients into `ℂ_p`, and `i.stepBack a` is the letter `j` with `j^(p^a) = i`.
Take an element `x` of `L.kisinLocAinf` lying in the letter `i`. Then `x ∈ L.withOrders i c` says
the following: for every level `a : ℕ` and every form `μ` of a type `u ∈ L.jumpSet j` at the letter
`j = i.stepBack a`, the value `valueAt a μ x = μ (φ^(-a) x)` lies in `t^(c a u) B_dR⁺`. The file
shows how exponents behave under coordinates and Frobenius. It then shows that among sufficiently
many elements with given exponents some primitive `ℤ_[p]`-combination gains a step: it splits into
parts with raised exponents. The line `u` of a system `c` of exponents is the family `a ↦ c a u`.

## Main definitions and results

* `New.Lift.KummerChart.JumpLattice.mem_withOrders_stdOrders_iff`: the standard exponents
  `New.Lift.KummerChart.stdOrders l` cut out, at the letter, the span
  `New.Lift.KummerChart.JumpLattice.frobKisinAinf l`, the image of `L.kisinAinf` under `φ^l`.
  On the line `u` these exponents are `0` below level `l` and `-u` from level `l` on.
* `New.Lift.KummerChart.JumpLattice.prod_frobEUnit_zpow_smul_mem_kisinLoc_and_withOrders_iff`:
  for a product `F` of integer powers of the `φ^a(E)`, the module `F` times the `S`-span of the
  image under `φ^l` of the Kisin module `L.kisinModule` is cut out in `L.kisinLoc`, at the letter,
  by the standard exponents raised by those of `F`.
* `New.Lift.KummerChart.JumpLattice.wittPairing_mem_withOrders`: exponents add under an
  equivariant bilinear map of lattices.
* `New.Lift.KummerChart.JumpLattice.raiseOrder`, `New.Lift.KummerChart.JumpLattice.raiseOrdersAt`:
  the system of exponents `o` with the single value `o a u`, or all values at the level `a`, raised
  by one.
* `New.Lift.KummerChart.JumpLattice.exists_sum_smul_mem_locKisinPart_sup`: let the chart be
  unramified and the jump `u` of multiplicity at most `n` at the letter `b` steps before `l`. Let
  `o b u < o b v` on the lines `v < u` in `L.jumpSet (l.stepBack b)`. Then any `k.f * n + 1`
  elements of `L.kisinLoc` with exponents `o` at the letter `l` have a `ℤ_[p]`-combination with one
  coefficient `1` that is the sum of two elements of `L.kisinLoc`: one with all exponents at level
  `0` raised by one, and one with the exponent at level `b` on the line `u` raised by one.

Notions from other files:
* `JumpLattice O`: a finite free `O`-module `L` with a crystalline action and, for each letter `i`,
  a finite set `L.jumpSet i` that holds its jumps. `L.Ambient` is `W(C^♭) ⊗ L`, and `L.Functional`
  is the type of `A_inf`-linear maps `L.Ambient → B_dR`.
* `L.forms`, `L.formsOfType i u`: the functionals that are `Γ'`-equivariant on `1 ⊗ L`, and those
  among them that send the letter-`i` projection of `1 ⊗ L` into `t^(-u) B_dR⁺`.
* `L.ainfLattice` is the `A_inf`-span of `1 ⊗ L`. `L.kisinAinf` consists of the `x` in
  `A_inf[1/τ] ⊗ L` with `μ (φ^n x) ∈ B_dR⁺` for all forms `μ` and all `n ≥ 1`, and
  `L.kisinLocAinf` is its saturation by the elements `k.frobE a = φ^a(E)`.
* `saturateBy M P`: the elements that some member of the submonoid `M` multiplies into `P`.

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` and `New.Congruences.Lifting.CupOrthogonalityBounds` for
related work. For sources see `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

noncomputable section

namespace New.Lift.KummerChart.JumpLattice

/-! ## Standard exponents, Frobenius on exponents, and additivity of exponents -/

section HodgeExpansion

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.Matrix _root_.Matrix

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : Coeffs}
  {L A C : JumpLattice O}

section StandardExponents

variable {l a : ℕ} {i : k.Letter} {n : ℤ} {μ : L.Functional} {c : ℕ → ℤ → ℤ}
  {x : L.Ambient} {b : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier}

/-- The family of exponents `c` shifted by `l` levels: the value at `(a, u)` is `n` for `a < l` and
`c (a - l) u` for `a ≥ l`. -/
@[simp]
abbrev shiftedOrders (l : ℕ) (n : ℤ) (c : ℕ → ℤ → ℤ) (a : ℕ) (u : ℤ) : ℤ :=
  if a < l then n else c (a - l) u

/-! ### The standard exponents -/

end StandardExponents

/-! ### Exponents add -/

end HodgeExpansion

/-!
## The length of one step on one line of exponents

`New.Lift.KummerChart.JumpLattice.withOrders l o` is the module of elements at the letter `l`
with exponent at least `o a v` at every level `a` on every line `v`.
-/

section OneStepGain

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.IsDiscreteValuationRing _root_.Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O}

/-- The system of exponents obtained from `o` by raising the single value `o a u` by 1. -/
@[grind]
def raiseOrder (o : ℕ → ℤ → ℤ) (a : ℕ) (u : ℤ) (b : ℕ) (v : ℤ) : ℤ :=
  o b v + if b = a ∧ v = u then 1 else 0

/-- The system of exponents obtained from `o` by raising all values `o a v` at level `a` by 1. -/
@[grind]
def raiseOrdersAt (o : ℕ → ℤ → ℤ) (a : ℕ) (b : ℕ) (v : ℤ) : ℤ :=
  o b v + if b = a then 1 else 0

end OneStepGain

end New.Lift.KummerChart.JumpLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.SidePoints
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Jump windows, the gap condition and points of the sides of a Kummer chart

This file defines windows of integers in which the jumps of lattices in a Kummer chart are required
to lie. It defines the gap condition that `p` divides no non-zero integer near 0, `b` or `-b`, and
it bounds sums of `p`-adic valuations over two windows. For one side it defines deep elements of
the extension, operators of a given cost and points of the extension over constants, and moves
points by Frobenius. It also defines pairings of sides and the standard points, stops and rule
bound used by the walk.

## Main definitions and results

* `New.Lift.KummerChart.PairingSide.pointsOver`: points of the extension over `p ^ e c`, with
  orders and a depth.
* `New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_killsCokernel`,
  `New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_costs`: points exist, and their depth can
  be raised at a cost in powers of `p`.

Notions from other files:
* `New.Lift.KummerChart.Letter`: the letters of a Kummer chart, that is, the multiplicative group of
  the field with p^f elements in O^♭.
* `New.Lift.KummerChart.PairingSide`: lattices Y and C with an O-linear map `cocycleMap` from C to
  the crystalline cocycles of Y, and for each letter a finite set of jumps that contains 0.
* `New.Lift.Pairing`: a pairing of Y and L modulo p^m, that is, an O-linear ψ: Y ⊗ L → O(1) with
  gψ − ψ = p^m c(g) for a crystalline cocycle c, and a Z_p-linear f: O → Z_p.
* `New.Lift.Pairing.IsSafe`: the pair (w, y) is safe for κ if p^κ times the pairing of the first
  components of w and y lies in the image of W(𝔪^♭).

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` for related work.
-/

noncomputable section

/-! ## Low and far windows of jumps, the gap condition, valuation sums -/

section Windows

open _root_.GRHReadable.Finset _root_.Finset _root_.Int _root_.Finset.Int

namespace New.Lift

/-- The system of orders that is `-u` on the line `u` at every level `a`, raised by `t` at the
level `0`. -/
@[grind] def raisedOrdersAtZero (t : ℤ) (a : ℕ) (u : ℤ) : ℤ := (if a = 0 then t else 0) - u

end New.Lift

end Windows

/-!
## Points of a side and safe-move criteria for pairings

A side `S` (`New.Lift.KummerChart.PairingSide`) is a lattice `Y` with crystalline cocycles indexed
by a lattice `C`. These cocycles define the extension `S.extensionLattice` of the trivial lattice
`S.trivialLattice` by `S.kerLattice` (that is, `Y`). All of these are taken over `W(C^♭)` and cut
into letters `i`.

`L.withOrders i o` holds the elements at the letter `i` with orders at least `o a u` (`a` stands for
the prime `φ ^ a E`, `u` is a jump), `i.stepBack a` is the letter `a` steps before `i`, `k.zTauUnit`
is `z τ`, and `k.galMonoid` is the group `Γ'` of the chart.

The invariant forms `L.forms` are the `Ainf`-linear maps `μ` from `W(C^♭) ⊗ L` to `BdR` that are
`Γ'`-equivariant on `1 ⊗ L`. Such a form has type `u` at a letter if it sends the part of `1 ⊗ L` at
that letter into `hodgeFil (-u)`, where `hodgeFil n` is `tⁿ B_dR⁺`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Levels
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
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

variable {F}

/-- For a < ϱ, the measure `F.floorQuadricMeasure a.castSucc` on the quadric h(v, v) = 0 of V_a can
be computed in the basis `floorIndexEnum a`. It is the image, under extension by zero, of the
measure `quadricMeasure` with parameter 0 of a hyperbolic plane plus the form `upperGram (a + 1)` on
the higher floors. -/
lemma floorQuadricMeasure_castSucc_eq_map (a : Fin 𝔰.ϱ) :
    F.floorQuadricMeasure a.castSucc =
      (quadricMeasure (upperGram (T := T) (a + 1)) 0).map
        (inclMatrix A (floorIndexEnum a) *ᵥ ·) := by
  -- Disintegrations of `floorVolume a` along `h(v, v)` are unique, and both sides are the member
  -- at `h(e_a, e_a) = 0` of such a disintegration.
  let E : Matrix 𝔰.BesselIndex (Fin 2 ⊕ {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}) A :=
    inclMatrix A (floorIndexEnum a)
  have h_left : Eᴴ * E = 1 := by
    simpa [submatrix_one _ (floorIndexEnum_injective a)] using
      gram_inclMatrix (A := A) (floorIndexEnum a) 1
  have h_vol : volume.map (E *ᵥ ·) = floorVolume a.castSucc :=
    map_inclMatrix_eq_floorVolume _ (floorIndexEnum_injective a) (mem_range_floorIndexEnum a)
  have h_herm : (upperGram (T := T) (a + 1)).IsHermitian :=
    IsHermitian.submatrix IsHermitianUnit.conjTranspose_eq _
  have h_dis :
      IsDisintegration (volume.map (E *ᵥ ·)) T.splitGram fun β : skewAdjoint A ↦
        (quadricMeasure (upperGram (T := T) (a + 1)) β).map (E *ᵥ ·) :=
    (isDisintegration_quadricMeasure (T := upperGram (T := T) (a + 1)) h_herm).map
      (gram_inclMatrix_floorIndexEnum a) h_left
  have h_zero :
      skewUnitMul (T.splitGram (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.castSucc)) = 0 := by
    ext
    simp
  rw [← h_zero]
  exact (F.isDisintegration_floorVolume _ h_vol).unique h_dis

/-- Let f be the b-th vector of the frame (e_0, …, e_{ϱ-1}, z) = `𝔰.besselFrame`. The map
`orbitPoint b`, σ ↦ σ⁻¹ f, carries the measure `F.floorMeasure b` on the isometries fixing the basis
vectors of floor below b to the measure `F.floorQuadricMeasure b` on the quadric h(v, v) = h(f, f)
in the span of the other basis vectors. -/
lemma measurePreserving_orbitPoint {F : PlaceData ι T m} (b : Fin 𝔰.n) :
    MeasurePreserving (orbitPoint b) (F.floorMeasure b) (F.floorQuadricMeasure b) := by
  refine ⟨by fun_prop, b.lastCases (by simp [floorMeasure, map_orbitPoint_topFloorMeasure]) fun a ↦
               ?_⟩
  -- Below floor ϱ, integrate a test function `Φ` in the flat chart `χ` of the quadric. A chart
  -- point is the value of `orbitPoint` at a point of the big cell, the inverse of `floorWeyl a t`
  -- times a Heisenberg element.
  refine ext_of_lintegral _ fun Φ hΦ ↦ ?_
  let V : Type := {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A
  let χ (t : A) (u : V) (β : skewAdjoint A) : 𝔰.BesselIndex → A :=
    inclMatrix A (floorIndexEnum a) *ᵥ flatChart (upperGram (T := T) (a + 1)) 0 ((t, u), β)
  set d : ℕ := 𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)) with hd
  -- both integrals are iterated integrals over `t`, the higher floors and the skew elements
  have h_floor : ∫⁻ v, Φ v ∂(F.floorMeasure a.castSucc).map (orbitPoint a.castSucc) =
      ∫⁻ t : A, modulus t ^ d * ∫⁻ u : V, ∫⁻ β : skewAdjoint A,
        Φ (orbitPoint a.castSucc ((floorWeyl a t : T.G)⁻¹ * heisenbergElem a (u, β)))
          ∂P.skewMeasure := by
    -- `fun_prop` has to unfold the measurable space that `volume` carries
    simp (disch := with_unfolding_all fun_prop) [floorMeasure, heisenbergMeasure, lintegral_map,
      mconv, lintegral_prod, lintegral_withDensity_eq_lintegral_mul, hd, V]
  have h_quadric : ∫⁻ v, Φ v ∂F.floorQuadricMeasure a.castSucc =
      ∫⁻ t : A, ∫⁻ u : V, ∫⁻ β : skewAdjoint A, Φ (χ t u β) ∂P.skewMeasure := by
    rw [floorQuadricMeasure_castSucc_eq_map]
    simp (disch := with_unfolding_all fun_prop)
      [lintegral_map, lintegral_prod, volume_eq_prod, χ, V]
  rw [h_floor, h_quadric]
  refine lintegral_congr_of_ae_imp ae_isUnit ?_
  rintro _ ⟨t, rfl⟩
  calc _ = modulus t.val ^ d *
        ∫⁻ u : V, ∫⁻ β : skewAdjoint A, Φ (χ t (t.val • u) β) ∂P.skewMeasure := by
        -- `orbitPoint` inverts, and the inverse of `heisenbergElem a (u, β)` has parameters
        -- `(-u, c - β)` with `c` independent of `β`; both substitutions keep the measure
        rw [← lintegral_neg_eq_self]
        refine congrArg _ (lintegral_congr fun u ↦ ?_)
        let v : 𝔰.BesselIndex → A := inclMatrix A (↑) *ᵥ (-u)
        let c : skewAdjoint A := skewPart (element * star v ⬝ᵥ T.splitGram *ᵥ v)
        have h_point (β : skewAdjoint A) :
            orbitPoint a.castSucc ((floorWeyl a t.val : T.G)⁻¹ * heisenbergElem a (-u, β)) =
              χ t (t.val • u) (c - β) := by
          refine .trans ?_ (inclMatrix_mulVec_flatChart_eq_heisenbergElem_mulVec a t u (c - β)).symm
          rw [mulVec_mulVec]
          simp [orbitPoint, heisenbergElem_inv, c, v]
        simp only [h_point]
        exact lintegral_sub_left_eq_self (fun β : skewAdjoint A ↦ Φ (χ t (t.val • u) β)) c
    _ = ∫⁻ u : V, ∫⁻ β : skewAdjoint A, Φ (χ t u β) ∂P.skewMeasure := by
      -- scaling the higher floors by `t` has modulus `modulus t` to the power of their dimension
      have h_scale : (volume : Measure V).map (t.val • ·) = (modulus t.val ^ d)⁻¹ • volume := by
        simpa [↓card_subtype_succ_le_floorOf_eq, smul_mulVec] using
          map_mulVec_volume _ (t.val • (1 : Matrix {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} _ A))
            (by simp [t.isUnit.pow])
      rw [eq_comm, lintegral_eq_mul_lintegral_map h_scale (by simp) (by simp),
        lintegral_map (by fun_prop) (by fun_prop)]

end PlaceData

end LevelGauge

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Correlations
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- The integral over the σ in floor j of the modulus of the correlation of σ g and σ y from floor
j + 1 on. -/
def pivotL1Norm : ℝ≥0∞ :=
  ∫⁻ σ : T.G, ‖F.partialCorrelation (j + 1) k (σ * g) (σ * y)‖ₑ ∂F.floorMeasure j

end PlaceData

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

/-- If g is near at i (an element of `partialUnitriangularGroup i` moves it into `F.boxSet`), it is
near at every j ≤ i, since these groups decrease with i. -/
lemma IsNear.anti (h_near : F.IsNear i g) (hji : j ≤ i) : F.IsNear j g := by
  obtain ⟨ξ, hξ, h_box⟩ : ∃ ξ ∈ partialUnitriangularGroup i, ξ * g ∈ F.boxSet := h_near
  exact ⟨ξ, partialUnitriangularGroup_anti hji hξ, h_box⟩

/-- If x lies in G^(j) = `floorGroup j` and x g is near at some i ≥ j (an element of
`partialUnitriangularGroup i` moves it into `F.boxSet`), then g is near at j. -/
lemma IsNear.of_floorGroup_mul (h_near : F.IsNear i (x * g)) (hx : x ∈ floorGroup j)
    (hji : j ≤ i := by first | rfl | lia) :
    F.IsNear j g :=
  (isNear_mul_iff (mem_partialUnitriangularGroup_of_mem_floorGroup hx)).mp (h_near.anti hji)

end PlaceData

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Densities
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- W is a Bessel function of frequency η: bounded, measurable, with W(ux) = ψ(η σ(u))W(x) for u in
𝖴 = `T.besselU`, where σ(u) = `simpleRootSum u` is the superdiagonal sum of the frame block. -/
structure Place.IsBessel (η : Aˣ) : Prop extends IsBoundedMeasurable W where
  /-- Left translation by u in the Bessel unipotent group multiplies W by
  ψ(η · `simpleRootSum u`). -/
  map_unipotent_mul : ∀ u ∈ T.besselU, ∀ x : T.G, W (u * x) = ψ (η * simpleRootSum u) • W x

/-- W is a cut Bessel function for the place datum: Bessel of frequency `F.levelUnit⁻¹`, and zero at
x unless ux lies in the box `F.boxSet` for some u in 𝖴 = `T.besselU`. -/
structure PlaceData.IsCut : Prop extends P.IsBessel W F.levelUnit⁻¹ where
  /-- W vanishes off the translates of the box `F.boxSet` by the Bessel unipotent group. -/
  exists_mul_mem_box : ∀ {x : T.G}, W x ≠ 0 → ∃ u ∈ T.besselU, u * x ∈ F.boxSet

/-- At the position `x`: the correlation from floor `j` on (`F.partialCorrelation j`) of the kernel
⟨W y, W y'⟩ at the points `g`, `g x`, times the conjugate of that of the kernel ⟨W y, W (d y')⟩ at
`w⁻¹ g`, `w⁻¹ g x`. -/
def PlaceData.partialCorrelationProduct (d w g : T.G) : ℂ :=
  F.partialCorrelation j (frameCorrelation W 1) g (g * x) *
    conj (F.partialCorrelation j (frameCorrelation W d) (w⁻¹ * g) (w⁻¹ * g * x))

end

variable {j p q W x}

/-- The elements of the unitary group whose matrix entries have size `j` for the gauge `Γ` form a
compact set. -/
lemma Gauge.isCompact_hasMatrixSize {j : ℕ} (Γ : Gauge F) :
    IsCompact {y : T.G | Γ.HasMatrixSize j (y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A)} :=
  isClosedEmbedding_unitary_coe.isCompact_preimage (Γ.isCompact_ofSize _).matrix

/-- A cut Bessel function `W` vanishes off the points near at `j`, for every `j`: if `W x ≠ 0`, then
`u x` lies in the box `F.boxSet` for some `u` in `partialUnitriangularGroup j`. -/
theorem PlaceData.IsCut.isNear_of_ne_zero (hk : F.IsCut W) (h : W x ≠ 0) : F.IsNear j x := by
  obtain ⟨u, hu, hu_box⟩ : ∃ u ∈ T.besselU, u * x ∈ F.boxSet := hk.exists_mul_mem_box h
  exact ⟨u, mem_partialUnitriangularGroup_of_mem_besselU hu, hu_box⟩

/-- Compact support of the orbital integrals, with a bound. Let W be a cut Bessel function, p a head
of length ϱ for the gauge Γ, with Weyl element w_p = `weylElem 𝔰.ϱ p`, and x in
G^(ϱ) = `floorGroup 𝔰.ϱ`. If W(y) ≠ 0 and W((w_p x)⁻¹y) ≠ 0, then the entries of y have size 60 n²,
where n = `𝔰.n` = ϱ + 1: the unipotent factors that move the two points into the box are solved from
the minors of the head. -/
theorem Gauge.hasMatrixSize_of_ne_zero {p : ℕ → Aˣ} {W : T.G → EuclideanSpace ℂ I} {x : T.G}
    (Γ : Gauge F) (hW : F.IsCut W) {y : T.G} (hp : Γ.IsHead 𝔰.ϱ p) (hx_top : x ∈ floorGroup 𝔰.ϱ)
    (hy : W y ≠ 0) (hy' : W ((weylElem 𝔰.ϱ p * x)⁻¹ * y) ≠ 0) :
    Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) := by
  obtain ⟨u, hu, hu_box⟩ : ∃ u ∈ T.besselU, u * y ∈ F.boxSet := hW.exists_mul_mem_box hy
  -- The factor `x⁻¹` lies in `floorGroup 𝔰.ϱ`, so it does not affect nearness at the floor `𝔰.ϱ`.
  have h_near_mul : F.IsNear 𝔰.ϱ (x⁻¹ * ((weylElem 𝔰.ϱ p)⁻¹ * y)) := by
    simpa [mul_assoc] using hW.isNear_of_ne_zero hy'
  have h_near : F.IsNear 𝔰.ϱ ((weylElem 𝔰.ϱ p)⁻¹ * y) :=
    h_near_mul.of_floorGroup_mul (inv_mem hx_top)
  have hu_below : u ∈ unipotentBelow 𝔰.ϱ := (unipotentBelow_eq_besselU .refl).ge hu
  have hu_unitri : u ∈ partialUnitriangularGroup 𝔰.ϱ :=
    mem_partialUnitriangularGroup_of_mem_besselU hu
  obtain ⟨hy_size, -⟩ :=
    Size.hasMatrixSize_of_isHead Γ.hasMatrixSize_boxSet .refl h_near ⟨hu_unitri, hu_box⟩ hp hu_below
  exact hy_size

end New.Floors

end
end GRHReadable
end


