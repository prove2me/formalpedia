-- Prove2me | Definitions.hex_35.hex_71.Def_GRHReadableT083
-- name    : GRHReadableT083
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:27:10.806419+00:00
-- url     : https://prove2.me/theorems/3571b487-af8b-557b-861c-95c4ad968653
-- title:
--   Definitions bundle GRHReadableT083 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 93 declarations of that development: 20 definitions, 5 inductive types or structures, 2 instances and 66 theorems. The definitions and types are `GRHReadable.New.DiscreteModule.torsion`, `GRHReadable.New.Filling.Agrees`, `GRHReadable.New.Filling.amplitude`, `GRHReadable.New.Filling.amplitudeMajorant`, `GRHReadable.New.Filling.amplitudeSum`, `GRHReadable.New.Filling.tailScale`, `GRHReadable.New.Filling.termsOfLink`, `GRHReadable.New.GaloisRep.IsSplitPrimeToDisc`, `GRHReadable.New.HasHeckePolyAt`, `GRHReadable.New.HasQuadSubfield`, `GRHReadable.New.IsEigenform`, `GRHReadable.New.IsStep`, `GRHReadable.New.Lift.Chart.IsPeriodBasis`, `GRHReadable.New.Lift.Chart.IsPeriodMatrix`, `GRHReadable.New.Lift.Chart.IsPeriodMatrixOf`, `GRHReadable.New.Lift.Chart.frobeniusConj`, `GRHReadable.New.Lift.Chart.natCongruentSet`, `GRHReadable.New.Period.HasInvariantColumns`, `GRHReadable.New.Period.frobTwist`, `GRHReadable.New.Period.matrixAction`, `GRHReadable.New.PiMatrix`, `GRHReadable.New.Variety.MarkedTriple`, `GRHReadable.New.jumps`, `GRHReadable.New.mostFrobeniiAt`, `GRHReadable.New.pairedDetProd`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Witt.IwasawaDecomposition`, `Lib.ClassField.Global.Chebotarev`, `Lib.ClassField.GreenbergWiles.RelationsModL`, `Lib.DiscreteSeries.Bruhat.ComplexPlace`, `Lib.DiscreteSeries.FlenstedJensen.FlagDensities`, `Lib.GLn.SchurModule.GramMatrix`, `Lib.GaloisRep.BaseChange.CommutingHeckeFamilies`, `Lib.GaloisRep.Main.Defs`, `Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations`, `Lib.General.LinearAlgebra.MatrixNormBounds`, `Lib.PadicHodge.Crystalline.HodgeTateJumps`, `Lib.PadicHodge.Kisin.PeriodMatrixBasis`, `Lib.PadicHodge.Kisin.PeriodMatrixFrame`, `Lib.PadicHodge.RadiusLemma`, `Lib.Shimura.HeckeTower.HeckeData`, `Lib.Weil.Construction.ProductsAndTransport`, `Lib.Weil.MixedModel.IsotropicSplitting`, `Lib.Weil.Unramified.HeckeGL`, `New.Spanning.Frames.Densities`, `New.Spanning.Frames.Depth`, `New.Spanning.Frames.Gains`, `New.Spanning.Frames.QuadricPlancherel`, `New.Spanning.Unfolding.BesselLevelStructure`, `New.Spanning.Unfolding.Setup`.
--
--   **Imports.** It imports the bundles `GRHReadableT060`, `GRHReadableT061`, `GRHReadableT062`, `GRHReadableT063`, `GRHReadableT064`, `GRHReadableT065`, `GRHReadableT066` and `GRHReadableT067` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT097`, `GRHReadableT098`, `GRHReadableT099`, `GRHReadableT100`, `GRHReadableT101`, `GRHReadableT105` and `GRHReadableT106`; the statements `GRHReadable.New.Filling.hasSum_amplitudeSum_of_cutoff` and `GRHReadable.New.RelationSetting.exists_hasFewCocycles_torsion`.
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
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.IsotropicSplitting
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasGaussianIntegralMatrixHMulRealCastCardSumUniv _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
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

variable {E : Type*} [Field E] [CMType E] {n n₁ : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ} {g : G E s} {V₁ : Space E n₁ s₁} {V : Space E n s}
  [WeilData E] {n₀ p q : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) {a : Matrix p p (𝔸 E)}
  (c : Matrix n₀ p (𝔸 E)) (b : Matrix p p (𝔸 E))

namespace Space.Splitting

/-! ### Adelic frames and dual coordinates -/

/-! ### The Levi subgroup, and composition of splittings -/

/-! ### The unipotent radical and the Levi decomposition -/

/-! ### The law of the mixed model, and adapted points -/

variable (g : G E s) (t : GL p (𝔸 E))

/-! ### Rational elements -/

attribute [local simp] _root_.GRHReadable.New.Space.Splitting.conjTranspose_coord
attribute [local simp] _root_.GRHReadable.New.Space.Splitting.levi
attribute [local simp] _root_.GRHReadable.New.Space.Splitting.radicalElement
attribute [local simp↓] _root_.GRHReadable.New.Space.Splitting.radicalElement_mul
/-- The rational points of the unipotent radical are cocompact. For a splitting `D` of `V` over
`V₀` along an isotropic subspace of any rank, there is a compact set `K` such that every element
`D.radicalElement c b` of the radical is moved into `K` by left multiplication with some
`D.radicalElement y z` that lies in the group `V.Γ` of rational points. -/
lemma exists_isCompact_rat_mul_radicalElement_mem (D : V.Splitting V₀ p) :
    ∃ K : Set (G E s), IsCompact K ∧
      ∀ (c : Matrix n₀ p (𝔸 E)) (b : Matrix p p (𝔸 E)),
        ∃ (y : Matrix n₀ p (𝔸 E)) (z : Matrix p p (𝔸 E)),
          D.radicalElement y z ∈ V.Γ ∧ D.radicalElement y z * D.radicalElement c b ∈ K := by
  -- Move first `c`, then `b`, into a compact set by rational matrices; `D.radicalElement y z` lies
  -- in `V.Γ` when `V₀.x * y` and `z` are rational.
  obtain ⟨C, hC, h_coverC⟩ : ∃ C : Set (Matrix n₀ p (𝔸 E)), IsCompact C ∧
      ∀ x : Matrix n₀ p (𝔸 E), ∃ γ ∈ ratMatrices E n₀ p, γ + x ∈ C :=
    IsCovolOneLattice.exists_compact_cover (ratMatrices E n₀ p)
  obtain ⟨B, hB, h_coverB⟩ : ∃ B : Set (Matrix p p (𝔸 E)), IsCompact B ∧
      ∀ x : Matrix p p (𝔸 E), ∃ γ ∈ ratMatrices E p p, γ + x ∈ B :=
    IsCovolOneLattice.exists_compact_cover (ratMatrices E p p)
  let φ (x : Matrix n₀ p (𝔸 E) × Matrix p p (𝔸 E)) : G E s :=
    D.radicalElement (V₀.x⁻¹.val * x.fst) x.snd
  refine ⟨φ '' C ×ˢ B, (hC.prod hB).image (by fun_prop), fun c b ↦ ?_⟩
  obtain ⟨γ, ⟨y₀, hy₀⟩, h_memC⟩ : ∃ γ ∈ ratMatrices E n₀ p, γ + V₀.x.val * c ∈ C := h_coverC _
  obtain rfl : y₀.map toAdele = γ := hy₀
  let y : Matrix n₀ p (𝔸 E) := V₀.x⁻¹.val * y₀.map toAdele
  obtain ⟨z, hz, h_memB⟩ : ∃ z ∈ ratMatrices E p p,
      z + (toAdele (j : E) • yᴴ * stdForm E s₀ * c + b) ∈ B := h_coverB _
  refine ⟨y, z, D.radicalElement_mem_Gamma y₀ hz, (_, _), ⟨h_memC, h_memB⟩, ?_⟩
  -- The parameters of the product are those that were moved into `C` and `B`.
  have h_first : V₀.x⁻¹.val * (y₀.map toAdele + V₀.x.val * c) = y + c := by
    simp [y, Matrix.mul_add]
  simp only [φ, h_first, radicalElement_mul, add_assoc]

end Space.Splitting

end New

end Splitting

/-! ## Two opposite parabolic subgroups generate the group of a split space -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Witt.IwasawaDecomposition
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

/-! ## Existence of splittings of isotropic frames -/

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

/-! ### The centre of the radical -/

/-- If `g` acts on the isotropic frame k of the splitting by the matrix `c`, that is `g k = k c`,
then conjugation by `g` carries the element 1 + k(M − Mᴴ)kᴴε of the centre of the radical to the
element given by `c * M * cᴴ`. -/
lemma mul_radicalCentre {g : G E s} {c : Matrix p p (𝔸 E)} (h : H.ActsOnFrame g c)
    (M : Matrix p p (𝔸 E)) :
    g * H.radicalCentre M = H.radicalCentre (c * M * cᴴ) * g := by
  -- As `g` preserves the form, `g k = k c` gives the adjoint relation `cᴴ lCoord g = lCoord`.
  have h_adj : cᴴ * (H.lCoord * g.adeleMatrix) = H.lCoord :=
    calc cᴴ * (H.lCoord * g.adeleMatrix)
        = (H.kAdelic * c)ᴴ * stdForm E s * g.adeleMatrix := by
          simp only [lCoord, conjTranspose_mul, Matrix.mul_assoc]
      _ = H.kAdelicᴴ * (g.adeleMatrixᴴ * stdForm E s * g.adeleMatrix) := by
          rw [← h, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = H.lCoord := by rw [g.conjTranspose_adeleMatrix_mul_stdForm_mul_adeleMatrix, lCoord]
  -- With `N = M - Mᴴ`, both sides have the matrix `g + k c N lCoord` (`adeleMatrix_radicalCentre`).
  apply G.ext_adeleMatrix
  simp [← g.adeleMatrix.mul_assoc, h, h_adj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_add, Matrix.add_mul]

/-! ### The Iwasawa decomposition -/

end New.Space.Splitting

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.Chebotarev
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Chebotarev: Frobenii at primes of degree one in every nonempty open set

The qualitative form of Chebotarev's theorem used in the proof: `New.chebotarev`. It is reduced to a
cyclic extension, where it follows from the second inequality `New.second_inequality`.

Notions from other files:
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsPlaceOver`: `IsPlaceOver A v` says that the valuation subring `A` of `Ω` lies over the
  prime `v` of `K`: an integer of `K` is in the maximal ideal of `A` exactly when it lies in `v`.

## Relation to the literature

Known result: Chebotarev's density theorem, existence form. Only existence is proved, namely that
Frobenius elements at primes of degree one outside a finite set are dense in the absolute Galois
group, and no density value is given. Source: J. S. Milne, Class Field Theory, VIII 7.4 (Deuring's
reduction); Stevenhagen–Lenstra, Chebotarëv and his density theorem, Math. Intelligencer 18 (1996).
-/

open _root_.QuotientGroup _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New _root_.GRHReadable.New.QZChar _root_.GRHReadable.Nat _root_.Nat

/-- Chebotarev's theorem, existence form (no density is given). Let `W` be a nonempty open subset of
the absolute Galois group `Gal(Ω/K)` of the number field `K`, and `S` a finite set of finite places
of `K`. Then (a) some place `v ∉ S` has prime norm `v.q` (the size of its residue field), with a
place `A` of `Ω` over it (a valuation subring, `New.IsPlaceOver`); (b) some arithmetic Frobenius
at `A` for `v.q` lies in `W`; (c) every arithmetic Frobenius at `A` for `v.q` lies in `W`. -/
lemma New.chebotarev {K : Type} [Field K] [NumberField K] [Algebra K Ω] {W : Set Gal(Ω/K)}
    (hW : IsOpen W) (hW_ne : W.Nonempty) {S : Set (FinPlace K)} (hS : S.Finite) :
    -- (a)
    ∃ v : FinPlace K, v ∉ S ∧
      v.q.Prime ∧
      ∃ A : ClosurePlace,
        IsPlaceOver A v ∧
        -- (b)
        ∃ σ ∈ W,
          IsFrob A v.q σ ∧
          -- (c)
          ∀ τ : Gal(Ω/K), IsFrob A v.q τ → τ ∈ W := by
  -- Take `g ∈ W`, an open normal `U` with `g U ⊆ W`, and the fixed field `L` of `H = ⟨g⟩ U`. Over
  -- `L` the extension cut out by `U` is cyclic, and the second inequality gives primes `w` of `L`
  -- of prime norm whose Frobenius is `g` modulo `U`. The prime of `K` below `w` has the same norm.
  obtain ⟨g, hg_mem⟩ : ∃ g : Gal(Ω/K), g ∈ W := hW_ne
  have h_one_mem : (1 : Gal(Ω/K)) ∈ (fun x : Gal(Ω/K) ↦ g * x) ⁻¹' W := by simpa using hg_mem
  obtain ⟨⟨U, hU_normal⟩, hU : ∀ x ∈ U.toSubgroup, g * x ∈ W⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (hW.preimage (continuous_const_mul g)) h_one_mem
  let H : Subgroup Gal(Ω/K) := zpowers g ⊔ U.toSubgroup
  have hH_open : Fact H.IsOpen := ⟨isOpen_mono le_sup_right U.isOpen'⟩
  let L : IntermediateField K Ω := fixedFieldOf H
  let g' : H := ⟨g, mem_sup_left (mem_zpowers g)⟩
  -- `H / U` is a quotient of `⟨g⟩`, so `U` is the kernel of a character `χ` of `H`.
  have h_cyclic : IsCyclic (H ⧸ U.toSubgroup.subgroupOf H) := by
    -- By the second isomorphism theorem, `H / U` is isomorphic to `⟨g⟩ / (⟨g⟩ ∩ U)`.
    have h_quot : IsCyclic (zpowers g ⧸ U.toSubgroup.subgroupOf (zpowers g)) :=
      isCyclic_of_surjective _ (mk'_surjective _)
    exact (quotientInfEquivProdNormalQuotient (zpowers g) U.toSubgroup).isCyclic.mp h_quot
  obtain ⟨χ, hχ⟩ : ∃ χ : QZChar H, ker χ = U.toSubgroup.subgroupOf H :=
    exists_ker_eq_of_isCyclic ⟨_, H.subgroupOf_isOpen _ U.isOpen'⟩ h_cyclic
  obtain ⟨a, ha⟩ : ∃ a : (𝔸f L)ˣ, artinMap H a = mk g' := artinMap_surjective H (mk g')
  -- The kernel of `χ ∘ artinMap` is open and holds the totally positive elements and the norms from
  -- the field cut out by `χ`. By the last part of the second inequality
  -- (`frequently_prime_uniformizer_div_mem_of_adeleNorm_mem`), `ϖ_w a` lies in it for infinitely
  -- many `w` of prime norm (`ϖ_w` is the uniformiser idele at `w`).
  have h_ker_open : ((abelianLift χ).comp (artinMap H)).ker.IsOpen :=
    continuous_iff_forall_isOpen_ker_comp.mp continuous_artinMap χ
  have h_ker_pos (x : Lˣ) (hx : IsTotallyPositive x.val) :
      principalIdele x ∈ ((abelianLift χ).comp (artinMap H)).ker := by
    simp [artinMap_principalIdele_eq_one_of_isTotallyPositive hx]
  have h_often : ∃ᶠ w : FinPlace L in .cofinite, w.q.Prime ∧
      locIdele w (uniformizer w) / a⁻¹ ∈ ((abelianLift χ).comp (artinMap H)).ker :=
    frequently_prime_uniformizer_div_mem_of_adeleNorm_mem _ h_ker_open h_ker_pos
      abelianLift_artinMap_adeleNorm a⁻¹
  -- Almost all `w` lie over a prime of `K` outside `S` at which all inertia groups lie in `U`; take
  -- one of them with `ϖ_w a ∈ ker (χ ∘ artinMap)`.
  have h_almost : ∀ᶠ w : FinPlace L in .cofinite, w.below K ∉ S ∧
      ∀ A : ClosurePlace, IsPlaceOver A (w.below K) → inertiaGroup Gal(Ω/K) A ≤ U.toSubgroup :=
    tendsto_place_comap_cofinite (algebraMap K L)
      (hS.eventually_cofinite_notMem.and (finite_ramified U.isOpen'))
  obtain ⟨w, ⟨hw_prime, hw_ker⟩, hw_notMem, hw_unram⟩ := (h_often.and_eventually h_almost).exists
  have hA : IsPlaceOver (placeOver w) (w.below K) := w.isPlaceOver_placeOver.isPlaceOver_below
  have h_norm : w.q = (w.below K).q := by
    -- `w.q` is a power of the norm below, with the inertia degree as exponent; as `w.q` is a
    -- prime, the exponent is one.
    have h_pow : (w.below K).q ^ w.asIdeal.inertiaDeg (NumberField.RingOfIntegers K) = w.q :=
      (w.below K).asIdeal.absNorm_pow_inertiaDeg w.asIdeal
    rw [← h_pow] at hw_prime ⊢
    rw [Nat.Prime.eq_one_of_pow hw_prime, pow_one]
  -- The symbol of `ϖ_w` is the inverse of a Frobenius `σ`, so `χ σ = χ g` and `g⁻¹ σ ∈ U`.
  obtain ⟨σ, hσ, hσ_art⟩ :=
    w.isPlaceOver_placeOver.exists_isFrob_localArtin_eq_inv (Γ := H) (v_uniformizer w)
  have h_symbol : artinAt H w (uniformizer w) = ↑σ⁻¹ :=
    w.isPlaceOver_placeOver.artinAt_eq_of_localArtin_eq hσ_art
  have hσg : (χ : H → QZ) σ = (χ : H → QZ) g' := by
    simpa [h_symbol, inv_mul_eq_one, ha] using hw_ker
  have hσU : g⁻¹ * σ ∈ U.toSubgroup := hχ.le ((toHom χ).eq_iff.mp hσg)
  rw [h_norm] at hσ hw_prime
  have hσ_frob : IsFrob (placeOver w) (w.below K).q ((σ : H) : Gal(Ω/K)) := hσ
  -- Any other Frobenius differs from `σ` by inertia, which lies in `U`.
  have h_all (τ : Gal(Ω/K)) (hτ : IsFrob (placeOver w) (w.below K).q τ) : τ ∈ W := by
    have h_inert : ((σ : H) : Gal(Ω/K))⁻¹ * τ ∈ inertiaGroup Gal(Ω/K) (placeOver w) :=
      hσ_frob.inv_mul_mem_inertiaGroup hτ
    have h_mem : g * (g⁻¹ * σ * (((σ : H) : Gal(Ω/K))⁻¹ * τ)) ∈ W :=
      hU _ (mul_mem hσU (hw_unram _ hA h_inert))
    simpa using h_mem
  exact ⟨w.below K, hw_notMem, hw_prime, placeOver w, hA, ((σ : H) : Gal(Ω/K)), h_all _ hσ_frob,
    hσ_frob, h_all⟩
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.RelationsModL
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Relations modulo ℓ

A lower bound for the number of reductions modulo `ℓ` of the relations off a finite set `T` of
primes, for a module whose submodule of points killed by `ℓ` has order `ℓ`. Here the forms on the
points killed by `ℓ` are lifted to relations, and the cocycles killed by `ℓ` are bounded by the
count for `M[ℓ]`.

* `New.RelationSetting.reductions`: the reductions modulo `ℓ` of the relations off `T`.
* `New.RelationSetting.exists_pow_le_card_reductions`: the lower bound for their number.

Notions from other files:
* `New.RelationSetting`: a module `M` over `Gal(Ω/K)`, where `Ω` is the fixed algebraic closure in
  which the number field `K` is embedded (`EmbeddedNumberField K`), unramified outside a finite set
  `S` of primes and with trivial complex conjugations, with a chosen place `D.place v` above each
  prime `v`, with local conditions at `S` on its decomposition group that contain the coboundaries,
  and an open normal subgroup `U` that fixes `M` and the `m`-th roots of unity;
* `New.RelationSetting.cocycles`: the cocycles that satisfy the local conditions, vanish at complex
  conjugations and are unramified outside `S` and a given set of primes;
* `New.RelationSetting.relations`: the functions, supported on `U`, with values in the characters of
  `M`, that have the properties of restrictions of dual cocycles; those off `T` satisfy the
  reciprocity law with the cocycles ramified at finitely many split primes outside `T`;
* `New.IsLargeLevel.SplitPlaces`: a family of primes prime to the level that split in the field of
  an open normal subgroup, with places above them and Frobenius elements.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` for sources.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DiscreteModule _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup

/-- The submodule `M[ℓ]` of the points killed by `ℓ`. -/
abbrev DiscreteModule.torsion {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    (M : DiscreteModule R G) (ℓ : ℕ) : DiscreteModule R G :=
  M.submodule (ℓ • LinearMap.id).ker fun g a (h : ℓ • a = 0) ↦
    show ℓ • M.ρ g a = 0 by rw [← map_nsmul, h, map_zero]

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.ComplexPlace
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- For `1 < ‖c‖` the boost `w = cellChart 𝔰 ϱ c` has `h(z, w z) = c`: this is the entry at
(`top`, `top`) of the matrix `realFrameGram` of products of the frame with its translate by `w`,
`top` being the position of `z`. -/
lemma realFrameGram_cellChart {c : ℂ} (hc : 1 < ‖c‖) :
    realFrameGram (cellChart 𝔰 𝔰.ϱ c) 𝔰.top 𝔰.top = c := by
  simp [cellChart_top_of_one_le hc.le, cellBoost, U.of, middleGram, splitGram, frameGram,
    Matrix.mul_apply]

/-! ### The top floor: Cartan decomposition and the hyperboloid -/

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.FlagDensities
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrals of densities over unitary groups and over the flag variety of `K_ℂ`

We study integrals over unitary groups `G = U(diag ε)` (`New.USign ε`) of functions that are
continuous on invertible matrices and transform under triangular matrices by the modulus character.
Here `New.IsBorelMatrix o b` says that `b` is invertible and upper triangular for the order `o`, `B`
denotes these triangular matrices, `New.diagChar (New.twoRho o _) b = ∏ i, b i i ^ (2ρ) i`, and `o`
is assumed injective. Integrals of such functions over `G` become integrals over an open part of
`U(n)`, and their integral over `U(n)` is invariant under left translation by invertible matrices.
As a consequence, a continuous function on the invertible block diagonal matrices `K_ℂ` that obeys
the same rule block by block has an integral over `K` that is invariant under `K_ℂ`.

## Main definitions and results

* `New.openOrbit`: the set `G B` of products of an element of `G` and a triangular matrix.
* `New.IsFlagDensity`: the transformation rule under triangular matrices.
* `New.integral_mul_left_eq_setIntegral_openOrbit`: the integral over `G` of a translate
  `F (x * g)` equals the integral over the part of `U(n)` in `x G B`.
* `New.integral_unitary_mul_left_of_density`: the integral over `U(n)` of such a function is
  invariant under left translation by an invertible matrix.
* `New.integral_haarK_mul_left_of_density`: the same for densities on `K_ℂ`, integrated over `K`.

Notions from other files:
* `New.USign ε`: the unitary group `U(J)` of the diagonal matrix of signs `J = New.signMatrix ε`.
* `New.twoRho l r`: the sum of the roots selected by `r` that are positive for `l`; its `i`-th entry
  is `#{j | r i j ∧ l j < l i} - #{j | r i j ∧ l i < l j}`.
* `New.lowerLiePart ε 1 o 2⁻¹`: the projection `X ↦ N - J Nᴴ J` to the Lie algebra of `U(J)`, where
  `N` is the part of `X` below the diagonal plus half its diagonal. `New.skewOfReal y` is the
  skew-Hermitian matrix with real coordinates `y`; `New.skewCoords` reads them back (real plus
  imaginary part over `√2` off the diagonal).
* `New.maxCompactU ε`, `New.haarK ε`: the group `K` of the elements of `U(J)` that commute with `J`,
  and its Haar measure of mass one.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Character.FormalDegree` and
`Lib.DiscreteSeries.FlenstedJensen.PsiKTypes` for sources.
-/

namespace New

/-!
## The open orbit of U(p,q) on flags and change of variables

* `New.lintegral_openOrbit_le`: an inequality between integrals over two unitary groups, each
  restricted to a translate of an open orbit.

The inequality holds for any two signatures, so using it both ways gives an equality.
-/

/-!
## Integrals of densities over unitary groups

Both directions of the inequality `New.lintegral_openOrbit_le` give an integral formula for complex
valued densities on the flags of `GL n ℂ`.
-/

section UnitaryIntegrals

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex _root_.ComplexOrder _root_.Matrix.Norms.L2Operator _root_.LinearMap _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.U

variable {n : Type} [Fintype n] [DecidableEq n] {o : n → ℤ}

/-- Let `o` be injective and `F` a density on flags that is continuous on `GL n ℂ`. Then `F` is
integrable on `U(diag ε)`. -/
lemma integrable_haar_of_isFlagDensity (ho : o.Injective) (ε : n → ℤˣ) {F : Matrix n n ℂ → ℂ}
    (hF_density : IsFlagDensity o F) (hF_cont : Continuous fun y : GL n ℂ ↦ F y) :
    Integrable fun g : USign ε ↦ F g := by
  simpa using integrable_mul_left_of_isFlagDensity ho ε hF_density hF_cont 1

/-- Let `G = U(diag ε)`, let `o` be injective, `B` its triangular group and `F` a density on flags
that is continuous on `GL n ℂ`. Then the integral of `F` over `G` is its integral over the part of
`U(n)` in `openOrbit ε o = G B`. Both groups carry their Haar measure `volume`, which in Cayley's
chart has density `cayleyDensity (signMatrix ε) / volU (card n)`, the same rule for every `ε`. -/
lemma integral_haar_eq_setIntegral_openOrbit (ho : o.Injective) (ε : n → ℤˣ) {F : Matrix n n ℂ → ℂ}
    (hF_density : IsFlagDensity o F) (hF_cont : Continuous fun y : GL n ℂ ↦ F y) :
    ∫ g : USign ε, F g =
      ∫ k in {k : USign (1 : n → ℤˣ) | (k : Matrix n n ℂ) ∈ openOrbit ε o}, F k := by
  simpa using integral_mul_left_eq_setIntegral_openOrbit ho ε hF_density hF_cont 1

/-- Let `o` be injective and `F` a density on flags that is continuous on `GL n ℂ`. Then `F` is
integrable on `U(diag ε)`, and its integral is the integral over `U(n)` less the integral over the
part of `U(n)` outside `openOrbit ε o`. -/
lemma integral_eq_sub_setIntegral_compl_openOrbit (ho : o.Injective) (ε : n → ℤˣ)
    {F : Matrix n n ℂ → ℂ}
    (hF_density : IsFlagDensity o F) (hF_cont : Continuous fun y : GL n ℂ ↦ F y) :
    Integrable (fun g : USign ε ↦ F g) ∧
    ∫ g : USign ε, F g = (∫ k : USign (1 : n → ℤˣ), F k) -
      ∫ k in {k : USign (1 : n → ℤˣ) | (k : Matrix n n ℂ) ∈ openOrbit ε o}ᶜ, F k := by
  have h_meas : MeasurableSet {k : USign (1 : n → ℤˣ) | (k : Matrix n n ℂ) ∈ openOrbit ε o} :=
    ((isOpen_openOrbit ε o).preimage (by fun_prop)).measurableSet
  refine ⟨integrable_haar_of_isFlagDensity ho ε hF_density hF_cont, ?_⟩
  rw [integral_haar_eq_setIntegral_openOrbit ho ε hF_density hF_cont, eq_sub_iff_add_eq,
    integral_add_compl h_meas (integrable_haar_of_isFlagDensity ho 1 hF_density hF_cont)]

end UnitaryIntegrals

/-!
## Densities on the flag variety of `K_ℂ`

The group `K = maxCompactU ε` is a product of two unitary groups, one for each sign, and the
invariance follows from the case of one unitary group by Fubini's theorem.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.GramMatrix
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix

variable {Φ n a S : Type} [Fintype Φ] [Fintype n] [CommRing S] [Algebra ℂ S] [Fintype a]
  [DecidableEq a] {ι : Φ → Type} [∀ τ : Φ, Fintype (ι τ)]
  (Y : Φ → n → a → S) (η : ∀ τ : Φ, ι τ → Matrix a n ℂ)

/-- The element ∏_τ ∏_k det(η_{τk} Y_τ) of the ℂ-algebra S, for n×a matrices Y_τ over S and
complex a×n matrices η_{τk}. -/
noncomputable def pairedDetProd : S :=
  ∏ τ : Φ, ∏ k : ι τ, ((η τ k).map (algebraMap ℂ S) * of (Y τ)).det

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.HeckeGL
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke operators of GL_n at a finite place and local criteria for principal level

Let w be a finite place with uniformiser ϖ, let K = `New.localIntGL` = GL_n(O_w), and let k_w be the
residue field. `New.basicDoubleCoset` n w j is the set of g with g and ϖ g⁻¹ integral and det g of
order j. T_j = `New.heckeGL` is the action of its indicator function with vol K = 1. On K-fixed
vectors, T_j is computed as a sum over subspaces of k_w^n, and T_i and T_j are related when
n = i + j.

## Main definitions and results

* `New.basicCosetRep`, `New.basicDoubleCoset_eq`: a representative for each subspace;
  `New.basicDoubleCoset` is one double coset.
* `New.heckeGL_eq_sum`: on K-fixed vectors, T_j is a sum over the subspaces of dimension j.
* `New.heckeGL_dual`: for n = i + j, T_j is ϖ times the operator of the inverse coset of T_i.
* `New.sub_one_mem_span_iff_atPlace`: for an integral point, a congruence modulo `a` is tested at
  the primes dividing `a`.
* `New.inf_supportedOn_le_principalLevel`: integral points supported on primes that, with their
  conjugates, do not divide `a` have principal level `a`.
* `New.block_embFin`: the block matrix `diag (γ, 1)`, relabelled along `ε`, commutes with the
  embedding into finite adeles.

Notions from other files:
* `New.levelSpace`: For a representation π of G, a subgroup K and a character χ of K, the submodule
  of vectors v with π(k)v = χ(k)v for all k in K.
* `New.heckeFun`: For a function f on G, the operator ∑ f(g)π(g), summed over chosen representatives
  g of G/K (zero if infinitely many terms are nonzero): the action of f for vol K = 1.
* `New.U.block`: The block diagonal embedding U(1_m) × U(1_l) → U(1_n) of unitary groups of identity
  matrices, along a bijection of the disjoint union of m and l with n.

## Relation to the literature

Known result: the decomposition of the double coset of diag(ϖ 1_j, 1) in GL_n(E_w) into single
cosets, indexed by the subspaces of dimension j of k_w^n.

See also `Lib.Adelic.Unitary.CongruenceLevels`.
-/

noncomputable section

/-!
## Basic double cosets of GL_n at a place, indexed by subspaces

For g in `New.basicDoubleCoset` n w j, the coset K g is determined by the kernel of g mod w
(`New.residueKer`), a subspace of k_w^n of dimension j. Every such subspace occurs.

Valuations are multiplicative: `v x ≤ 1` means integral and `v ϖ = exp (-1)`.
-/

section HeckeGL

open _root_.GRHReadable.Matrix _root_.Matrix _root_.IsLocalRing _root_.Module _root_.Matrix.Module _root_.Valued _root_.DoubleCoset _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.WithZero _root_.Projectivization

namespace New

variable {n : Type*} {A W E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  {w : FinPlace E} [CommRing A] [AddCommGroup W] [Module A W]
  {π : Representation A (GL n (LocField w)) W} {j : ℕ} {g : GL n (LocField w)} {i : ℕ}
  {g' : GL n (LocField w)} {m : Type*} {ϖ : (LocField w)ˣ} {z : Matrix m n (LocField w)}
  (U : Submodule (ResField w) (n → ResField w))

attribute [local simp] WithZero.exp_neg

/-! ### Reduction of matrices and the kernel of the reduction -/

/-! ### The double cosets and their parametrisation by subspaces -/

/-! ### The Hecke operators on vectors fixed by GL_n(O_w) -/

/-- On a GL_n(O_w)-fixed vector x, the Hecke operator T_0 = `New.heckeGL` π 0 acts as the
identity. -/
lemma heckeGL_zero {x : W} (hx : x ∈ levelSpace (A := A) π (localIntGL n w)) :
    heckeGL π 0 x = x := by
  -- The sum has the single term `U = ⊥`, whose representative `γ` lies in `localIntGL` and so fixes
  -- `x`.
  set γ : GL n (LocField w) :=
    transposeGL (basicCosetRep (⊥ : Submodule (ResField w) (n → ResField w))) with hγ
  obtain ⟨h_int, -, h_det⟩ : γ ∈ basicDoubleCoset n w 0 := by
    simpa using transposeGL_mem_basicDoubleCoset.mpr (basicCosetRep_mem_basicDoubleCoset (w := w) ⊥)
  have h_Kw : γ ∈ localIntGL n w := mem_intGL_iff_det.mpr ⟨h_int, by simpa using h_det⟩
  simp [heckeGL_eq_sum hx, filter_eq', ← hγ, mem_levelSpace.mp hx ⟨_, h_Kw⟩]

end New

end HeckeGL

/-! ## Local criteria for principal level and block embeddings -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.HeckeTower.HeckeData
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instNumberFieldSubtypeMemIntermediateFieldFixedFieldOf _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke elements in group rings, marked triples, local terms and neat levels

Hecke operators for a group `G` with a subgroup `K` are realised inside the group ring `k[G]`, so
they act on every representation of `G` without convolution. With this, the file sets up the data
for counting fixed points of Hecke correspondences for a CM field `E` over K₀ = ℚ(√-d₀). A rigidity
result for frames then shows that the objects counted have no automorphisms at deep level: levels
inside a large place are neat.

## Main definitions and results

* `New.Variety.fixedToEigen`: the elements that send `K`-fixed vectors to eigenvectors of a
  subgroup, in every representation.
* `New.Variety.MarkedTriple`, `New.Variety.countTerm`: triples (coset, rational matrix, mark) and
  the term that an orbit of triples contributes; `New.Variety.IsRegularHecke`: only separable
  matrices contribute.
* `New.Variety.IsSafe`, `New.Variety.invHeckeIsogeny`, `New.Variety.heckeSum`: the safe split places
  and the Hecke elements that appear in the congruence relation.
* `New.Variety.localTerm`: the local term of a fixed point, a polynomial whose coefficients are
  built from the roots of the characteristic polynomial.
* `New.Variety.IsSignedFrameFor.similitude_and_root_norm`: an automorphism scales the form, and its
  eigenvalues have equal moduli.
* `New.Variety.IsSignedFrameFor.eq_one_of_congr_large_norm`: if such an automorphism is congruent to
  `1` modulo an ideal of large norm, it is `1`.
* `New.Variety.eventually_isNeat`: hence levels inside a large place are neat.

Notions from other files:
* `New.levelSpace`: For a representation π of G, a subgroup K and a character χ of K, the submodule
  of vectors v with π(k)v = χ(k)v for all k in K; for χ = 1, the K-fixed vectors.
* `New.ofSplitPlace`: For a split place w, the homomorphism sending g in GL_n(E_w) to the unitary
  finite adelic matrix with component g at w and 1 off w, w̄.
* `New.Variety.GU`: The unitary similitudes: the frames of the scalar forms `c • 1`, `c > 0`
  rational. `New.Variety.GUPlus`: those whose inverse has integral entries.
* `New.Gf`: The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1;
  `New.stdLevel` is its subgroup of integral points, `New.stdSpace E n` the definite space with form
  `1`.
* `New.basicCosetRep U`: for a subspace U of k_wⁿ of dimension r (k_w the residue field at w), a
  chosen g in GL_n(E_w) with g and ϖg⁻¹ integral, det g of valuation r, and U the kernel of the
  reduction of g.
* `New.levelOf w H`: the elements of `New.stdLevel` whose reductions modulo the places `w i` lie in
  `H`; `New.classAut Γ K g`: the stabiliser Γ ∩ gKg⁻¹ of the coset gK.

## Relation to the literature

Known; see `Lib.Shimura.HeckeTower.Model`, `Lib.Shimura.IntegralModel.TowerExistence` and
`Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

noncomputable section

/-!
## The Hecke algebra inside the group ring, acting on fixed vectors

* `New.Variety.cosetFn`: the map `k[G] → k[G / K]`, `[g] ↦ [gK]`.
-/

/-!
## Marked triples, safe places and Hecke elements in the fixed point count

`Φ v` is the embedding chosen by the CM type at the infinite place `v`, and `v₀` is the one place at
which the hermitian forms may be indefinite. `New.Variety.IsSignedFrame x J` says that the adelic
matrix `x` is a frame for a rational form β that is positive definite off `v₀`, with β J positive
definite at `v₀`. `New.Variety.toFinGL` embeds rational matrices in adelic ones.
-/

section HeckeData

open _root_.NumberField _root_.Cardinal _root_.Polynomial _root_.Module _root_.Matrix.GeneralLinearGroup _root_.Prod _root_.MulAction

variable (E : Type) [Field.{0} E] [NumberField E] [IsCMField E]
  {n : Type} [Fintype.{0} n] [DecidableEq n] {d d₀ : ℕ} [Fact (d % 4 = 3)]

/-- The prime u of ℚ(√−d) contains an element x = (1 + √−d)/2 − b, b ∈ ℤ, that is coprime to its
conjugate x̄; here `QuadField.betaK d` is (1 + √−d)/2. -/
def New.GaloisRep.IsSplitPrimeToDisc (u : FinPlace (QuadField d)) : Prop :=
  ∃ b : ℤ,
    let x : 𝓞 (QuadField d) := QuadField.betaK d - b
    x ∈ u.asIdeal ∧ IsCoprime x (star x)

/-- Let the place w of ℚ(√−d) satisfy `New.GaloisRep.IsSplitPrimeToDisc`. Then w̄ ≠ w, the order
`w.q` of the residue field of w is prime, and the places of ℚ(√−d) that contain `w.q` are exactly
w and w̄. -/
lemma New.GaloisRep.IsSplitPrimeToDisc.isSplit_and_prime_q {w : FinPlace (QuadField d)}
    (h_split : IsSplitPrimeToDisc w) :
    w.IsSplit ∧
    w.q.Prime ∧
    ∀ u : FinPlace (QuadField d), u = w ∨ u = star w ↔ ↑w.q ∈ u.asIdeal := by
  obtain ⟨b, hx, hx_coprime⟩ := h_split
  -- `w` lies over a prime number `p`
  obtain ⟨p, _, -, hp_mem, hp, -⟩ := w.asIdeal.exists_prime_and_absNorm_eq_pow
  -- The places over `p` are `w` and `J` (possibly equal), and `star w` is one of them. Either
  -- `w = J` with `w.q = p ^ 2`, or `w.q = J.q = p` and `(p) = w J`.
  obtain ⟨J, h_over, h_cases⟩ := QuadField.prime_inert_or_eq_mul (hp := ⟨hp⟩) w hp_mem
  -- `w` contains `QuadField.betaK d - b` but not its conjugate, which is coprime to it.
  have h_ne : star w ≠ w := by
    intro h_eq
    have h_mem_star : QuadField.betaK d - (b : 𝓞 (QuadField d)) ∈ (star w).asIdeal := by
      rwa [h_eq]
    have h_star_mem : star (QuadField.betaK d - (b : 𝓞 (QuadField d))) ∈ w.asIdeal :=
      mem_star_place.mp h_mem_star
    exact w.isPrime.notMem_of_isCoprime_of_mem hx_coprime hx h_star_mem
  have hp_star : (p : 𝓞 (QuadField d)) ∈ (star w).asIdeal := by simpa using hp_mem
  obtain rfl : star w = J := ((h_over (star w)).mp hp_star).resolve_left h_ne
  -- The inert case `w = J` is excluded, so `w.q = p`.
  obtain rfl : w.q = p := by
    rcases h_cases with ⟨h_inert, -⟩ | ⟨h_norm, -⟩
    · exact absurd h_inert.symm h_ne
    · exact h_norm
  exact ⟨h_ne, hp, fun u ↦ (h_over u).symm⟩

/-- The number d is 3 mod 4, and the field E is an algebra over the imaginary quadratic field
ℚ(i√d). -/
class New.HasQuadSubfield (d : outParam ℕ) (E : semiOutParam Type)
    [semiOutParam (Field E)] extends Fact (d % 4 = 3), Algebra (QuadField d) E

namespace New.Variety

variable {E : Type} [Field.{0} E] [CMBase E] {n : Type} [Fintype.{0} n] [DecidableEq n]
  [HasQuadSubfield d₀ E] (t : E →+* ℂ) {ν : ℕ} (α : Fin ν → 𝓞 E) (P : E[X]) (μ : ℂ) (k : Type*)
  [CommRing k] (𝔑 : 𝓞 E)

section

variable {E : Type} [Field.{0} E] [NumberField E] (K : Subgroup (GL n (𝔸f E))) (y : GL n E)

/-- Triples (xK, y, z): a coset of `K` in GL_n of the finite adeles, an element `y` of GL_n(E), and
a mark `z : Z`. In `New.Variety.countTerm` the type of marks is `Z = n`, the index of an eigenvalue
of `y`; the default is `Z = ℂ`. GL_n(E) acts by left multiplication on the coset, by
conjugation on `y`, and trivially on the mark. -/
def MarkedTriple (Z : Type := ℂ) : Type := (GL n (𝔸f E) ⧸ K) × GL n E × Z

instance instMulActionGeneralLinearGroupMarkedTriple {Z : Type} : MulAction (GL n E) (MarkedTriple K Z) :=
  @mulAction _ _ _ _ (.compHom _ toFinGL)
    (@mulAction _ _ _ _ (.compHom _ MulAut.conj) (.ofEndHom 1))

end

/-! ### Split places and the Hecke elements of the congruence relation -/

/-! ### The local term -/

end New.Variety

end HeckeData

/-!
## Rigidity of frames, neat levels and free action

Rigidity of frames, used to show that the objects counted have no automorphisms at deep level. A
matrix `x` over the finite adeles of the CM field `E` is a frame for the form `β`
(`New.Variety.IsFrameFor`) if `xᴴ β x` is the scalar matrix of a unit of `Ô ℚ`.
`New.Variety.IsSignedFrameFor x ℓ β` adds that `β` is positive definite at the infinite places other
than the base place `v₀`, and `β * ℓ` is so at `v₀`. `New.Variety.ratConj y ℓ` is `ℓ` conjugated by
the image of `y` under `Φ v₀`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.CommutingHeckeFamilies
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

section StepDefs

open _root_.NumberField

namespace New

variable {E : Type}
  (E' : Type) [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E'] [Algebra E E']
  (μ : outParam ((𝔸f E)ˣ →* ℂˣ))

/-- A step `E'/E` with the character `μ` of the finite ideles of `E`: `E` contains a primitive root
of unity of order `5040`, and `E'` is a CM field Galois over `E` of prime degree. Some integer of
`E'` has trace `1`. The character `μ` has open kernel, is trivial on `E^×`, and `μ (z z̄) = 1`
exactly when `z` is a principal idele times a norm from `E'`. -/
class IsStep [IsCMField E'] extends HasPrimitiveRoot5040 E, IsGalois E E',
  Fact (Module.finrank E E').Prime where
  /-- The kernel of `μ` is open in the finite ideles of `E`. -/
  isOpen_ker : μ.ker.IsOpen
  /-- `μ` is trivial on the principal ideles. -/
  apply_principal (x : Eˣ) : μ (principalIdele x) = 1
  /-- `μ (z z̄) = 1` exactly when `z` is a principal idele times the norm of a finite idele of
  `E'`. -/
  apply_norm_eq_one_iff (z : (𝔸f E)ˣ) :
      μ (z * star z) = 1 ↔
        ∃ (x : Eˣ) (y : (𝔸f E')ˣ), z = principalIdele x * Units.map (adeleNorm E E') y
  /-- Some integer of `E'` has trace `1` down to `E`. -/
  exists_trace_eq_one : ∃ c : 𝓞 E', Algebra.trace E E' c = 1

end New

end StepDefs
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.Defs
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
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

open _root_.NumberField _root_.Polynomial _root_.GRHReadable.Function _root_.Function

namespace New

variable {E n M : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  (f : Gf E n → M → ℂ) {w : FinPlace E} (hw : star w ≠ w)

/-- `f` is spherical at the split place `w` with Hecke polynomial `P`: the maximal compact subgroup
`maxCompactAt n w` at `w` and `star w` fixes `f`, the `j`-th Hecke operator at `w` (`heckeSplit`)
acts on `f` by a scalar `t j`, and `P = heckePoly q (Fintype.card n) t`, that is
`P = Σ_j (−1)^j q^{j(j−1)/2} t_j X^{n−j}`, with `q` the order of the residue field at `w`. -/
def HasHeckePolyAt (w : FinPlace E) (hw : star w ≠ w) (P : ℂ[X]) : Prop :=
  f ∈ levelSpace (rightRegular ℂ (Gf E n) (M → ℂ)) (maxCompactAt n w) ∧
  ∃ t : ℕ → ℂ,
    P = heckePoly w.q (Fintype.card n) t ∧
      ∀ j : ℕ, heckeSplit (rightRegular ℂ (Gf E n) (M → ℂ)) hw j f = t j • f

/-- `f` is an eigenform for the system `P` of polynomials: `f ≠ 0`, and for all but finitely many
places `w`, if the norm of `w` is prime then `w` is split (`star w ≠ w`) and `f` is spherical
at `w` with Hecke polynomial `P w` (`New.HasHeckePolyAt`). Splitting is part of the assertion. -/
def IsEigenform (P : FinPlace E → ℂ[X]) : Prop :=
  f ≠ 0 ∧
  ∀ᶠ w : FinPlace E in Filter.cofinite, w.q.Prime → ∃ hw : star w ≠ w, HasHeckePolyAt f w hw (P w)

open scoped _root_.Classical in
/-- The multiset {j − 1 − λ_j} if σ is in the CM type `Φ`, that is if σ equals `Φ v`, the embedding
that `Φ` picks at the place v of σ, else {λ_j + N − j}, 1 ≤ j ≤ N, with λ the highest weight of κ at
the place v of σ: λ_j = `κ.2 v` + Σ_{j ≤ h < N} `κ.1 v h`. The index in the code is j − 1, and `u`
is λ_j + N − j. -/
def jumps {E : Type} [Field E] [CMType E] (κ : Weight E) (N : ℕ) (σ : E →+* ℂ) : Multiset ℤ :=
  (Multiset.range N).map fun j ↦
    let u : ℤ :=
      κ.2 (InfinitePlace.mk σ) + ∑ h ∈ Finset.Ioo j N, κ.1 (InfinitePlace.mk σ) h + (N - 1 - j)
    (if σ = Φ (InfinitePlace.mk σ) then N - 1 - u else u)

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

section FrobeniusFilter

open _root_.Filter _root_.Topology

namespace New

variable (E : Type) [Field E] [EmbeddedNumberField E]

/-- The filter of most Frobenii tending to `g`: `New.mostFrobenii` on data `(w, A, s)`, refined by
the condition that `s` lies near `g`. -/
noncomputable abbrev mostFrobeniiAt (g : Gal(Ω/E)) : Filter (FrobeniusDatum E) :=
  mostFrobenii E ⊓ comap (fun x : FrobeniusDatum E ↦ x.frob) (𝓝 g)

variable {E}

/-- For a continuous `f` on `Gal(Ω/E)`, the values of `f` at the Frobenius elements tend to `f g`
along the filter `mostFrobeniiAt E g` of most Frobenii tending to `g`. -/
lemma tendsto_mostFrobeniiAt {X : Type*} {g : Gal(Ω/E)} [TopologicalSpace X] (f : Gal(Ω/E) → X)
    (hf : Continuous f := by fun_prop) :
    Tendsto (fun x : FrobeniusDatum E ↦ f x.frob) (mostFrobeniiAt E g) (𝓝 (f g)) :=
  (hf.tendsto g).comp (tendsto_comap.mono_left inf_le_right)

/-- If most Frobenius data `(w, A, s)` satisfy `p s`, then `p` holds on a dense subset of
`Gal(Ω/E)`. -/
lemma dense_of_mostFrobenii {p : Gal(Ω/E) → Prop}
    (h : ∀ᶠ x : FrobeniusDatum E in mostFrobenii E, p x.frob) :
    Dense {s : Gal(Ω/E) | p s} := by
  -- A nonempty open `V` contains an open set `O` as in the definition of `mostFrobenii`. By
  -- Chebotarev `O⁻¹` contains an arithmetic Frobenius `σ` at a place of prime norm that is not
  -- exceptional, so `p σ⁻¹` holds.
  refine dense_iff_inter_open.2 fun V hV hV_ne ↦ ?_
  obtain ⟨O, hOV, hO, hO_ne, h_cofinite⟩ :
      ∃ O ⊆ V, IsOpen O ∧ O.Nonempty ∧
        ∀ᶠ w : FinPlace E in cofinite,
          ∀ (A : ClosurePlace) (s : Gal(Ω/E)) (hp : w.q.Prime) (hA : IsPlaceOver A w)
            (hs : IsFrob A w.q s⁻¹), s ∈ O → p s :=
    h V hV hV_ne
  -- Chebotarev: a place `w` of prime norm outside the exceptional set of `h_cofinite`, a place
  -- `A` of `Ω` above it, and an arithmetic Frobenius `σ ∈ O⁻¹` at `A`.
  obtain ⟨w, hw_good, h_prime, A, hA, σ, hσ_inv, h_frob, -⟩ :=
    chebotarev hO.inv hO_ne.inv h_cofinite
  have h_frob_inv : IsFrob A w.q σ⁻¹⁻¹ := by rwa [inv_inv]
  exact ⟨σ⁻¹, hOV hσ_inv, not_not.mp hw_good A σ⁻¹ h_prime hA h_frob_inv hσ_inv⟩

instance instNeBotFrobeniusDatumMostFrobeniiAt {g : Gal(Ω/E)} : NeBot (mostFrobeniiAt E g) :=
  -- a set that holds most Frobenius elements is dense, so it meets every neighbourhood of `g`
  neBot_inf_comap_iff_map.mpr
    (inf_neBot_iff.mpr fun _ h_most _ ↦ (dense_of_mostFrobenii h_most).inter_nhds_nonempty)

end New

end FrobeniusFilter

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.MatrixNormBounds
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Auerbach's lemma, ultrametric matrix bounds and Gram norms

This file collects norm estimates for linear maps and matrices.

## Main definitions and results

* `New.exists_auerbach`: linear forms indexed by a compact space that vanish together only at `0`,
  with images in a normed field depending continuously on the index, contain the coordinate forms
  of a basis on whose vectors all forms of the family take values of image norm at most `1`. These
  forms are chosen to maximise the norm of the image of their determinant; Cramer's rule gives the
  bound.
* `New.norm_mulVec_le_of_nonneg`, `New.norm_mulVec_le`: over an ultrametric field, a matrix whose
  entries have norm at most `c ≥ 0` multiplies the sup norm of a vector by at most `c`, whatever its
  size.
* `New.sqrt_weylNormSq_le_of_dual`: a bound on the Gram norm of Weyl modules by duality.
* `New.sqrt_weylNormSq_sum_le`: the triangle inequality for the Gram norm of Weyl modules.

## Relation to the literature

Known result: Auerbach's lemma, here for a compact family of linear forms.
-/

/-! ## Auerbach's lemma for a compact family of linear forms -/

section Auerbach

open _root_.Module _root_.Basis _root_.Module.Basis

/-- Auerbach's lemma. Let `ℓ a` (`a` in a compact topological space `A`) be linear forms on a
finite-dimensional `K`-space `U` whose only common zero is `0`. Let `φ : K →+* L` map to a normed
field, and let `a ↦ φ (ℓ a v)` be continuous for every `v`. Then there are indices `S k` and a
basis `z` such that the coordinates of `z` are the forms `ℓ (S k)` and `‖φ (ℓ a (z k))‖ ≤ 1` for
all `a`, `k`. The result depends on the basis `b` only through its index type `ι`. The topology
`topA` of `A` is implicit: it is found from the continuity hypothesis. -/
lemma New.exists_auerbach {K U A L ι : Type*} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] [Fintype ι] {topA : TopologicalSpace A} [CompactSpace A] [NormedField L]
    (b : Basis ι K U) (ℓ : A → Dual K U) (h_sep : ∀ v : U, (∀ a : A, ℓ a v = 0) → v = 0)
    (φ : K →+* L) (hℓ_cont : ∀ v : U, Continuous fun a : A ↦ φ (ℓ a v)) :
    ∃ (S : ι → A) (z : Basis ι K U),
      (∀ k : ι, z.coord k = ℓ (S k)) ∧ ∀ (a : A) (k : ι), ‖φ (ℓ a (z k))‖ ≤ 1 := by
  classical
  -- Choose `S` to maximise `‖φ (det (ℓ ∘ S))‖` and let `z` be the basis dual to `ℓ ∘ S`. By
  -- Cramer's rule `ℓ a (z k)` is the determinant with `S k` replaced by `a` over the maximal one.
  -- First, the forms span the dual space, so the determinant is nonzero on some family of them.
  have h_span : Submodule.span K (Set.range ℓ) = ⊤ :=
    Submodule.span_eq_top_of_ne_zero fun v hv ↦ by simpa using mt (h_sep v) hv
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ι → A, b.dualBasis.det (ℓ ∘ S₀) ≠ 0 := by
    by_contra! h_zero
    exact b.dualBasis.det_ne_zero (AlternatingMap.coe_multilinearMap_injective
      (MultilinearMap.ext_of_span_eq_top (fun _ ↦ h_span) h_zero))
  -- `φ` of the determinant is a polynomial in the `φ (ℓ (S k) (b j))`, so its norm has a maximum.
  let D (S : ι → A) : K := b.dualBasis.det (ℓ ∘ S)
  have h_det_eq (S : ι → A) : φ (D S) = (Matrix.of fun j k ↦ φ (ℓ (S k) (b j))).det := by
    simp [D, det_apply, Matrix.det_apply, toMatrix]
  have h_cont : Continuous fun S : ι → A ↦ φ (D S) := by
    simp only [h_det_eq]
    exact (continuous_matrix fun j k ↦ (hℓ_cont (b j)).comp (continuous_apply k)).matrix_det
  obtain ⟨S, hS⟩ : ∃ S : ι → A, ∀ S' : ι → A, ‖φ (D S')‖ ≤ ‖φ (D S)‖ :=
    h_cont.norm.exists_forall_ge' S₀ (by simp [Filter.cocompact_eq_bot])
  have h_pos : 0 < ‖φ (D S)‖ := lt_of_lt_of_le (by simpa [D] using hS₀) (hS S₀)
  obtain ⟨h_indep, h_top⟩ :
      LinearIndependent K (ℓ ∘ S) ∧ Submodule.span K (Set.range (ℓ ∘ S)) = ⊤ :=
    b.dualBasis.is_basis_iff_det.2 (by simpa [D] using h_pos)
  let z : Basis ι K U := (Basis.mk h_indep h_top.ge).dualBasis.map (evalEquiv K U).symm
  refine ⟨S, z, fun k ↦ by ext; simp [z], fun a k ↦ ?_⟩
  have cramer : D S * ℓ a (z k) = D (Function.update S k a) := by
    -- Cramer's rule in the dual space, evaluated at the form `ℓ a`
    simpa [D, z, Function.comp_update] using DFunLike.congr_fun
      (b.dualBasis.det_smul_mk_coord_eq_det_update h_indep h_top.ge k) (ℓ a)
  -- maximality of `S` against `S` with `S k` replaced by `a`; cancel the positive factor
  have h_max : ‖φ (D S)‖ * ‖φ (ℓ a (z k))‖ ≤ ‖φ (D S)‖ := by
    rw [← norm_mul, ← map_mul, cramer]
    exact hS (Function.update S k a)
  exact (mul_le_iff_le_one_right h_pos).1 h_max

end Auerbach

/-! ## Sup norm bound for matrix–vector products over ultrametric fields -/

/-!
## Duality for Gram norms

For an automorphism `σ` of `ℂ`, we bound the values at `σ ∘ v` of the Gram norm
`ξ ↦ √(weylNormSq ξ)`, where `New.weylNormSq ξ` is the real part of `ξ* G ξ` for the integer Gram
matrix `G`. The coordinates are indexed by `New.WeylIndex n κ`: families, one for each `τ : T`, of
basis tableaux with entries indexed by `n` and column multiplicities `κ τ`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- The product over i of the matrix algebras M_{d_i}(k). -/
abbrev PiMatrix (k : Type*) (d : Fin m → ℕ) : Type _ := ∀ i : Fin m,
  Matrix (Fin (d i)) (Fin (d i)) k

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
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.HodgeTateJumps
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period.hodgeTateMaps end GRHReadable.New.Period.hodgeTateMaps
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

open _root_.LinearEquiv _root_.Filter _root_.Module _root_.Submodule _root_.LinearMap _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Period.hodgeTateMaps _root_.Algebra _root_.RingHomClass _root_.Fintype _root_.GRHReadable.Finite _root_.Finite _root_.Module.Finite _root_.IsAlgebraic _root_.Algebra.IsAlgebraic _root_.GRHReadable.Matrix _root_.Matrix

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

include h_indep h_potCrys h_equiv in
/-- Let `toGp` have open image, R be a domain algebraic over Z_p, and each S_i be finite free and
potentially crystalline over R (`h_potCrys`). Let f_i: T' → S_i be φ-semilinear and equivariant
near 1 (`h_equiv`), with δ_i∘φ = γ'. Let e be a finite basis of T'. Suppose (`h_indep`) that the
vectors (δ_i(l(f_i e_a)))_{i,l}, indexed by a, are ℂ_p-independent, where l runs over the
coordinates of S_i. Then every jump of T' at γ' is a jump of some S_i at δ_i. -/
lemma exists_jump_of_linearIndependent : jump σ γ' u ≠ 0 → ∃ i : ι, jump (τ i) (δ i) u ≠ 0 := by
  -- Bases `b i` of the `δ i`-semilinear forms on `S i`, with `b i y` of weight `k i y`.
  choose _ k _ _ b hb _ using fun i : ι ↦
    (h_potCrys i).exists_isHodgeTateFrame (finBasis R (S i)) (δ i)
  have : Module.Finite R' T' := of_basis e
  intro h_ne
  by_contra! h_zero
  refine h_ne (jump_eq_zero_iff.2 fun F hF ↦ ?_)
  -- The pull-backs of the `b i y` span all forms on `T'`, so `F` is spanned by those of weight
  -- `u`; these vanish, as no `S i` has a non-zero form of weight `u`.
  have h_weight (y : Σ i : ι, Fin (finrank R (S i))) :
      b y.fst y.snd ∘ₛₗ f y.fst ∈ hodgeTateMaps σ γ' (k y.fst y.snd) :=
    (pull (f y.fst) (h_equiv y.fst) ⟨b y.fst y.snd, hb y.fst y.snd⟩).property
  have h_mem : F ∈ span (PadicAlgCl p)
      ((fun y : Σ i : ι, Fin (finrank R (S i)) ↦ b y.fst y.snd ∘ₛₗ f y.fst) ''
        {y | k y.fst y.snd = u}) :=
    mem_span_same_weight h_weight hF (top_le_span_pullback e f h_indep b trivial)
  -- It suffices that each of these pull-backs is zero.
  refine (mem_bot (PadicAlgCl p)).1 (span_le.2 ?_ h_mem)
  rintro _ ⟨⟨i, l⟩, rfl, rfl⟩
  have h_b_zero : b i l = 0 := jump_eq_zero_iff.1 (h_zero i) (b i l) (hb i l)
  simp [h_b_zero]

/-! ### Restriction of scalars from R to ℤ_p -/

end

end Jumps

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.PeriodMatrixBasis
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Ainf end GRHReadable.New.Period.Ainf
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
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

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.Ainf _root_.GRHReadable.New.Period.BPlus _root_.Fintype _root_.RingHom _root_.GRHReadable.Function _root_.Function _root_.Algebra _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Period.Amax _root_.Fact _root_.GRHReadable.Ideal _root_.Ideal

variable {p : ℕ} [ThePrime p] {d : Type}
  (c : Chart) [Fintype d] [DecidableEq d]
  (U : Matrix d d BPlus) (h : ℕ) (v : Ainfˣ)

/-! ### Lifting the exponent -/

namespace Chart

/-- Let `b` be in `B⁺` and let `φ` be `frobEnd`. If `φ(τ) ^ n` divides `φ(b)`, then `τ ^ n` divides
`b`. The case `n = 1`: if `φ(τ)` divides `φ(a)`, then `θ(φ^j a) = 0` for all `j ≥ 1`, which gives
`τ ∣ a`. -/
lemma tau_pow_dvd_of_frobEnd_tau_pow_dvd {b : BPlus} {n : ℕ}
    (h_dvd : frobEnd (ainfToBPlus tau) ^ n ∣ frobEnd b) : ainfToBPlus tau ^ n ∣ b := by
  have h_mu : (mu : Ainf) ≠ 0 := ne_zero_of_map constantCoeff_mu_ne_zero
  have h_nzd : frobEnd (ainfToBPlus tau) ∈ nonZeroDivisors BPlus := by simp [h_mu]
  have h_one (a : BPlus) (h_dvd_one : frobEnd (ainfToBPlus tau) ∣ frobEnd a) :
      ainfToBPlus tau ∣ a := by
    obtain ⟨q, hq⟩ := h_dvd_one
    have h_theta : ∀ j : ℕ, thetaBPlus (frobEnd^[j + 1] a) = 0 := by simp [hq]
    exact a.dvd_of_thetaBPlus_frobEnd_eq_zero tau_dvd_of_theta_frobEnd h_theta
  exact pow_dvd_of_map (map_mul frobEnd _) h_nzd h_one h_dvd

/-- `E τ` and `μ` are associated in `A_inf`, as `E` is `ξ` up to a unit and `ξ τ = μ`. -/
lemma associated_E_mul_tau_mu : Associated (c.E * tau) mu := by
  rw [← xi_mul_tau]
  exact c.associated_E_xi.mul_right tau

/-- `E` is associated in `A_inf` to its translate `g E` by any `g` in `Gal(ℚ̄_p/ℚ_p)`. -/
lemma associated_smul_E (g : Gp p) : Associated c.E.val (g • c.E.val) := by
  -- `E` generates the kernel of `θ`, which every `g` preserves, so `E` divides each translate.
  have h_dvd (g : Gp p) : c.E.val ∣ g • c.E.val := by
    simp [c.associated_E_xi.dvd_iff_dvd_left, ← theta_eq_zero_iff_xi_dvd, theta_E]
  exact (associated_smul_of_dvd g h_dvd).symm

/-- `U` over `B⁺` is a period matrix of height `h`, with the unit `v` of `A_inf` as Frobenius
factor: `U` divides `(E τ) ^ h`; `φ(U) = v U F` with `F` over `S_B` and invertible over `B⁺`; every
`g` satisfying `c.FixesThetaZ` (`g` fixes Λ pointwise and fixes θ(z)) acts on `U` through matrices
over `A_inf`; and divisibility of `U y` by `E ^ h` is kept when `c.extendToBPlus f` is applied to
`y`. -/
structure IsPeriodMatrix where
  /-- `U` divides the scalar matrix `(E τ) ^ h` over `B⁺`; here `E τ` is `μ` up to a unit. -/
  exists_mul_eq_smul_one : ∃ W : Matrix d d BPlus, U * W = (c.E * tau) ^ h • 1
  /-- `φ(U) = v U F` for a matrix `F` with entries in `S_B` that has a left inverse over `B⁺`. -/
  exists_frob : ∃ F F' : Matrix d d BPlus,
    (∀ i j : d, F i j ∈ c.bicommutant) ∧ F' * F = 1 ∧ U.map frobEnd = v • (U * F)
  /-- If `g` satisfies `c.FixesThetaZ`, then `U = ρ g(U)` for a matrix `ρ` over `A_inf`. -/
  exists_gal (g : Gp p) :
    c.FixesThetaZ g → ∃ ρ : Matrix d d Ainf, Matrix.map ρ ainfToBPlus * g • U = U
  /-- If `E ^ h` divides `U y`, it divides `U y'`, where `y'` is `y` with the extension
  `c.extendToBPlus f` of an `S`-linear map `f` applied to each coordinate. -/
  extendToBPlus_stable (f : Ainf →ₗ[c.S] Ainf) (y : d → BPlus) :
      (∃ w : d → BPlus, U *ᵥ y = c.E.val ^ h • w) →
      ∃ w : d → BPlus, U *ᵥ c.extendToBPlus f ∘ y = c.E.val ^ h • w

/-- `E` is nonzero, being associated to the prime `ξ`. -/
lemma E_ne_zero : c.E.val ≠ 0 := (c.associated_E_xi.symm.prime prime_xi).ne_zero

/-- `E` is nonzero as an element of the subring `S`. -/
lemma E_ne_zero' : c.E ≠ 0 := fun h_E_zero ↦ c.E_ne_zero (congrArg Subtype.val h_E_zero)

/-- Let `f`, `f'` be `S`-linear maps `A_inf → A_inf` with `φ ∘ f' = f ∘ φ`, where `φ` is `frobEnd`.
Then the same holds for their extensions `c.extendToBPlus` to `B⁺`: the difference of the two
sides is additive, keeps `amaxImage` and vanishes on the image of `A_inf`. -/
lemma frobEnd_extendToBPlus_eq_extendToBPlus_frobEnd_of_comm {f f' : Ainf →ₗ[c.S] Ainf}
    (h_comm : ∀ a : Ainf, frobEnd (f' a) = f (frobEnd a)) (b : BPlus) :
    frobEnd (c.extendToBPlus f' b) = c.extendToBPlus f (frobEnd b) := by
  let G : BPlus →+ BPlus :=
    .mk' (fun a ↦ frobEnd (c.extendToBPlus f' a) - c.extendToBPlus f (frobEnd a))
      fun _ _ ↦ by simp [sub_add_sub_comm]
  have hG_int (a : BPlus) (ha : a ∈ amaxImage) : G a ∈ amaxImage := by
    apply_rules [sub_mem, extendToBPlus_mem_amaxImage, smul_mem_amaxImage]
  have hG_zero (a : Ainf) : G (ainfToBPlus a) = 0 := by simp [G, h_comm, extendToBPlus_ainfToBPlus]
  exact sub_eq_zero.mp (eq_zero_of_map_ainfToBPlus_eq_zero G hG_int hG_zero)

/-- Let `ψ` be a right inverse of `φ = frobEnd` on `A_inf`, and let `φ` be injective. For an
`S`-linear map `f` on `A_inf`, the map `ψ ∘ f ∘ φ` is again `S`-linear, since `φ` maps `S` into
itself. -/
noncomputable def frobeniusConj (f : Ainf →ₗ[c.S] Ainf) {ψ : Ainf → Ainf}
    (φ_inj : Injective (frobEnd : Ainf → Ainf)) (hψ : ∀ a : Ainf, frobEnd (ψ a) = a) :
    Ainf →ₗ[c.S] Ainf where
  toFun := ψ ∘ f ∘ frobEnd
  map_add' a₁ a₂ := φ_inj (by simp [hψ])
  map_smul' s a := by
    have h_φ_coe : ((c.φ s : c.S) : Ainf) = frobEnd (s : Ainf) := rfl
    apply φ_inj
    simpa [smul_def, hψ, h_φ_coe] using f.map_smul' (c.φ s) (frobEnd a)

omit [DecidableEq d] in
/-- Let `e` divide `μ`. There is `k`, depending only on `U`, `h` and `e`, such that
`U y = e ^ h w` with `y` over the image of `A_max` puts `p ^ k w` over the image of `A_max`. -/
lemma exists_p_pow_mul_mem_amaxImage {e : Ainf} (he : e ∣ mu) :
    ∃ k : ℕ, ∀ {y w : d → BPlus}, U *ᵥ y = e ^ h • w →
      (∀ i : d, y i ∈ amaxImage) → ∀ i : d, p ^ k * w i ∈ amaxImage := by
  -- `p ^ k` clears the denominators of `U`; `amaxImage.p_pow_mul_mem_of_dvd_mu` then removes
  -- `e ^ h` at the cost of a further factor `p ^ (2 * h)`.
  obtain ⟨⟨_, k, rfl⟩, hk⟩ : ∃ b : Submonoid.powers (p : Amax), ∀ ij : d × d,
      IsLocalization.IsInteger Amax ((b : Amax) • U.uncurry ij) :=
    IsLocalization.exist_integer_multiples_of_finite (.powers (p : Amax)) U.uncurry
  refine ⟨2 * h + k, fun {y w} h_Uy hy i ↦ ?_⟩
  have h_U_int (j : d) : (p : BPlus) ^ k * U i j ∈ amaxImage :=
    (hk (i, j)).imp fun a ha ↦ by simpa [Algebra.smul_def, uncurry] using ha
  have h_int : e ^ h • (p ^ k * w i) ∈ amaxImage := by
    rw [← mul_smul_comm, ← Pi.smul_apply, ← h_Uy, mulVec, dotProduct, Finset.mul_sum]
    exact sum_mem fun j _ ↦ by simpa [mul_assoc] using mul_mem (h_U_int j) (hy j)
  simpa [pow_add, mul_assoc] using amaxImage.p_pow_mul_mem_of_dvd_mu he h_int

variable {c U h v}

/-- Let `W` invert `U` up to `(E τ) ^ h`, let `F'` be a left inverse of `F`, and suppose that
`U a = r x'` implies `F φ(a) = φ(r) y` for every `r` in `A_inf` and `a` over `B⁺`, where `φ` is
`frobEnd`. Then `U y' = E ^ h x'` has a solution `y'` over `B⁺`: `φ (W x')` is divisible by
`φ(τ) ^ h`, hence `W x'` by `τ ^ h` (`tau_pow_dvd_of_frobEnd_tau_pow_dvd`), and
`y' = τ ^ (-h) W x'`. -/
lemma exists_mulVec_eq_smul_of_frobEnd {W F F' : Matrix d d BPlus} {x' : d → Ainf}
    {y : d → BPlus} (hW : ∀ x : d → BPlus, U *ᵥ W *ᵥ x = (c.E * tau) ^ h • x) (hF' : F' * F = 1)
    (h_frob : ∀ {r : Ainf} {a : d → BPlus}, U *ᵥ a = r • ainfToBPlus ∘ x' →
      F *ᵥ frobEnd ∘ a = frobEnd (ainfToBPlus r) • y) :
    ∃ y' : d → BPlus, U *ᵥ y' = c.E.val ^ h • ainfToBPlus ∘ x' := by
  have h_dvd (i : d) : ∃ q : BPlus, (W *ᵥ ainfToBPlus ∘ x') i = ainfToBPlus tau ^ h * q := by
    -- apply `F'` to `F φ(W x') = φ(E τ) ^ h y`
    have h_phi : frobEnd ((W *ᵥ ainfToBPlus ∘ x') i) =
        frobEnd (ainfToBPlus tau) ^ h * (frobEnd (ainfToBPlus c.E.val) ^ h * (F' *ᵥ y) i) := by
      simpa [hF', mul_left_comm, mulVec_smul, mul_pow, mul_assoc] using
        congrArg (fun a : d → BPlus ↦ (F' *ᵥ a) i) (h_frob (hW _))
    exact tau_pow_dvd_of_frobEnd_tau_pow_dvd ⟨_, h_phi⟩
  choose y' hy' using h_dvd
  have h_U_vec : ainfToBPlus tau ^ h • U *ᵥ y' = U *ᵥ W *ᵥ ainfToBPlus ∘ x' := by
    rw [← mulVec_smul, funext hy']
    rfl
  refine ⟨y', ?_⟩
  simpa [hW, smul_def, mul_left_comm, funext_iff, mulVec_smul, mul_pow, mul_assoc] using h_U_vec

omit [DecidableEq d] in
/-- Let `P` be an `S`-submodule of `A_inf ^ d` whose members `j` have vectors `y j` over `S_B`
with the same `A_inf`-linear relations as the `j`. Then the rank of `P` over `S` is at most `d`:
the coordinates `c.extendedCoord i` turn an `A_inf`-relation among members of `P` into
`S`-relations. -/
lemma rank_le_card_of_sum_smul_eq_zero_iff {P : Submodule c.S (d → Ainf)}
    (y : P → d → c.bicommutant)
    (h_rel : ∀ {b : Finset P} {a : b → Ainf},
      ∑ j : b, a j • Subtype.val ∘ y j = 0 ↔ ∑ j : b, a j • ((j : P) : d → Ainf) = 0) :
    Module.rank c.S P ≤ card d := by
  refine rank_le fun b hb ↦ ?_
  have hb' : LinearIndependent Ainf fun j : b ↦ ((j : P) : d → Ainf) := by
    refine linearIndependent_iff.mpr fun a ha j ↦ c.adicBasis.eq_zero_of_coord fun i ↦ ?_
    refine linearIndependent_iff.mp hb (fun j ↦ c.adicBasis.coord i (a j)) ?_ j
    ext1
    have h_rel_coord :
        ∑ j : b, (c.adicBasis.coord i (a j) : Ainf) • Subtype.val ∘ y j = 0 := by
      simpa [smul_def, mul_comm, funext_iff, extendToBPlus_mul, extendToBPlus_ainfToBPlus] using
        congrArg (c.extendedCoord i ∘ ·) (h_rel.mpr ha)
    simpa [Subalgebra.smul_def] using h_rel.mp h_rel_coord
  rw [← card_coe, ← Module.finrank_fintype_fun_eq_card Ainf (η := d)]
  exact hb'.fintype_card_le_finrank

/-- `Q` over `A_inf` and `Z` over `B⁺` form a basis for the period matrix `U` of height `h`: `Q` is
nonsingular, `Z` lies over `c.bicommutant` with `U Z = E ^ h Q`, the columns of `Q` span the `x`
that have solutions over `c.bicommutant`, and `Q` controls divisibility for solutions over `B⁺`. -/
structure IsPeriodBasis (c : Chart) (U : Matrix d d BPlus) (h : ℕ) (Q : Matrix d d Ainf)
    (Z : Matrix d d BPlus) : Prop where
  /-- `Q` is nonsingular. -/
  det_ne_zero : Q.det ≠ 0
  /-- The entries of `Z` lie in `c.bicommutant`. -/
  mem_bicommutant : ∀ i j : d, Z i j ∈ c.bicommutant
  /-- `U Z = E ^ h Q` over `B⁺`. -/
  mul_eq : U * Z = c.E.val ^ h • Q.map ainfToBPlus
  /-- Every `x` over `A_inf` with `U y = E ^ h x` for some `y` over `c.bicommutant` is `Q s` with
  `s` over `c.S`. -/
  exists_mulVec_eq : ∀ (x : d → Ainf) (y : d → BPlus), (∀ i : d, y i ∈ c.bicommutant) →
    U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x → ∃ s : d → c.S, Q *ᵥ (↑) ∘ s = x
  /-- If `U y = E ^ h x` with `y` over `B⁺`, `p ∤ δ` and `l Q = δ g`, then `δ` divides `l · x`. -/
  dvd_dotProduct : ∀ (x : d → Ainf) (y : d → BPlus), U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
    ∀ (δ : Ainf) (l g : d → Ainf), ¬↑p ∣ δ → l ᵥ* Q = δ • g → δ ∣ l ⬝ᵥ x

namespace IsPeriodMatrix

/-- A period matrix acts injectively on vectors over `B⁺`, since `U W` is a nonzero scalar
matrix. -/
lemma mulVec_injective (hU : c.IsPeriodMatrix U h v) : Injective U.mulVec := by
  obtain ⟨W, hW⟩ := hU.exists_mul_eq_smul_one
  refine mulVec_injective_of_det_ne_zero fun h_det ↦ ?_
  have h_det_eq : ((c.E * tau) ^ h • (1 : Matrix d d BPlus)).det = 0 := by
    rw [← hW, det_mul, h_det, zero_mul]
  simp [smul_def (A := BPlus), c.E_ne_zero'] at h_det_eq

/-- The field `exists_mul_eq_smul_one` read on vectors: there is a matrix `W` over `B⁺` with
`U (W x) = (E τ) ^ h x` for every vector `x`. -/
lemma exists_mulVec_mulVec_eq_smul (hU : c.IsPeriodMatrix U h v) :
    ∃ W : Matrix d d BPlus, ∀ x : d → BPlus, U *ᵥ W *ᵥ x = (c.E * tau) ^ h • x := by
  obtain ⟨W, hW⟩ := hU.exists_mul_eq_smul_one
  exact ⟨W, fun x ↦ by rw [mulVec_mulVec, hW, smul_mulVec, one_mulVec]⟩

/-- A single power `p ^ m` puts every vector `w` with `U (c.extendToBPlus f ∘ y) = E ^ h w` into
`amaxImage`, where `y` over `B⁺` runs through the solutions of `U y = E ^ h x` with `x` over
`A_inf`, and `f` through the `S`-linear maps `A_inf → A_inf`. -/
lemma exists_pow_mul_mem_amaxImage (hU : c.IsPeriodMatrix U h v) :
    ∃ m : ℕ, ∀ {x : d → Ainf} {y w : d → BPlus} {f : Ainf →ₗ[c.S] Ainf},
      U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
      U *ᵥ c.extendToBPlus f ∘ y = c.E.val ^ h • w →
      ∀ i : d, p ^ m * w i ∈ amaxImage := by
  obtain ⟨W, hW⟩ : ∃ W : Matrix d d BPlus, ∀ x : d → BPlus, U *ᵥ W *ᵥ x = (c.E * tau) ^ h • x :=
    hU.exists_mulVec_mulVec_eq_smul
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ {y w : d → BPlus}, W *ᵥ y = (c.E * tau) ^ h • w →
      (∀ i : d, y i ∈ amaxImage) → ∀ i : d, p ^ n * w i ∈ amaxImage :=
    exists_p_pow_mul_mem_amaxImage W h c.associated_E_mul_tau_mu.dvd
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ {y w : d → BPlus}, U *ᵥ y = c.E.val ^ h • w →
      (∀ i : d, y i ∈ amaxImage) → ∀ i : d, p ^ k * w i ∈ amaxImage :=
    exists_p_pow_mul_mem_amaxImage U h (dvd_of_mul_right_dvd c.associated_E_mul_tau_mu.dvd)
  refine ⟨k + n, fun {x y w f} hy hw i ↦ ?_⟩
  -- `W` inverts `U` up to `(E τ) ^ h`, so `p ^ n y` is integral; `c.extendToBPlus f` preserves
  -- `amaxImage`
  have hWU : W *ᵥ U *ᵥ y = (c.E * tau) ^ h • y := hU.mulVec_injective (by rw [hW, mulVec_smul])
  -- the entries of `U y = E ^ h x` lie in `amaxImage`
  have hUy_int : ∀ j : d, (U *ᵥ y) j ∈ amaxImage := by aesop
  have h_eq : U *ᵥ (p ^ n • c.extendToBPlus f ∘ y) = c.E.val ^ h • p ^ n • w := by
    rw [smul_comm, ← hw, ← mulVec_smul]
  have h_hat_int (j : d) : (p ^ n • c.extendToBPlus f ∘ y) j ∈ amaxImage := by
    simpa [map_p_pow_mul] using c.extendToBPlus_mem_amaxImage f _ (hn hWU hUy_int j)
  simpa [pow_add, mul_assoc] using hk h_eq h_hat_int i

/-- Descent along Frobenius. Let `U` be a period matrix of height `h` with Frobenius factor `v` for
the chart `c` (`IsPeriodMatrix`), and let `f` be a `c.S`-linear map of `A_inf`. Suppose
`U y = E ^ h x` with `x` over `A_inf`, and `U (c.extendToBPlus f ∘ y) = E ^ h w`. Then there are
`x'`, `y'`, `w'`, `f'` satisfying the same two equations with `φ w' = v E ^ h w`, where `φ` is
`frobEnd`. The proof takes `x' = φ⁻¹ (v E ^ h x)` and `f' = φ⁻¹ f φ`. -/
lemma exists_frobenius_preimage (hU : c.IsPeriodMatrix U h v) {x : d → Ainf} {y w : d → BPlus}
    {f : Ainf →ₗ[c.S] Ainf} (hy : U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x)
    (hw : U *ᵥ c.extendToBPlus f ∘ y = c.E.val ^ h • w) :
    ∃ (x' : d → Ainf) (y' w' : d → BPlus) (f' : Ainf →ₗ[c.S] Ainf),
      U *ᵥ y' = c.E.val ^ h • ainfToBPlus ∘ x' ∧
      U *ᵥ c.extendToBPlus f' ∘ y' = c.E.val ^ h • w' ∧
      ∀ i : d, frobEnd (w' i) = (v * c.E.val ^ h) • w i := by
  -- Solve `U y' = E ^ h x'` by `y' = τ ^ (-h) W x'`, which lies over `B⁺` because `φ (W x')` is
  -- divisible by `φ(τ) ^ h`; then apply `φ` to the equation of `w'` and cancel `φ(E) ^ h`.
  obtain ⟨W, hW⟩ := hU.exists_mulVec_mulVec_eq_smul
  obtain ⟨F, F', hF, hF', hUF⟩ := hU.exists_frob
  have φ_inj : Injective (frobEnd : Ainf → Ainf) := frobEnd_bijective.injective
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Ainf → Ainf, ∀ a : Ainf, frobEnd (ψ a) = a :=
    frobEnd_bijective.surjective.hasRightInverse
  let x' : d → Ainf := ψ ∘ (v • c.E.val ^ h • x)
  -- apply `φ` to `U a = r x'` and use `φ U = v U F`
  have h_frob {r : Ainf} {a : d → BPlus} (ha : U *ᵥ a = r • ainfToBPlus ∘ x') :
      F *ᵥ frobEnd ∘ a = frobEnd (ainfToBPlus r) • y := by
    have h_map : U.map frobEnd *ᵥ frobEnd ∘ a =
        frobEnd (ainfToBPlus r) • frobEnd ∘ ainfToBPlus ∘ x' := by
      simpa [map_mulVec, funext_iff, smul_def (A := BPlus)] using congrArg (frobEnd ∘ ·) ha
    have h_x' : frobEnd ∘ ainfToBPlus ∘ x' = ((v : Ainf) * c.E.val ^ h) • ainfToBPlus ∘ x :=
      funext fun i ↦ by simp [x', hψ, smul_def (A := BPlus), Units.smul_def, mul_assoc]
    -- cancel `v` in `v U F φ(a) = φ(r) v E ^ h x = φ(r) v U y`
    apply hU.mulVec_injective
    simpa [hUF, h_x', hy, smul_mulVec, ← mulVec_mulVec, mulVec_smul, Units.smul_def,
      smul_def (A := BPlus), mul_assoc, mul_left_comm, funext_iff] using h_map
  obtain ⟨y', hUy'⟩ : ∃ y' : d → BPlus, U *ᵥ y' = c.E.val ^ h • ainfToBPlus ∘ x' :=
    exists_mulVec_eq_smul_of_frobEnd hW hF' h_frob
  let f' : Ainf →ₗ[c.S] Ainf := frobeniusConj c f φ_inj hψ
  obtain ⟨w', hw'⟩ := hU.extendToBPlus_stable f' y' ⟨_, hUy'⟩
  refine ⟨x', y', w', f', hUy', hw', fun i ↦ ?_⟩
  -- `φ f' = f φ` on `A_inf`, hence on `B⁺` for the extensions
  have h_comm : frobEnd ∘ c.extendToBPlus f' ∘ y' = c.extendToBPlus f ∘ frobEnd ∘ y' :=
    funext fun j ↦ c.frobEnd_extendToBPlus_eq_extendToBPlus_frobEnd_of_comm (fun _ ↦ hψ _) (y' j)
  -- `c.extendToBPlus f` is linear over `c.bicommutant`, which contains the entries of `F` and `φ E`
  have h_hat : F *ᵥ c.extendToBPlus f ∘ frobEnd ∘ y' =
      frobEnd (ainfToBPlus (c.E.val ^ h)) • c.extendToBPlus f ∘ y := by
    have h_φE_mem : ainfToBPlus (frobEnd c.E.val) ^ h ∈ c.bicommutant := by
      simpa using pow_mem (c.frobEnd_mem_bicommutant (c.ainfToBPlus_mem_bicommutant c.E)) h
    simpa [mulVec, dotProduct, hF, h_φE_mem, funext_iff, extendToBPlus_mul] using
      congrArg (c.extendToBPlus f ∘ ·) (h_frob hUy')
  -- apply `φ` to the equation of `w'` and cancel `φ(E) ^ h`, which is nonzero
  have h_φE_ne : frobEnd (ainfToBPlus c.E.val) ^ h ≠ 0 := by
    simp [map_eq_zero_iff _ φ_inj, c.E_ne_zero']
  refine mul_left_cancel₀ h_φE_ne ?_
  calc frobEnd (ainfToBPlus c.E.val) ^ h * frobEnd (w' i)
      = frobEnd ((c.E.val ^ h • w') i) := by simp [smul_def (A := BPlus)]
    _ = (v • U *ᵥ frobEnd (ainfToBPlus (c.E.val ^ h)) • c.extendToBPlus f ∘ y) i := by
      rw [← hw', map_mulVec, h_comm, hUF, smul_mulVec, ← mulVec_mulVec, h_hat]
    _ = frobEnd (ainfToBPlus c.E.val) ^ h * (v * c.E.val ^ h) • w i := by
      simp [hw, mulVec_smul, Units.smul_def, smul_def (A := BPlus), mul_left_comm, mul_assoc]

/-- Let `U` be a period matrix of height `h` with Frobenius factor `v` for the chart `c`
(`IsPeriodMatrix`). A single power `p ^ N` puts into the image of `A_inf` every vector `w` with
`U (c.extendToBPlus f ∘ y) = E ^ h w`, for every `c.S`-linear map `f` of `A_inf` and every `y` over
`BPlus` with `U y = E ^ h x`, `x` over `A_inf`. These vectors lie in `amaxImage` after one power of
`p` and are closed under descent along Frobenius, so `exists_Ainf_eq_of_contraction` applies. -/
lemma exists_ainfToBPlus_eq_pow_mul (hU : c.IsPeriodMatrix U h v) :
    ∃ N : ℕ, ∀ {x : d → Ainf} {y w : d → BPlus} {f : Ainf →ₗ[c.S] Ainf},
      U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
      U *ᵥ c.extendToBPlus f ∘ y = c.E.val ^ h • w →
      ∃ a : d → Ainf, ∀ i : d, ainfToBPlus (a i) = p ^ N * w i := by
  obtain ⟨m, hm⟩ := hU.exists_pow_mul_mem_amaxImage
  obtain ⟨η, hη⟩ : c.E.val ∣ xi := c.associated_E_xi.dvd
  -- `exists_Ainf_eq_of_contraction`: if `V` lies in `amaxImage` and each `a ∈ V` has
  -- `ξ ^ h a = u φ a'` with `a' ∈ V` and a fixed `u`, then `p ^ (h + 1) V` lies over `Ainf`
  let V : Set BPlus := {a | ∃ (x : d → Ainf) (y w : d → BPlus) (f : Ainf →ₗ[c.S] Ainf) (i : d),
    U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x ∧ U *ᵥ c.extendToBPlus f ∘ y = c.E.val ^ h • w ∧
      p ^ m * w i = a}
  have hV_int : ∀ a ∈ V, a ∈ amaxImage := by
    rintro _ ⟨x, y, w, f, i, hy, hw, rfl⟩
    exact hm hy hw i
  have hV_desc : ∀ a ∈ V, ∃ a' ∈ V, xi ^ h • a = (η ^ h * ↑v⁻¹ : Ainf) • frobEnd a' := by
    rintro _ ⟨x, y, w, f, i, hy, hw, rfl⟩
    obtain ⟨x', y', w', f', hy', hw', hφ⟩ := hU.exists_frobenius_preimage hy hw
    refine ⟨p ^ m * w' i, ⟨x', y', w', f', i, hy', hw', rfl⟩, ?_⟩
    -- `φ w' = v E ^ h w` and `ξ = E η`
    simp [hφ, hη, smul_smul, mul_comm _ η, mul_pow, mul_assoc]
  refine ⟨h + 1 + m, fun {x y w f} hy hw ↦ ?_⟩
  have h_lift (i : d) : ∃ a : Ainf, ainfToBPlus a = p ^ (h + 1) * (p ^ m * w i) :=
    exists_Ainf_eq_of_contraction V h _ hV_int hV_desc _ ⟨x, y, w, f, i, hy, hw, rfl⟩
  choose a ha using h_lift
  exact ⟨a, fun i ↦ by rw [ha, pow_add _ _ m, mul_assoc]⟩

/-- Let `U` over `B⁺` be a period matrix of height `h` with Frobenius factor `v`. The `x` over
`A_inf` for which `U y = E ^ h x` has a solution `y` with entries in `S_B` (`c.bicommutant`, the
closure of `S[E/p]` in `B⁺` with `p` inverted) form an `S`-module spanned by the columns of a square
matrix `Q` over `A_inf`; moreover `U Z = E ^ h Q` for a matrix `Z` with entries in `S_B`. -/
lemma exists_spanning_matrix (hU : c.IsPeriodMatrix U h v) :
    ∃ (Q : Matrix d d Ainf) (Z : Matrix d d BPlus),
      (∀ i j : d, Z i j ∈ c.bicommutant) ∧
      U * Z = c.E.val ^ h • Q.map ainfToBPlus ∧
      ∀ (x : d → Ainf) (y : d → BPlus),
        (∀ i : d, y i ∈ c.bicommutant) →
        U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
        ∃ s : d → c.S, Q *ᵥ (↑) ∘ s = x := by
  obtain ⟨u, hu, hup⟩ : ∃ u ∈ c.bicommutant, u * p = 1 := c.exists_bicommutant_mul_p_eq_one
  let g : (d → Ainf) →ₗ[Ainf] d → BPlus := c.E.val ^ h • (Algebra.linearMap Ainf BPlus).compLeft d
  let P : Submodule c.S (d → Ainf) :=
    (mulVecBilin ℕ _ U ∘ₗ c.bicommutant.val.toLinearMap.compLeft d).range.comap
      (g.restrictScalars _)
  -- each member `j` of `P` has a solution `y j` over `S_B` of `U (y j) = E ^ h j`
  have h_sol : ∀ j : P, ∃ y : d → c.bicommutant, U *ᵥ Subtype.val ∘ y = g j := P.coe_mem
  choose y hy using h_sol
  -- members of `P` and their solutions `y` have the same `Ainf`-relations
  have h_rel {b : Finset P} {a : b → Ainf} :
      ∑ j : b, a j • Subtype.val ∘ y j = 0 ↔ ∑ j : b, a j • ((j : P) : d → Ainf) = 0 := by
    have hg : Injective g := fun a₁ a₂ ↦ by simp [g, smul_def, funext_iff, c.E_ne_zero']
    rw [← hU.mulVec_injective.eq_iff, ← g.map_eq_zero_iff hg]
    simp [hy, mulVec_sum, mulVec_smul]
  -- the coordinates `c.extendedCoord i` bound the rank of `P` by `card d`
  have h_rank : Module.rank c.S P ≤ card d := rank_le_card_of_sum_smul_eq_zero_iff y h_rel
  -- `z` is injective on `P / p P`: in `Ainf` the prime `p` does not divide `z`, and `P` is
  -- `p`-saturated because `p` is a unit of `c.bicommutant`
  have h_sat (a b : P) (hab : c.z • a.val = (p : c.S) • b.val) :
      ∃ w : P, a.val = (p : c.S) • w.val := by
    obtain ⟨x, hx_mem⟩ := a
    obtain ⟨y₀, hx⟩ : ∃ y₀ : d → c.bicommutant, U *ᵥ Subtype.val ∘ y₀ = g x := hx_mem
    have h_entry (i : d) : (c.z : Ainf) * x i = p * (b : d → Ainf) i := congrFun hab i
    obtain ⟨w, rfl⟩ : (p : d → Ainf) ∣ x :=
      pi_dvd_iff.mpr fun i ↦ (prime_p.dvd_or_dvd ⟨_, h_entry i⟩).resolve_left c.not_p_dvd_z
    refine ⟨⟨w, fun i ↦ ⟨u, hu⟩ * y₀ i, ?_⟩, rfl⟩
    -- `u` inverts `p` in `S_B`, so `u y₀` solves the equation for `w`
    show U *ᵥ (u • Subtype.val ∘ y₀) = g w
    rw [mulVec_smul, hx, ← nsmul_eq_mul, map_nsmul, ← Nat.cast_smul_eq_nsmul BPlus, smul_smul, hup,
      one_smul]
  -- `P` is also `(p, z)`-adically separated, `p`-torsion free and of bounded rank, hence free
  -- over the complete ring `c.S`
  have h_sat_P (a b : P) (hab : c.z • a = (p : c.S) • b) : ∃ w : P, a = (p : c.S) • w :=
    (h_sat a b (congrArg Subtype.val hab)).imp fun _ hw ↦ Subtype.ext hw
  have h_torsion : ∀ a : P, (p : c.S) • a = 0 → (p : c.S) = 0 ∨ a = 0 := by simp
  obtain ⟨⟨κ, b⟩, -⟩ : Module.Free c.S P ∧ Module.Finite c.S P :=
    free_finite_of_rank_le rfl
      (isHausdorff_of_injective_pi c.maxIdeal P.subtype P.injective_subtype)
      h_sat_P (card d) h_rank h_torsion
  -- pad the basis `b` of `P` to a family `q` indexed by `d`
  obtain ⟨e⟩ : Nonempty (κ ↪ d) := by
    rwa [← Cardinal.le_def, b.mk_eq_rank'', Cardinal.mk_fintype]
  obtain ⟨q, hq⟩ : ∃ q : d → P, q ∘ e = b := e.injective.surjective_comp_right b
  have hZ_mem : ∀ i j : d, (of fun j i ↦ (y (q j) i).val)ᵀ i j ∈ c.bicommutant := by simp
  refine ⟨(of fun j ↦ (q j).val)ᵀ, (of fun j i ↦ (y (q j) i).val)ᵀ, hZ_mem,
    ext_col fun j ↦ hy (q j), fun x y₀ hy₀ hx ↦ ?_⟩
  -- the basis `b = q ∘ e` spans `P`, so the columns `q` do
  have h_span_b : ⟨x, fun i : d ↦ ⟨y₀ i, hy₀ i⟩, hx⟩ ∈ Submodule.span c.S (Set.range (q ∘ e)) := by
    simp [hq]
  have h_span : ⟨x, fun i : d ↦ ⟨y₀ i, hy₀ i⟩, hx⟩ ∈ Submodule.span c.S (Set.range q) :=
    Submodule.span_mono (Set.range_comp_subset_range e q) h_span_b
  obtain ⟨s, hs⟩ : ∃ s : d → c.S, ∑ i : d, s i • q i = ⟨x, fun i : d ↦ ⟨y₀ i, hy₀ i⟩, hx⟩ :=
  (Submodule.mem_span_range_iff_exists_fun _).mp h_span
  have h_vals : ∑ i : d, s i • ((q i : P) : d → Ainf) = x := by
    simpa using congrArg Subtype.val hs
  refine ⟨s, funext fun k ↦ ?_⟩
  simpa [mulVec, dotProduct, Finset.sum_apply, Subalgebra.smul_def, mul_comm] using
    congrFun h_vals k

omit [DecidableEq d] in
/-- If `p` does not divide `δ`, then `δ ∣ l · (p ^ n x)` gives `δ ∣ l · x`. -/
lemma dvd_dotProduct_of_dvd_dotProduct_pow_smul {δ : Ainf} (hδ : ¬(p : Ainf) ∣ δ)
    (l x : d → Ainf) (n : ℕ) (h_dvd : δ ∣ l ⬝ᵥ p ^ n • x) : δ ∣ l ⬝ᵥ x := by
  rw [dotProduct_smul, nsmul_eq_mul, Nat.cast_pow] at h_dvd
  exact dvd_of_dvd_prime_pow_mul prime_p hδ h_dvd

/-- The approximation step of `dvd_dotProduct_of_spanning`. Let `U` be a period matrix of height `h`
with Frobenius factor `v` for `c` (`IsPeriodMatrix`). Let `Q` over `A_inf` be such that every `x`
with `U y = E ^ h x` for some `y` over `S_B = c.bicommutant` equals `Q s` with `s` over `c.S`. Let
`U y = E ^ h x` with `x` over `A_inf` and `y` over `BPlus`, and let `l Q = δ g` over `A_inf`. Then
for some `N` and every `m`, some `z` has `l · (p ^ N x) - δ z` in the ideal `(p, ξ) ^ m` of
`A_inf`. -/
lemma exists_dotProduct_pow_smul_sub_mul_mem_span_pow (hU : c.IsPeriodMatrix U h v)
    {Q : Matrix d d Ainf}
    (hQ : ∀ (x : d → Ainf) (y : d → BPlus),
      (∀ i : d, y i ∈ c.bicommutant) →
      U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
      ∃ s : d → c.S, Q *ᵥ (↑) ∘ s = x)
    (x : d → Ainf) (y : d → BPlus) (hy : U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x) (δ : Ainf)
    (l g : d → Ainf) (hl : l ᵥ* Q = δ • g) :
    ∃ N : ℕ, ∀ m : ℕ, ∃ z : Ainf, l ⬝ᵥ p ^ N • x - δ * z ∈ span {(p : Ainf), xi} ^ m := by
  classical
  obtain ⟨u, -, hup⟩ := c.exists_bicommutant_mul_p_eq_one
  obtain ⟨N, hN⟩ := hU.exists_ainfToBPlus_eq_pow_mul
  obtain ⟨k, hk⟩ :=
    exists_p_pow_mul_mem_amaxImage U h (dvd_of_mul_right_dvd c.associated_E_mul_tau_mu.dvd)
  refine ⟨N, fun m ↦ ?_⟩
  -- the vectors `x' i = p ^ N E ^ (-h) U (c.extendedCoord i ∘ y)` lie over `Ainf`, and in `Q S ^ d`
  have h_stable : ∀ i : c.adicBasis.Index,
      ∃ w : d → BPlus, U *ᵥ c.extendedCoord i ∘ y = c.E.val ^ h • w :=
    fun i ↦ hU.extendToBPlus_stable _ y ⟨ainfToBPlus ∘ x, hy⟩
  choose w hw using h_stable
  have h_int : ∀ i : c.adicBasis.Index,
      ∃ a : d → Ainf, ∀ j : d, ainfToBPlus (a j) = p ^ N * w i j :=
    fun i ↦ hN hy (hw i)
  choose x' hx' using h_int
  have hx'_eq (i : c.adicBasis.Index) :
      U *ᵥ (p ^ N • c.extendedCoord i ∘ y) = c.E.val ^ h • ainfToBPlus ∘ x' i := by
    have h_vec : p ^ N • w i = ainfToBPlus ∘ x' i := funext fun j ↦ by simp [hx']
    rw [mulVec_smul, hw, smul_comm, h_vec]
  have h_span : ∀ i : c.adicBasis.Index, ∃ s : d → c.S, Q *ᵥ Subtype.val ∘ s = x' i :=
    fun i ↦ hQ (x' i) _ (fun _ ↦ nsmul_mem (c.extendedCoord_mem_bicommutant i _) _) (hx'_eq i)
  choose s hs using h_span
  -- expand `y` in the topological basis up to `p ^ (m + k)`
  obtain ⟨G, hG⟩ : ∃ G : Finset c.adicBasis.Index, ∀ i : d, ∃ r ∈ amaxImage,
      y i - ∑ j ∈ G, c.adicBasis.b j • c.extendedCoord j (y i) = p ^ (m + k) * r :=
    (Filter.eventually_all.mpr fun j ↦ c.eventually_approx_sum_extendedCoord (y j) (m + k)).exists
  choose r hr hyr using hG
  refine ⟨g ⬝ᵥ ∑ j ∈ G, c.adicBasis.b j • Subtype.val ∘ s j, ?_⟩
  -- as `δ g = l Q`, the difference is `l · t` for the error vector `t`
  rw [← smul_eq_mul, ← smul_dotProduct, ← hl, ← dotProduct_mulVec, ← dotProduct_sub]
  set t : d → Ainf := p ^ N • x - Q *ᵥ ∑ j ∈ G, c.adicBasis.b j • Subtype.val ∘ s j with ht
  show l ⬝ᵥ t ∈ span {(p : Ainf), xi} ^ m
  -- the error `t`, divided by `p ^ (m + k)`, has an integral solution; `hk` loses `p ^ k`, so
  -- `p ^ m` divides `t` in `Amax`, which puts `t` in `(p, ξ) ^ m` (`mem_span_pow_of_p_pow_dvd`)
  have h_error :
      U *ᵥ (p ^ N • u ^ (m + k) • (y - ∑ j ∈ G, c.adicBasis.b j • c.extendedCoord j ∘ y)) =
        c.E.val ^ h • u ^ (m + k) • ainfToBPlus ∘ t := by
    rw [mulVec_smul, mulVec_smul, mulVec_sub]
    simp [ht, hy, hw, hx', hs, G.mul_sum, G.smul_sum, smul_comm (c.E.val ^ h), ← smul_def,
      mulVec_smul, mulVec_sum, smul_sub, funext_iff]
  -- entry by entry, it suffices that `p ^ m` divides `t i` in `Amax`
  refine sum_mem fun i _ ↦ mul_mem_left _ _ (mem_span_pow_of_p_pow_dvd ?_)
  have h_mem (j : d) :
      (u ^ (m + k) • (y - ∑ i ∈ G, c.adicBasis.b i • c.extendedCoord i ∘ y)) j ∈ amaxImage := by
    simp [hyr, hr, hup, ← mul_assoc, ← mul_pow]
  obtain ⟨a, ha⟩ : p ^ k * (u ^ (m + k) • ainfToBPlus ∘ t) i ∈ amaxImage :=
    hk h_error (fun j ↦ nsmul_mem (h_mem j) _) i
  -- multiply `ha` by `p ^ m`: as `u p = 1`, the image of `p ^ m a` in `B⁺` is that of `t i`
  have h_t : ainfToBPlus (t i) =
      (p : BPlus) ^ m * (IsScalarTower.toAlgHom Ainf Amax BPlus).toRingHom a := by
    rw [ha]
    simp [← pow_add, ← mul_assoc, ← mul_pow, hup, mul_comm _ u]
  refine ⟨a, injective_Amax_BPlus ?_⟩
  show ainfToBPlus (t i) = (IsScalarTower.toAlgHom Ainf Amax BPlus).toRingHom ((p : Amax) ^ m * a)
  rwa [map_mul, map_pow, map_natCast]

/-- Let `U` be a period matrix of height `h` (`hU`), and let `Q` span the solutions over
`c.bicommutant` (`hQ`): every `x` over `A_inf` with `U y = E ^ h x` for some `y` over
`c.bicommutant` is `Q s` with `s` over `c.S`. Let `U y = E ^ h x` with `y` over `B⁺` only. If `δ`,
not divisible by `p`, divides the row `l Q` (`l Q = δ g`), then `δ` divides `l · x`. -/
lemma dvd_dotProduct_of_spanning (hU : c.IsPeriodMatrix U h v) {Q : Matrix d d Ainf}
    (hQ : ∀ (x : d → Ainf) (y : d → BPlus),
      (∀ i : d, y i ∈ c.bicommutant) →
      U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
      ∃ s : d → c.S, Q *ᵥ (↑) ∘ s = x)
    (x : d → Ainf) (y : d → BPlus) (hy : U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x) (δ : Ainf)
    (l g : d → Ainf) (hδ : ¬↑p ∣ δ) (hl : l ᵥ* Q = δ • g) :
    δ ∣ l ⬝ᵥ x := by
  -- `δ` divides `l · (p ^ N x)` as the ideal of `δ` is closed for the `(p, ξ)`-adic topology
  -- (`dvd_of_forall_exists_sub_mem_span_pow`); `p ∤ δ` then removes `p ^ N`.
  obtain ⟨N, h_approx⟩ := hU.exists_dotProduct_pow_smul_sub_mul_mem_span_pow hQ x y hy δ l g hl
  exact dvd_dotProduct_of_dvd_dotProduct_pow_smul hδ l x N
    (dvd_of_forall_exists_sub_mem_span_pow prime_p.not_isUnit prime_xi.not_isUnit hδ h_approx)

/-- Every period matrix `U` has a basis `Q`, `Z` in the sense of `New.Lift.Chart.IsPeriodBasis`:
the nonsingular `Q` over `A_inf` spans the `x` with `U y = E ^ h x` solvable over `c.bicommutant`,
and `U Z = E ^ h Q`. -/
lemma exists_basis (hU : c.IsPeriodMatrix U h v) :
    ∃ (Q : Matrix d d Ainf) (Z : Matrix d d BPlus), c.IsPeriodBasis U h Q Z := by
  obtain ⟨Q, Z, hZ, hUZ, hQ⟩ := hU.exists_spanning_matrix
  have h_dvd := hU.dvd_dotProduct_of_spanning hQ
  refine ⟨Q, Z, ⟨?_, hZ, hUZ, hQ, h_dvd⟩⟩
  -- if `l Q = 0`, every power of `z` divides `τ ^ h l x`, for all `x`; only `0` is divisible by
  -- all powers of `z`, so `l = 0`
  obtain ⟨W, hW⟩ := hU.exists_mulVec_mulVec_eq_smul
  rw [Ne, ← exists_vecMul_eq_zero_iff]
  rintro ⟨l, hl_ne, hl⟩
  refine hl_ne (dotProduct_eq_zero _ fun x ↦ ?_)
  -- `W x` solves `U y = E ^ h (τ ^ h x)`, and `z ^ n` divides the row `l Q = 0`
  have hW_sol : U *ᵥ (W *ᵥ ainfToBPlus ∘ x) = c.E.val ^ h • ainfToBPlus ∘ (tau ^ h • x) := by
    simp [hW, smul_def, mul_pow, mul_assoc, funext_iff]
  have h_pow (n : ℕ) : c.z.val ^ n ∣ l ⬝ᵥ tau ^ h • x :=
    h_dvd _ _ hW_sol _ l 0 (c.not_p_dvd_z ∘ prime_p.dvd_of_dvd_pow) (by simp [hl])
  have h_zero : ainfToBPlus (l ⬝ᵥ tau ^ h • x) = 0 :=
    c.eq_zero_of_z_pow_dvd fun n ↦ by
      rw [← map_pow]
      exact map_dvd ainfToBPlus (h_pow n)
  -- `ainfToBPlus` is injective and `τ ≠ 0`
  have h_smul : l ⬝ᵥ tau ^ h • x = tau ^ h * l ⬝ᵥ x := by rw [dotProduct_smul, smul_eq_mul]
  simpa [h_smul, tau_ne_zero] using h_zero

end IsPeriodMatrix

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

namespace New.Lift.Chart

open _root_.GRHReadable.New.Period _root_.Module _root_.GRHReadable.Function _root_.Function _root_.Algebra _root_.GRHReadable.Matrix _root_.Matrix _root_.RingHom _root_.Algebra.RingHom _root_.GRHReadable.New.Period.BdRPlus _root_.algebraMap _root_.Basis _root_.Module.Basis

variable {p : ℕ} [ThePrime p] {T Γ ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Group Γ] [Fintype ι]
  [DecidableEq ι] [𝒥 : OverGp Γ p] {ρ : Representation ℤ_[p] Γ T} (a b : ℕ) {c : Chart}

/-- The columns of `M` are the coordinates, in the basis `e`, of vectors of `B ⊗ T` fixed by `Γ`:
`ρ(g) * g M = M`, where `ρ(g)` is the matrix of `ρ g` in `e` and `g` acts on entries through
`toGp`. -/
def _root_.GRHReadable.New.Period.HasInvariantColumns (ρ : Representation ℤ_[p] Γ T) (e : Basis ι ℤ_[p] T)
    {B : Type} [CommRing B] [Algebra ℤ_[p] B] [SMul (Gp p) B] (M : Matrix ι ι B) : Prop :=
  ∀ g : Γ, (repMatrix ρ e g).map (algebraMap ℤ_[p] B) * M.map (toGp g • ·) = M

/-- `U` over `BPlus` is the period matrix of `ρ` in the basis `e` made from the matrix `M` over
`Bmax` with invariant columns by the factor `(E τ) ^ a`. Here `v` is the unit `μ / (E τ)`. Its
height is `a + b` and its Frobenius factor is `v ^ a`. -/
structure IsPeriodMatrixOf (ρ : Representation ℤ_[p] Γ T) (a b : ℕ) (c : Chart)
    (e : Basis ι ℤ_[p] T) (M : Matrix ι ι Bmax) (U : Matrix ι ι BPlus) (v : Ainfˣ) : Prop where
  /-- The columns of `M` are invariant vectors. -/
  hasInvariantColumns : HasInvariantColumns ρ e M
  /-- The unit `v` is `μ / (E τ)`. -/
  E_mul_tau_mul : c.E * tau * v.val = mu
  /-- `U` is a period matrix of height `a + b` with Frobenius factor `v ^ a`. -/
  isPeriodMatrix : c.IsPeriodMatrix U (a + b) (v ^ a)
  /-- `U = (E τ) ^ a M` over `Bmax`. -/
  map_eq_smul : U.map (algebraMap BPlus Bmax) = (c.E * tau) ^ a • M

/-- The action of an element of `FrobGal` on matrices over `Bmax`, entry by entry; `(.ofAdd n, 1)`
acts as `φ ^ n` and `(1, g)` as `g` in `Gal(ℚ̄_p/ℚ_p)`. -/
noncomputable abbrev _root_.GRHReadable.New.Period.matrixAction (m : FrobGal) :
    Matrix ι ι Bmax →+* Matrix ι ι Bmax :=
  (MulSemiringAction.toRingHom FrobGal Bmax m).mapMatrix

/-- The twist `φ ^ n M` of an invertible matrix over `Bmax` by a power of Frobenius. -/
noncomputable abbrev _root_.GRHReadable.New.Period.frobTwist (n : ℕ) (M : GL ι Bmax) : GL ι Bmax :=
  Units.map (matrixAction (.ofAdd n, 1)).toMonoidHom M

/-- A crystalline `ρ` (`Bmax ⊗ T` has a `Bmax`-basis of `Γ`-invariant vectors) has an invertible
matrix over `Bmax` with invariant columns. -/
lemma _root_.GRHReadable.New.Period.IsCrystalline.exists_hasInvariantColumns (h : IsCrystalline ρ)
    (e : Basis ι ℤ_[p] T) : ∃ M : GL ι Bmax, HasInvariantColumns ρ e M.val := by
  -- `M` holds the coordinates, in the basis `e`, of a basis of invariant vectors.
  obtain ⟨s, u, hu⟩ := h.exists_basis le_top
  let u' : Basis ι Bmax (TensorProduct ℤ_[p] Bmax T) := u.reindex (u.indexEquiv (e.baseChange Bmax))
  have hu' (g : Γ) (i : ι) : tensorAction Bmax (toGp g) (ρ g) (u' i) = u' i := by
    simpa [u'] using hu _ g
  let : Invertible ((e.baseChange Bmax).toMatrix u') := (e.baseChange Bmax).invertibleToMatrix u'
  exact ⟨unitOfInvertible ((e.baseChange Bmax).toMatrix u'), fun g ↦ ext_col fun i ↦
    (equivFun_tensorAction ρ e g (u' i)).symm.trans
      (congrArg (e.baseChange Bmax).equivFun (hu' g i))⟩

section InvariantColumns

variable {e : Basis ι ℤ_[p] T}

/-- Frobenius commutes with the Galois action, so `φ ^ n M` has invariant columns if `M` has. -/
lemma _root_.GRHReadable.New.Period.HasInvariantColumns.frobTwist {M : GL ι Bmax}
    (hM : HasInvariantColumns ρ e M.val) (n : ℕ) :
    HasInvariantColumns ρ e (frobTwist n M).val := by
  intro g
  have h_inv : (repMatrix ρ e g).map (↑) * matrixAction (1, toGp g) M.val = M.val := hM g
  show (repMatrix ρ e g).map (↑) * matrixAction (1, toGp g) (Period.frobTwist n M).val =
    (Period.frobTwist n M).val
  refine .trans ?_ (congrArg (matrixAction (.ofAdd n, 1)) h_inv)
  simp [comp_def, smul_smul]

/-- An invertible matrix `M` over `Bmax` with invariant columns has a Hodge frame
`M Y = W diag (t ^ k i)` with `Y` fixed by `Γ`, and this product has invariant columns. -/
lemma _root_.GRHReadable.New.Period.HasInvariantColumns.exists_hodge_frame {M : GL ι Bmax}
    (hM : HasInvariantColumns ρ e M.val) :
    ∃ (Y : SpecialLinearGroup ι (PadicAlgCl p)) (W : GL ι BdRPlus) (k : ι → ℤ),
      (∀ g : Γ, Y.val.map (toGp g) = Y.val) ∧
      M.val.map (algebraMap Bmax BdR) * Y.val.map (algebraMap (PadicAlgCl p) BdR) =
        hodgeMatrix W.val k ∧
      HasInvariantColumns ρ e (hodgeMatrix W.val k) := by
  have hM_dR : HasInvariantColumns ρ e (M.val.map (algebraMap Bmax BdR)) := fun g ↦ by
    refine .trans ?_ (congrArg (fun X : Matrix ι ι Bmax ↦ X.map (ofId Bmax BdR)) (hM g))
    simp [comp_def]
  obtain ⟨Y, W', k, h_frame⟩ :=
    Period.exists_isHodgeFrame Γ le_top (M.isUnit.map (mapMatrix _)) hM_dR
  obtain ⟨W, rfl⟩ := h_frame.isUnit
  exact ⟨Y, W, k, Filter.eventually_top.mp h_frame.eventually_map_eq, h_frame.mul_map_eq,
    Filter.eventually_top.mp h_frame.eventually_mul_smul_eq⟩

/-- If `W diag (t ^ k i)` has invariant columns, then each `k i` is a Hodge–Tate jump of `ρ`. -/
lemma _root_.GRHReadable.New.Period.HasInvariantColumns.jump_ne_zero {W : GL ι BdRPlus} {k : ι → ℤ}
    (hW : HasInvariantColumns ρ e (hodgeMatrix W.val k)) (i : ι) :
    jump ρ (ofId ℤ_[p] ℂ_[p]) (k i) ≠ 0 := by
  -- The rows of `θ(W)⁻¹` are Hodge–Tate forms of weights `k`.
  have h_jumps : HasJumps ρ (ofId ℤ_[p] ℂ_[p]) (Finset.univ.val.map k) := by
    refine (hasJumps_of_rows e (.map (thetaBdR : BdRPlus →+* ℂ_[p]) W)⁻¹ k
      (.of_forall fun g ↦ ?_)).1
    exact inv_mul_apply_of_isHodgeTateFrame (isHodgeTateFrame_of_hodgeMatrix (hW g))
  exact (h_jumps (k i)).trans_ne (by simp)

/-- A matrix `B` with `B Q = P diag (t ^ k i)`, `Q` invertible over `BdRPlus` and `s ≤ k i` for all
`i`, has entries in `hodgeFil s`. -/
lemma _root_.GRHReadable.New.Period.mem_hodgeFil_of_mul_eq_hodgeMatrix {B : Matrix ι ι BdR} {k : ι → ℤ}
    {s : ℤ} {P : Matrix ι ι BdRPlus} (Q : GL ι BdRPlus) (hk : ∀ i : ι, s ≤ k i)
    (hB : B * Q.val.map (algebraMap BdRPlus BdR) = hodgeMatrix P k) (i l : ι) :
    B i l ∈ hodgeFil s := by
  rw [(Q.map _).eq_mul_inv_iff_mul_eq.mpr hB]
  refine sum_mem fun m _ ↦ hodgeFil_anti (hk m) ?_
  simp [mem_hodgeFil, ← map_inv, field, ← map_mul, hodgeMatrix]

omit [Fintype ι] [DecidableEq ι] in
/-- If all Frobenius twists of `B` have entries in `hodgeFil (-m)`, then `(E τ) ^ m B` lies over
`BPlus`. -/
lemma exists_map_eq_pow_smul (c : Chart) (B : Matrix ι ι Bmax) (m : ℕ)
    (hB : ∀ (n : ℕ) (i l : ι),
      algebraMap Bmax BdR (((.ofAdd n, 1) : FrobGal) • B i l) ∈ hodgeFil (-m)) :
    ∃ C : Matrix ι ι BPlus, C.map (algebraMap BPlus Bmax) = (c.E * tau) ^ m • B := by
  choose C hC using
    fun i l ↦ pow_smul_mem_range_BPlus (B i l) m c.associated_E_mul_tau_mu.dvd' fun n ↦ hB n i l
  exact ⟨of C, ext hC⟩

/-- Let the jumps of `ρ` lie in `[-a, b]` and let `M` be invertible over `Bmax` with invariant
columns. Then `(E τ) ^ a M` and `(E τ) ^ b M⁻¹` lie over `BPlus`. -/
lemma exists_map_eq_pow_smul_of_hasInvariantColumns (c : Chart) {e : Basis ι ℤ_[p] T}
    {M : GL ι Bmax} (hM : HasInvariantColumns ρ e M.val)
    (hab : ∀ k : ℤ, jump ρ (ofId ℤ_[p] ℂ_[p]) k ≠ 0 → -(a : ℤ) ≤ k ∧ k ≤ (b : ℤ)) :
    (∃ U : Matrix ι ι BPlus, U.map (algebraMap BPlus Bmax) = (c.E * tau) ^ a • M.val) ∧
      ∃ U' : Matrix ι ι BPlus, U'.map (algebraMap BPlus Bmax) = (c.E * tau) ^ b • M.inv := by
  -- Hodge frames `φ ^ n M * Y n = W n * t ^ k n` for every Frobenius twist; the `k n i` are jumps.
  choose Y W k h_fix h_hodge h_inv using fun n ↦ (hM.frobTwist n).exists_hodge_frame
  have hk (n : ℕ) (i : ι) : -(a : ℤ) ≤ k n i ∧ k n i ≤ b := hab _ ((h_inv n).jump_ne_zero i)
  refine ⟨c.exists_map_eq_pow_smul _ a fun n ↦ ?_, c.exists_map_eq_pow_smul _ b fun n ↦ ?_⟩
  · exact mem_hodgeFil_of_mul_eq_hodgeMatrix (.map _ (Y n).toGL) (fun i ↦ (hk n i).left) (h_hodge n)
  · -- Invert the frame: `(φ ^ n M)⁻¹ * W n = Y n * t ^ (-k n)`.
    let N : GL ι BdR := .map (algebraMap Bmax BdR) (frobTwist n M)
    refine mem_hodgeFil_of_mul_eq_hodgeMatrix (P := (Y n).val.map (↑)) (W n)
      (fun i ↦ neg_le_neg (hk n i).right) (N.inv_mul_eq_iff_eq_mul.mpr ?_)
    -- `Y n` reaches `BdR` through `BdRPlus`; `h_hodge` writes the two casts as one map
    have h_cast : (((Y n).val.map (↑) : Matrix ι ι BdRPlus).map (↑) : Matrix ι ι BdR) =
        (Y n).val.map (algebraMap (PadicAlgCl p) BdR) := by
      simp [Matrix.map_map, comp_def, ← IsScalarTower.algebraMap_apply]
    rw [hodgeMatrix, ← mul_assoc, h_cast,
      show (N : Matrix ι ι BdR) * _ = hodgeMatrix (W n).val (k n) from h_hodge n]
    simp [zpow_ne_zero, hodgeMatrix, mul_assoc]

/-- Let `c` be a chart for `toGp` (`hc`). An element of `Bmax` fixed by `Γ` comes from
`c.bicommutant`. -/
lemma IsChartOf.exists_mem_bicommutant_of_fixed (hc : IsChartOf c 𝒥.toGp) {b : Bmax}
    (hb : ∀ g : Γ, toGp g • b = b) :
    ∃ s ∈ c.bicommutant, algebraMap BPlus Bmax s = b := by
  -- `p ^ m * b` is a constant `w` in `WittFq c.f`, and `p` has an inverse `u` in `c.bicommutant`;
  -- so `b` is the image of `u ^ m * w`.
  have h_comm : ∀ g : Γ, (1 : Bmax) * toGp g • b = toGp g • (1 : Bmax) * b := by simpa using hb
  obtain ⟨m, w, hw⟩ := exists_pow_mul_eq_wittFq_mul_of_isChartOf hc (b := b) one_ne_zero h_comm
  obtain ⟨u, hu, hup⟩ := c.exists_bicommutant_mul_p_eq_one
  -- the witness is `u ^ m * w`
  refine ⟨_, mul_mem (pow_mem hu m) (ainfToBPlus_mem_bicommutant w), ?_⟩
  have h_pow : (u * p) ^ m • b = b := by rw [hup, one_pow, one_smul]
  simpa [smul_def, mul_pow, hw, ← IsScalarTower.algebraMap_apply, mul_assoc] using h_pow

/-- Let `c` be a chart for `toGp` (`hc`). The transition matrix of two invertible matrices with
invariant columns has entries in `c.bicommutant`. -/
lemma IsChartOf.exists_transition_matrix (hc : IsChartOf c 𝒥.toGp) {e : Basis ι ℤ_[p] T}
    {M N : GL ι Bmax} (hM : HasInvariantColumns ρ e M.val) (hN : HasInvariantColumns ρ e N.val) :
    ∃ X : Matrix ι ι BPlus, (∀ i l : ι, X i l ∈ c.bicommutant) ∧
      X.map (algebraMap BPlus Bmax) = M.val⁻¹ * N.val := by
  have h_fix (g : Γ) : matrixAction (1, toGp g) (M.val⁻¹ * N.val) = M.val⁻¹ * N.val := by
    set σ : Matrix ι ι Bmax →+* Matrix ι ι Bmax := matrixAction (1, toGp g)
    set R : Matrix ι ι Bmax := (repMatrix ρ e g).map (algebraMap ℤ_[p] Bmax)
    have hMg : R * σ M.val = M.val := hM g
    have hNg : R * σ N.val = N.val := hN g
    have h_det : IsUnit M.val.det := isUnits_det_units M
    calc σ (M.val⁻¹ * N.val)
        = M.val⁻¹ * (R * σ M.val) * σ (M.val⁻¹ * N.val) := by
          rw [hMg, nonsing_inv_mul _ h_det, one_mul]
      _ = M.val⁻¹ * (R * σ (M.val * (M.val⁻¹ * N.val))) := by
          rw [map_mul σ M.val, mul_assoc, mul_assoc]
      _ = M.val⁻¹ * N.val := by rw [mul_nonsing_inv_cancel_left _ _ h_det, hNg]
  choose X hX_mem hX using
    fun i l ↦ hc.exists_mem_bicommutant_of_fixed fun g ↦ congrFun₂ (h_fix g) i l
  exact ⟨of X, hX_mem, ext hX⟩

/-- Let `c` be a chart of `𝒥.toGp : Γ →* G_p` (`hc`), let `M` be invertible over `Bmax` with columns
`Γ`-invariant for `ρ` in the basis `e`, and let `U` over `BPlus` have image `(c.E * tau) ^ a • M` in
`Bmax`. If `U y = E ^ n w` for some `w` over `BPlus`, then `U (c.extendToBPlus f ∘ y) = E ^ n w'`
for some `w'`. Here `c.extendToBPlus f` is the chosen extension to `BPlus` of the `c.S`-linear map
`f` of `A_inf`. -/
lemma IsChartOf.exists_mulVec_extendToBPlus_eq_smul (hc : IsChartOf c 𝒥.toGp) {e : Basis ι ℤ_[p] T}
    {M : GL ι Bmax} {U : Matrix ι ι BPlus}
    (hM : HasInvariantColumns ρ e M.val)
    (hU : U.map (algebraMap BPlus Bmax) = (c.E * tau) ^ a • M.val) {n : ℕ}
    (f : Ainf →ₗ[c.S] Ainf) {y : ι → BPlus}
    (hy : ∃ w : ι → BPlus, U *ᵥ y = c.E.val ^ n • w) :
    ∃ w : ι → BPlus, U *ᵥ c.extendToBPlus f ∘ y = c.E.val ^ n • w := by
  obtain ⟨Y, W, k, hY, h_hodge, -⟩ := hM.exists_hodge_frame
  -- The rows of `Y⁻¹` lie over the fixed field, so `c.extendToBPlus f` multiplies the `l`-th
  -- coordinate of `Y⁻¹ y` by some `s l` in `BdRPlus`.
  have hY_mem (l i : ι) : Y⁻¹.val l i ∈ localFieldOf Γ := by
    rintro ⟨_, g, rfl⟩
    -- `g` fixes the entries of `Y`, hence those of its adjugate `Y⁻¹`
    have h_adj : Y.val.adjugate.map (toGp g) = Y.val.adjugate :=
      ((toGp g).toAlgHom.map_adjugate Y.val).trans (congrArg adjugate (hY g))
    exact congrFun₂ h_adj l i
  have h_dvd_row (l : ι) :
      ∑ i : ι, Y⁻¹.val l i * algebraMap BPlus BdRPlus (y i) ∣
        ∑ i : ι, (Y⁻¹.val l i : BdRPlus) * c.extendToBPlus f (y i) :=
    hc.dvd_extendToBPlus (Y⁻¹.val l) (hY_mem l) f y
  choose s hs using h_dvd_row
  -- Divisibility by `E ^ n` in `BPlus` is divisibility by `ξ ^ n` in `BdRPlus`.
  have h_dvd_iff (x : ι → BPlus) : (∃ w : ι → BPlus, x = c.E.val ^ n • w) ↔
      ∀ i : ι, algebraMap Ainf BdRPlus xi ^ n ∣ algebraMap BPlus BdRPlus (x i) := by
    simp [smul_def, ← dvd_def, pi_dvd_iff, ← xi_pow_dvd_iff,
      (c.associated_E_xi.map _).pow_pow.dvd_iff_dvd_left]
  rw [h_dvd_iff] at hy ⊢
  intro i
  have hU_dR : U.map (fun x ↦ algebraMap BPlus BdR x) =
      (c.E * tau) ^ a • M.val.map (algebraMap Bmax BdR) := by
    simpa [ofId, comp_def, ← IsScalarTower.algebraMap_apply, AlgHom.map_smul_of_tower] using
      congrArg (ofId Bmax BdR).mapMatrix hU
  have hM_dR : M.val.map (algebraMap Bmax BdR) =
      hodgeMatrix W.val k * Y.val.adjugate.map (algebraMap (PadicAlgCl p) BdR) := by
    simpa [← map_inv] using (Y.toGL.map _).eq_mul_inv_iff_mul_eq.mpr h_hodge
  have hs_dR (l : ι) :
      ∑ j, algebraMap (PadicAlgCl p) BdR (Y.val.adjugate l j) *
          algebraMap BPlus BdR (c.extendToBPlus f (y j)) =
        (∑ j, algebraMap (PadicAlgCl p) BdR (Y.val.adjugate l j) * algebraMap BPlus BdR (y j)) *
          algebraMap BdRPlus BdR (s l) := by
    simpa [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap BdRPlus BdR) (hs l)
  -- As `U = (E τ) ^ a W t ^ k Y⁻¹` over `BdR`, `U (c.extendToBPlus f ∘ y) = W diag(s) W⁻¹ (U y)`.
  have h_mulVec_extend : ((W.val * diagonal s * W.inv) *ᵥ algebraMap BPlus BdRPlus ∘ (U *ᵥ y)) i =
      algebraMap BPlus BdRPlus ((U *ᵥ c.extendToBPlus f ∘ y) i) := by
    simp [RingHom.map_mulVec, ← coe_inj _ BdR, mul_assoc, comp_def,
      ← IsScalarTower.algebraMap_apply]
    simp [hU_dR, hM_dR, ← mul_assoc, hodgeMatrix, smul_mulVec]
    -- As `U = (E τ) ^ a W t ^ k adj(Y)` over `BdR`, both sides are `(E τ) ^ a W` times a vector.
    show (c.E.val * tau) ^ a •
        (((W.val.map (algebraMap BdRPlus BdR) *
            diagonal fun j ↦ algebraMap BdRPlus BdR (s j) * (tUnit : BdR) ^ k j) *
          Y.val.adjugate.map (algebraMap (PadicAlgCl p) BdR)) *ᵥ
          fun j ↦ algebraMap BPlus BdR (y j)) i =
      (c.E.val * tau) ^ a •
        (((W.val.map (algebraMap BdRPlus BdR) * diagonal fun j ↦ (tUnit : BdR) ^ k j) *
          Y.val.adjugate.map (algebraMap (PadicAlgCl p) BdR)) *ᵥ
          fun j ↦ algebraMap BPlus BdR (c.extendToBPlus f (y j))) i
    -- Row by row (`hs_dR`), `adj(Y)` times the extended vector is `diag(s)` times `adj(Y) y`.
    have h_rows : Y.val.adjugate.map (algebraMap (PadicAlgCl p) BdR) *ᵥ
          (fun j ↦ algebraMap BPlus BdR (c.extendToBPlus f (y j))) =
        (diagonal fun l ↦ algebraMap BdRPlus BdR (s l)) *ᵥ
          (Y.val.adjugate.map (algebraMap (PadicAlgCl p) BdR) *ᵥ
            fun j ↦ algebraMap BPlus BdR (y j)) := by
      ext l
      rw [mulVec_diagonal]
      simpa [mulVec, dotProduct, mul_comm] using hs_dR l
    have h_diag : (diagonal fun j ↦ algebraMap BdRPlus BdR (s j) * (tUnit : BdR) ^ k j) =
        (diagonal fun j ↦ (tUnit : BdR) ^ k j) * diagonal fun j ↦ algebraMap BdRPlus BdR (s j) := by
      rw [diagonal_mul_diagonal]
      exact congrArg diagonal (funext fun j ↦ mul_comm _ _)
    rw [h_diag]
    simp only [← mulVec_mulVec, h_rows]
  -- the left side of `h_mulVec_extend` combines the entries of `U y`, each divisible by `ξ ^ n`
  rw [← h_mulVec_extend]
  exact Finset.dvd_sum fun l _ ↦ (hy l).mul_left _

end InvariantColumns

/-- Let `c` be a chart of `𝒥.toGp : Γ → G_p` (`hc`), let `ρ` be crystalline with Hodge–Tate jumps at
the identity embedding in `[-a, b]`, and let `e` be a `ℤ_p`-basis of `T`. Then there are an
invertible matrix `M` over `Bmax`, whose columns (in the basis `e`) are invariant under
`toGp g ⊗ ρ g` for all `g`, and a unit `v = μ / (E τ)` of `Ainf`. With these, `U = (E τ) ^ a M` is a
period matrix of `ρ` over `BPlus` of height `a + b` with Frobenius factor `v ^ a`
(`IsPeriodMatrixOf`).

This does part of the work usually done by Kisin's theorem on the module attached to a crystalline
lattice: it supplies only a period matrix over `B⁺` for jumps in `[-a, b]`, not the Frobenius-stable
submodule itself. -/
lemma IsChartOf.exists_isPeriodMatrixOf (hc : IsChartOf c 𝒥.toGp) (h : IsCrystalline ρ)
    (e : Basis ι ℤ_[p] T)
    (hab : ∀ k : ℤ, jump ρ (ofId ℤ_[p] ℂ_[p]) k ≠ 0 → -(a : ℤ) ≤ k ∧ k ≤ (b : ℤ)) :
    ∃ (M : GL ι Bmax) (U : Matrix ι ι BPlus) (v : Ainfˣ),
      c.IsPeriodMatrixOf ρ a b e M.val U v := by
  -- Take `M` with invariant columns. Then `U = (E τ) ^ a M` and `U' = (E τ) ^ b M⁻¹` lie over
  -- `BPlus`, and it remains to check the four fields of `IsPeriodMatrix`.
  let incl : Matrix ι ι BPlus →ₐ[BPlus] Matrix ι ι Bmax := (ofId BPlus Bmax).mapMatrix
  have incl_inj : Injective incl := map_injective injective_BPlus_Bmax
  obtain ⟨v, hv⟩ : ∃ v : Ainfˣ, c.E * tau * v = mu := c.associated_E_mul_tau_mu
  obtain ⟨w, hw_mem, hw⟩ : ∃ w ∈ c.bicommutant, w * Chart.ainfToBPlus (c.φ c.E) = 1 :=
    c.exists_bicommutant_mul_phi_E_eq_one
  obtain ⟨M, hM⟩ := h.exists_hasInvariantColumns e
  obtain ⟨⟨U, hU⟩, U', hU'⟩ :
      (∃ U : Matrix ι ι BPlus, incl U = (c.E * tau) ^ a • M.val) ∧
        ∃ U' : Matrix ι ι BPlus, incl U' = (c.E * tau) ^ b • M.inv :=
    c.exists_map_eq_pow_smul_of_hasInvariantColumns a b hM hab
  have hU_smul (m : FrobGal) :
      incl (m • U) = (m • c.E.val * m • tau) ^ a • matrixAction m M.val := by
    ext i l
    simpa [incl, smul_def] using congrArg (fun A : Matrix ι ι Bmax ↦ m • A i l) hU
  -- The Frobenius matrix of `U` is `φ E ^ a • X`, with `X = M⁻¹ φ M` and left inverse
  -- `w ^ a • X'`.
  obtain ⟨X, hX_mem, hX⟩ :
      ∃ X : Matrix ι ι BPlus, (∀ i l : ι, X i l ∈ c.bicommutant) ∧
        incl X = M.val⁻¹ * (frobTwist 1 M).val :=
    hc.exists_transition_matrix hM (hM.frobTwist 1)
  obtain ⟨X', -, hX'⟩ :
      ∃ X' : Matrix ι ι BPlus, (∀ i l : ι, X' i l ∈ c.bicommutant) ∧
        incl X' = (frobTwist 1 M).val⁻¹ * M.val :=
    hc.exists_transition_matrix (hM.frobTwist 1) hM
  have hX'X : X' * X = 1 := incl_inj <| by
    rw [map_mul, map_one, hX, hX', mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnits_det_units M),
      nonsing_inv_mul _ (isUnits_det_units _)]
  -- The four fields of `IsPeriodMatrix`, then those of `IsPeriodMatrixOf`.
  have h_exists_inv : ∃ W : Matrix ι ι BPlus, U * W = (c.E * tau) ^ (a + b) • 1 :=
    ⟨U', incl_inj <| by simp [hU, hU', pow_add, mul_comm, smul_smul, AlgHom.map_smul_of_tower]⟩
  have h_exists_frob : ∃ F F' : Matrix ι ι BPlus, (∀ i j : ι, F i j ∈ c.bicommutant) ∧
      F' * F = 1 ∧ U.map frobEnd = v ^ a • (U * F) := by
    refine ⟨Chart.ainfToBPlus (c.φ c.E) ^ a • X, w ^ a • X', ?_, ?_, incl_inj ?_⟩
    · simp [hX_mem, mul_mem, pow_mem]
    · rw [smul_mul_smul, ← mul_pow, hw, hX'X, one_pow, one_smul]
    · -- `φ (E τ) = φ E * μ = φ E * v * E τ`
      refine (hU_smul _).trans ?_
      simp [Units.smul_def, hU, hX, ← hv, φ, FrobGal.smul_def, mul_assoc, AlgHom.map_smul_of_tower]
      -- both sides are `(φ E · E τ v) ^ a` times `φ M`
      show (frobEnd c.E.val * (c.E.val * (tau * v.val))) ^ a • matrixAction (.ofAdd 1, 1) M.val =
        v.val ^ a • Chart.ainfToBPlus (frobEnd c.E.val) ^ a • (c.E.val * tau) ^ a •
          matrixAction (.ofAdd 1, 1) M.val
      module
  have h_exists_gal (g : Gp p) (hg : c.FixesThetaZ g) :
      ∃ R : Matrix ι ι Ainf, R.map Chart.ainfToBPlus * g • U = U := by
    -- An element fixing the chart comes from `Γ`; the factor `r` is `E τ / g (E τ)`.
    obtain ⟨g, rfl⟩ : ∃ g' : Γ, toGp g' = g := hc g hg
    obtain ⟨r, hr⟩ : ∃ r : Ainfˣ, toGp g • c.E.val * toGp g • tau * r = c.E.val * tau :=
      (c.associated_smul_E (toGp g)).symm.mul_mul associated_smul_tau
    have h_act : incl (toGp g • U) =
        (toGp g • c.E.val * toGp g • tau) ^ a • matrixAction (1, toGp g) M.val :=
      hU_smul (1, toGp g)
    have h_incl :
        incl ((r.val ^ a • (repMatrix ρ e g).map (↑) : Matrix ι ι Ainf).map Chart.ainfToBPlus) =
          r.val ^ a • (repMatrix ρ e g).map (algebraMap ℤ_[p] Bmax) := by
      ext i j
      simp [incl, Matrix.smul_apply, smul_def (A := Bmax), ← IsScalarTower.algebraMap_apply]
    refine ⟨r.val ^ a • (repMatrix ρ e g).map (↑), incl_inj ?_⟩
    rw [map_mul, h_act, hU, h_incl, smul_mul_smul, ← mul_pow, mul_comm, hr,
      show (repMatrix ρ e g).map (↑) * matrixAction (1, toGp g) M.val = M.val from hM g]
    -- the two sides agree up to unfolding instances
    rfl
  exact ⟨M, U, v,
    { hasInvariantColumns := hM
      E_mul_tau_mul := hv
      isPeriodMatrix :=
        { exists_mul_eq_smul_one := h_exists_inv
          exists_frob := h_exists_frob
          exists_gal := h_exists_gal
          extendToBPlus_stable := fun f y ↦ hc.exists_mulVec_extendToBPlus_eq_smul a hM hU f }
      map_eq_smul := hU }⟩

end New.Lift.Chart
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.PeriodMatrixFrame
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- Let R: S → D be a homomorphism to a nontrivial semiring and X a set of vectors over S. If
R(t·x) = 0 for all x in X forces R(t) = 0, some square matrix N with rows in X has R(det N)
≠ 0. -/
lemma exists_det_ne_zero {S D : Type*} [CommRing S] [Semiring D] [Nontrivial D] (R : S →+* D)
    (X : Set (d → S)) (h_sep : ∀ t : d → S, (∀ x ∈ X, R (t ⬝ᵥ x) = 0) → ∀ i : d, R (t i) = 0) :
    ∃ N : Matrix d d S, R (det N) ≠ 0 ∧ ∀ k : d, N k ∈ X := by
  -- Among the matrices with `R (det N) ≠ 0` take one whose set of rows in `X` is maximal.
  obtain ⟨N, hN, hmax⟩ := exists_maximalFor_of_wellFoundedGT
    (fun N : Matrix d d S ↦ R (det N) ≠ 0) (fun N ↦ {k | N k ∈ X}) ⟨1, by simp⟩
  refine ⟨N, hN, fun k ↦ by_contra fun hk ↦ hN ?_⟩
  -- If row `k` is not in `X`, column `k` of the adjugate kills `X` after `R`: its product
  -- with `x` is the determinant of `N` with row `k` replaced by `x`, which has more rows in `X`.
  have hkill (x : d → S) (hx : x ∈ X) : R ((N.adjugate · k) ⬝ᵥ x) = 0 := by
    by_contra hne
    have hdet : R (det (N.updateRow k x)) ≠ 0 := by
      simpa [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
    have h_rows_sub : {l | N l ∈ X} ⊆ {l | N.updateRow k x l ∈ X} := fun l hl ↦ by
      by_cases hlk : l = k <;> simp_all
    exact hk (hmax hdet h_rows_sub (show k ∈ {l | N.updateRow k x l ∈ X} by simpa using hx))
  -- So `R` kills that column, hence also `det N`, expanded along row `k`.
  have h_col : ∀ i : d, R (N.adjugate i k) = 0 := h_sep (N.adjugate · k) hkill
  simp [N.det_eq_sum_mul_adjugate_row k, h_col]

/-- A square matrix M of determinant 0 over a valuation ring R has a kernel vector a, with some
coordinate 1, such that g(a) = a for every ring endomorphism g of R with M·g(a) = 0 (Artin's
minimal support argument). -/
lemma _root_.GRHReadable.New.exists_mulVec_eq_zero_and_forall_comp_eq {R : Type*} [CommRing R] [IsDomain R]
    [ValuationRing R] {M : Matrix d d R} (h_det : M.det = 0) :
    ∃ (a : d → R) (ν : d), a ν = 1 ∧ M *ᵥ a = 0 ∧ ∀ g : R →+* R, M *ᵥ g ∘ a = 0 → g ∘ a = a := by
  classical
  -- Take a nonzero kernel vector `w` of minimal support.
  obtain ⟨w, ⟨hw, hMw⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun v : d → R ↦ v ≠ 0 ∧ M *ᵥ v = 0) support (exists_mulVec_eq_zero_iff.mpr h_det)
  -- Ideals of a valuation ring are totally ordered, so one coordinate `w ν` divides all others.
  have h_nonempty : Nonempty d := (ne_iff.mp hw).nonempty
  obtain ⟨ν, hν⟩ : ∃ ν : d, ∀ i : d, w ν ∣ w i := by
    simpa [mem_span_singleton] using Finite.exists_max fun i ↦ (span {w i} : Ideal R)
  -- write `w = w ν • a`
  choose a ha using hν
  generalize ht : w ν = t at ha
  obtain rfl : w = t • a := funext ha
  have ht₀ : t ≠ 0 := left_ne_zero_of_smul hw
  have haν : a ν = 1 := by simpa [ht₀] using ht
  have hMa : M *ᵥ a = 0 := by simpa [ht₀, mulVec_smul] using hMw
  refine ⟨a, ν, haν, hMa, fun g hg ↦ by_contra fun hne ↦ ?_⟩
  -- Otherwise `g ∘ a - a` is a nonzero kernel vector whose support lies in that of `t • a`
  -- but misses `ν`, against minimality.
  have hker : M *ᵥ (g ∘ a - a) = 0 := by rw [mulVec_sub, hg, hMa, sub_zero]
  have hsub : support (g ∘ a - a) ⊆ support (t • a) := by aesop
  have hν_sub : ν ∈ support (g ∘ a - a) :=
    hmin ⟨sub_ne_zero.mpr hne, hker⟩ hsub (by simp [haν, ht₀])
  -- but `(g ∘ a - a) ν = g 1 - 1 = 0`
  simp [haν] at hν_sub

/-- For a chart `c` (a Λ-algebra map Λ[[X]] → `A_inf`, Λ = `WittFq f`, sending X to z = [ϖ^♭]), let
`S = c.S` be its subring of `A_inf`, with `c.adicBasis` a (p, z)-adic topological basis of `A_inf`
over `S` whose `S`-linear coordinates are `c.adicBasis.coord i`. Let `Q` be a matrix over `A_inf`
such that, for `t` over `S`, `p` divides every entry of `Q t` only if `p` divides every entry of `t`
(`π (t i) = 0`). Then there are `N` over `S` with `p ∤ det N`, and `σ`, `τ`, such that `(N t) k` is
the coordinate `σ k` of entry `τ k` of `Q t`. -/
lemma exists_det_ne_zero_and_mulVec_eq_coord {Q : Matrix d d Ainf}
    (hsat : ∀ t : d → c.S,
      (∀ j : d, ↑p ∣ (Q *ᵥ fun i : d ↦ (t i : Ainf)) j) → ∀ i : d, π (t i).val = 0) :
    ∃ (N : Matrix d d c.S) (σ : d → c.adicBasis.Index) (τ : d → d),
      π N.det.val ≠ 0 ∧
      ∀ (k : d) (t : d → c.S),
        (N *ᵥ t) k = c.adicBasis.coord (σ k) ((Q *ᵥ fun i : d ↦ (t i : Ainf)) (τ k)) := by
  have hdot (i : c.adicBasis.Index) (j : d) (t : d → c.S) :
      t ⬝ᵥ c.adicBasis.coord i ∘ Q j = c.adicBasis.coord i ((Q *ᵥ fun l : d ↦ (t l : Ainf)) j) := by
    simp [mulVec_eq_sum, dotProduct, ← Subalgebra.smul_def]
  -- The rows `c.adicBasis.coord i ∘ Q j` separate modulo `p`, so `exists_det_ne_zero` applies to
  -- them.
  have h_sep (t : d → c.S)
      (ht : ∀ x ∈ {x : d → c.S | ∃ (i : c.adicBasis.Index) (j : d), c.adicBasis.coord i ∘ Q j = x},
        π (t ⬝ᵥ x).val = 0) : ∀ i : d, π (t i).val = 0 := by
    -- `O^♭` is separated for the `π z`-adic topology, as `z = seriesMap X` is not a unit.
    have h_haus : IsHausdorff (span {π (c.seriesMap PowerSeries.X)}) OFlat :=
      (OFlat.isHausdorff_and_shiftDiff_surjective
        (mt Ainf.isUnit_iff_isUnit_constantCoeff.mpr c.not_isUnit_z)).left
    -- All coordinates of `(Q t) j` in the adic basis lie in the kernel of `π`.
    have h_coord (j : d) (i : c.adicBasis.Index) :
        π (c.adicBasis.coord i ((Q *ᵥ fun l : d ↦ (t l : Ainf)) j)).val = 0 := by
      simpa only [hdot] using ht _ ⟨i, j, rfl⟩
    -- So `(Q t) j` lies in `maxIdeal ^ n` modulo the kernel of `π`, and its reduction is
    -- divisible by every `(π z) ^ n`, hence zero.
    refine hsat t fun j ↦ p_dvd_iff.mpr (h_haus.haus' _ fun n ↦ ?_)
    refine SModEq.zero.mpr <| mem_comap.mp <| (Submodule.restrictScalars_mem ..).mp <|
      c.adicBasis.mem_of_coord (n := n) ?_ fun i ↦ mul_mem_right _ _ (ker_le_comap π (h_coord j i))
    simp [Ideal.map_pow, ← map_le_iff_le_comap, map_span, Set.image_pair]
    rfl
  obtain ⟨N, hN, h_rows⟩ := exists_det_ne_zero (π.domRestrict c.S) _ h_sep
  -- row `k` of `N` is the functional of index `σ k` applied to row `τ k` of `Q`
  choose σ τ hστ using h_rows
  exact ⟨N, σ, τ, hN, fun k t ↦ by rw [mulVec, dotProduct_comm, ← hστ, hdot]⟩

/-- Let `ψ : S → T` be a map of commutative rings, `M` a square matrix over `S` and `s` a vector
over `S` such that `ψ` kills every entry of `M s` and `ψ (s ν) = 1` for some `ν`. Then
`ψ (det M) = 0`. -/
lemma _root_.GRHReadable.RingHom.map_det_eq_zero_of_map_mulVec_eq_zero {S T : Type*} [CommRing S]
    [CommRing T] (ψ : S →+* T) {M : Matrix d d S} {s : d → S}
    (hMs : ∀ k : d, ψ ((M *ᵥ s) k) = 0) {ν : d} (hν : ψ (s ν) = 1) : ψ M.det = 0 := by
  -- `M.map ψ` kills the vector `ψ ∘ s`, whose entry `ν` is `1`
  have h_mulVec_zero : M.map ψ *ᵥ ψ ∘ s = 0 :=
    funext fun k ↦ (ψ.map_mulVec M s k).symm.trans (hMs k)
  exact (ψ.map_det M).trans
    (det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors h_mulVec_zero (i := ν) (by simp [hν]))

omit [DecidableEq d] in
/-- Let `m ∈ FrobGal` and `C = ρ m(Q)` for matrices over `A_inf`. Then `m` maps the kernel of the
reduction of `Q` modulo `p` into the kernel of the reduction of `C`: if `π(Q) a = 0` then
`π(C) m(a) = 0`. -/
lemma map_mulVec_comp_eq_zero_of_eq_mul_smul {Q ρ C : Matrix d d Ainf} {m : FrobGal}
    {a : d → OFlat} (hC : C = ρ * m • Q) (ha : Q.map π *ᵥ a = 0) :
    C.map π *ᵥ toRingHom FrobGal OFlat m ∘ a = 0 := by
  -- `π` commutes with the action of `m`
  have h_map_smul : (m • Q).map WittVector.constantCoeff = Q.map fun x ↦ m • x.coeff 0 := rfl
  simpa [hC, ← Pi.zero_def, comp_def, map_mulVec, h_map_smul] using
    congrArg (fun v ↦ ρ.map π *ᵥ toRingHom FrobGal OFlat m ∘ v) ha

/-- Let `Q` over `Ainf` be `p`-saturated over `S` (`p` divides every entry of `Q t`, for `t` over
`S`, only if `p` divides every entry of `t`), with `Q B` a left multiple of the Frobenius twist of
`Q`, `p ∤ det B`, and `Q` a left multiple of `(1, g) • Q` for each `g` in `Gp p` fixing `S` (`g`
acts on `A_inf` as `(1, g)` in `FrobGal`). Then `p ∤ det Q`. -/
lemma not_dvd_det_of_frobenius {Q ρ : Matrix d d Ainf} {B : Matrix d d c.S}
    (hsat : ∀ t : d → c.S,
      (∀ j : d, ↑p ∣ (Q *ᵥ fun i : d ↦ (t i : Ainf)) j) → ∀ i : d, π (t i).val = 0)
    (hφ : Q * B.map (↑) = ρ * ((Multiplicative.ofAdd 1, 1) : FrobGal) • Q) (hB : π B.det.val ≠ 0)
    (hgal : ∀ g : Gp p, (∀ s : c.S, g • s.val = s) → ∃ ρ' : Matrix d d Ainf,
       Q = ρ' * ((1, g) : FrobGal) • Q) :
    ¬↑p ∣ Q.det := by
  -- Otherwise the reduction of `Q` kills a vector `a` fixed by the fixer of `S`, so approximable
  -- from `S`. This forces every component of `K = det B · det N ≠ 0` (mod `p`) to vanish.
  intro hp
  let R : c.S →+* OFlat := π.domRestrict c.S
  have hR_apply (x : c.S) : R x = (x : Ainf).coeff 0 := rfl
  obtain ⟨N, σ, τ, hN, hNQ⟩ := exists_det_ne_zero_and_mulVec_eq_coord hsat
  -- `a`: a kernel vector of `π(Q)` with `a ν = 1`, fixed by every ring map `g` with
  -- `π(Q) (g ∘ a) = 0`
  obtain ⟨a, ν, haν, ha, hfix⟩ :=
    exists_mulVec_eq_zero_and_forall_comp_eq (M := Q.map π)
      ((π.map_det Q).symm.trans (p_dvd_iff.mp hp))
  have hga (g : Gp p) (hg : ∀ s : c.S, g • s.val = s) (i : d) : g • a i = a i := by
    obtain ⟨ρ', hρ'⟩ := hgal g hg
    exact congrFun (hfix _ (map_mulVec_comp_eq_zero_of_eq_mul_smul hρ' ha)) i
  let K : OFlat := R B.det * R N.det
  refine mul_ne_zero hB hN (Perfection.ext (f := K) fun M ↦ ?_)
  -- Component `M` of the fixed vector `a` is component `M + n` of a vector `s` over `S`.
  have h_eventually : ∀ᶠ m in Filter.atTop, ∀ i : d, ∃ s : c.S,
      coeff M (a i) = coeff m (π s.val) :=
    Filter.eventually_all.mpr fun i ↦
      c.eventually_exists_coeff_eq_of_fixed (fun g hg ↦ hga g hg i) M
  have approx : ∃ n : ℕ, ∀ i : d, ∃ s : c.S, coeff M (a i) = coeff (M + n) (π s.val) :=
    ((add_right_injective M).nat_tendsto_atTop.eventually h_eventually).exists
  choose n s hs using approx
  -- `C = B · φ B ⋯ φⁿ⁻¹ B` carries `a ^ p ^ n` to the kernel, and `K · det C ∣ K ^ p ^ n`.
  have ⟨C, hCK, hCa⟩ : ∃ C : Matrix d d c.S,
      K * R (det C) ∣ K ^ p ^ n ∧ Q.map π *ᵥ C.map R *ᵥ a ^ p ^ n = 0 := by
    clear hs
    induction n with
    | zero => exact ⟨1, by simpa⟩
    | succ n ih =>
      obtain ⟨C, hCK, hCa⟩ := ih
      -- the Frobenius `(ofAdd 1, 1)` acts on `OFlat` as `frobEnd` and commutes with `R`
      have h_frob_a (y : OFlat) : ((.ofAdd 1, 1) : FrobGal) • y = frobEnd y := rfl
      have hR_phi (x : c.S) : R (c.φ x) = frobEnd (R x) := rfl
      have hCa_succ : Q.map π *ᵥ (B * C.map c.φ).map R *ᵥ a ^ p ^ (n + 1) = 0 := by
        simpa [pow_mul, Pi.pow_def, comp_def, pow_succ, ← OFlat.frobEnd_apply, ← mul_assoc,
          map_mulVec, ← hR_apply, hR_phi, h_frob_a] using
          map_mulVec_comp_eq_zero_of_eq_mul_smul hφ hCa
      refine ⟨B * C.map c.φ, ?_, hCa_succ⟩
      grw [det_mul, map_mul, pow_succ, pow_mul, ← hCK, mul_pow,
        ← pow_dvd_pow K (Fact.out : 1 < p), Dvd.intro _ (refl K)]
      simp [map_det, comp_def, ← mul_assoc, pow_succ, ← OFlat.frobEnd_apply, hR_phi]
  -- Let `ψ` be the component `M + n` of the reduction, that is `θ ∘ φ ^ (-(M + n))` modulo `p`.
  -- This component of `Q C s` vanishes; by `exists_frobE_dvd_sub_of_dvd` the vanishing passes
  -- through `S`-linear maps `A_inf → S`, so `ψ` kills `N C s`.
  let ψ : c.S →+* ModP OC p := (coeff (M + n)).comp R
  have hNCs (k : d) : ψ (((N * C) *ᵥ s) k) = 0 := by
    have hdvd : thetaPhiInv (M + n) (p : c.S).val ∣
        thetaPhiInv (M + n) ((Q *ᵥ fun i : d ↦ (C *ᵥ s) i) (τ k)) := by
      simpa [OFlat, ← eq_zero_iff_dvd, mk_thetaPhiInv_eq_coeff, mulVec_eq_sum, hs,
        ← iterate_frobenius, hR_apply] using congrArg (coeff (M + n)) (congrFun hCa (τ k))
    obtain ⟨x, y, hx⟩ :
        ∃ x : c.S,
          c.frobE (M + n) ∣ c.adicBasis.coord (σ k) ((Q *ᵥ fun i : d ↦ (C *ᵥ s) i) (τ k)) - p * x :=
      c.exists_frobE_dvd_sub_of_dvd _ (c.adicBasis.coord (σ k)) p _ hdvd
    have hψ_apply (x : c.S) : ψ x = coeff (M + n) (π x.val) := rfl
    rw [hψ_apply, ← mulVec_mulVec, hNQ, ← mk_thetaPhiInv_eq_coeff, eq_add_of_sub_eq hx]
    simp [CharP.cast_eq_zero, frobE_dvd_iff.mp dvd_rfl]
  -- As `ψ (s ν) = 1`, it kills `det (N C)`, hence `K ^ p ^ n`, whose image is component `M` of `K`.
  have hψ_s : ψ (s ν) = 1 := by simpa [ψ, hR_apply, haν] using (hs ν).symm
  have hdet : ψ (N * C).det = 0 := ψ.map_det_eq_zero_of_map_mulVec_eq_zero hNCs hψ_s
  have h_NC : coeff (M + n) (R N.det) * coeff (M + n) (R C.det) = 0 := by simpa [ψ] using hdet
  have h_zero : coeff (M + n) (K * R C.det) = 0 := by simp [K, mul_assoc, h_NC]
  have h_pow : coeff (M + n) (K ^ p ^ n) = coeff M K := by simp [OFlat, ← iterate_frobenius]
  have h_map : coeff (M + n) (K * R C.det) ∣ coeff (M + n) (K ^ p ^ n) := map_dvd _ hCK
  rw [h_zero, zero_dvd_iff, h_pow] at h_map
  exact h_map.trans (map_zero _).symm

/-- Apply `m` to `U Z = E ^ h Q`, given `ρ m(U) = U F` and `w m(E) = E r`: then
`U w ^ h F m(Z) = E ^ h r ^ h ρ m(Q)`. Here `m` in `FrobGal` acts entrywise on matrices. -/
lemma mul_smul_mul_smul_eq_smul_map_of_mul_eq {U Z : Matrix d d BPlus} {Q : Matrix d d Ainf} {h : ℕ}
    (hUZ : U * Z = c.E.val ^ h • Q.map ainfToBPlus) (m : FrobGal) (ρ : Matrix d d Ainf)
    (F : Matrix d d BPlus) (w : BPlus) (r : Ainf) (hU : ρ.map ainfToBPlus * m • U = U * F)
    (hE : w * ainfToBPlus (m • c.E.val) = ainfToBPlus (c.E.val * r)) :
    U * w ^ h • (F * m • Z) = c.E.val ^ h • (r ^ h • ρ * m • Q).map ainfToBPlus := by
  rw [mul_smul_comm, ← mul_assoc, ← hU, mul_assoc]
  -- `m` acts on matrices entrywise, through the ring map `(toRingHom _ _ m).mapMatrix`
  change w ^ h • (ρ.map ainfToBPlus * ((toRingHom FrobGal BPlus m).mapMatrix U *
    (toRingHom FrobGal BPlus m).mapMatrix Z)) = _
  rw [← map_mul]
  ext
  simp [smul_def (A := BPlus), mul_apply, Finset.mul_sum, mul_left_comm (ainfToBPlus _), *,
    ← mul_assoc, ← mul_pow]

/-- Let `c` be a chart, let `E` be the image of its series X^e A + p (ξ times a unit),
`τ = [ε^{1/p}] - 1`, and `B⁺ = A_max[1/p]`. Let `U`, `U'` over `B⁺` satisfy `U U' = (E τ) ^ h`. If
every solution of `U Y = E ^ h X` with `X` over `A_inf` and `Y` over `B⁺` has `X = Q L` for some `L`
over `A_inf`, then `U = Q Y` for some `Y` over `B⁺`. -/
lemma map_dvd_of_forall_mul_eq_smul_map {U U' : Matrix d d BPlus} {Q : Matrix d d Ainf} {h : ℕ}
    (hUU' : U * U' = (c.E * tau) ^ h • 1)
    (hQ : ∀ {X : Matrix d d Ainf} {Y : Matrix d d BPlus},
      U * Y = c.E.val ^ h • X.map ainfToBPlus → ∃ L : Matrix d d Ainf, Q * L = X) :
    Q.map ainfToBPlus ∣ U := by
  obtain ⟨t, ht⟩ : ∃ t : Ainf, mu = c.E * tau * t := c.associated_E_mul_tau_mu.dvd
  obtain ⟨q, -, hqp⟩ : ∃ q ∈ c.bicommutant, q * p = 1 := c.exists_bicommutant_mul_p_eq_one
  have hUU'_eq : U * U' = c.E.val ^ h • (tau ^ h • (1 : Matrix d d Ainf)).map ainfToBPlus := by
    simp [-map_pow, *, map_smul', smul_smul, ← mul_pow]
  obtain ⟨L, hL⟩ := hQ hUU'_eq
  -- Approximate `p ^ n U` by a matrix over `Ainf` modulo `p ^ n μ ^ h`, where `μ = E τ t`.
  have h_approx (y : BPlus) : ∃ (m : ℕ) (a : Ainf), ∃ w ∈ amaxImage,
      (p : BPlus) ^ m * y =
        algebraMap Ainf BPlus a + (p : BPlus) ^ (m + 0) * algebraMap Ainf BPlus mu ^ h * w :=
    y.exists_Ainf_approx 0 h
  choose k a w hw_mem hka using h_approx
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i : d × d, (k ∘ U.uncurry) i ≤ n := Finite.exists_le _
  -- With a common exponent `n`, the matrix of approximations is `U` times a matrix over `B⁺`.
  have hX : (U.map fun y : BPlus ↦ p ^ (n - k y) * a y).map ainfToBPlus =
      U * ainfToBPlus p ^ n • (1 - t ^ h • U' * U.map w) := by
    ext i j
    simp [*, ← pow_sub_mul_pow _ (hn (i, j)), mul_sub, ← mul_assoc, smul_smul, ← mul_pow]
    -- a ring identity from `hka` and `ht` alone; the other facts are cleared so grind ignores them
    clear * - hka ht
    grind [smul_def]
  have h_sol : U * (c.E.val ^ h • ainfToBPlus p ^ n • (1 - t ^ h • U' * U.map w)) =
      c.E.val ^ h • (U.map fun y : BPlus ↦ p ^ (n - k y) * a y).map ainfToBPlus := by
    rw [hX, mul_smul_comm]
  obtain ⟨γ, hγ⟩ := hQ h_sol
  -- Divide by `p ^ n` and rewrite the error term using `Q L = τ ^ h`.
  refine ⟨q ^ n • γ.map ainfToBPlus + (t * c.E) ^ h • L.map ainfToBPlus * U.map w, ?_⟩
  simp [mul_add, ← Matrix.map_mul, *, -map_pow, mul_sub, ← mul_assoc, smul_smul, ← mul_pow,
    map_smul']

/-- If `det Q ≠ 0` and `φ Q = v Q B` with `v` a unit and `B` over `S`, then `p ∤ det B`. -/
lemma constantCoeff_det_ne_zero {Q : Matrix d d Ainf} {B : Matrix d d c.S} {v : Ainfˣ}
    (hQ₀ : Q.det ≠ 0) (hB : Q.map frobEnd = v • (Q * B.map (↑))) :
    π B.det.val ≠ 0 := by
  -- If `p ∣ det B` then `p ^ n ∣ det Q` gives `p ^ (n + 1) ∣ φ (det Q)`, so `det Q = 0`.
  refine fun hB₀ ↦ hQ₀ (eq_of_forall_pow_dvd_sub p fun n ↦ ?_)
  rw [show B.det.val = (B.map (↑)).det from c.S.val.toRingHom.map_det B] at hB₀
  induction n with
  | zero => simp
  | succ n ih =>
    refine (map_dvd_iff (MulEquiv.ofBijective _ frobEnd_bijective)).mp ?_
    simpa [hB, map_det, pow_succ, Units.smul_def] using
      (mul_dvd_mul ih (p_dvd_iff.mpr hB₀)).mul_left _

/-- Frobenius step of the frame theorem. Let `U Z = E ^ h Q` with `Z` over `S_B`, let every `x`
over `A_inf` with `U y = E ^ h x` for some `y` over `S_B` be `Q s` with `s` over `S` (`hspan`), let
`φ(U) = v U F` with `F` over `S_B`, and let `u ∈ S_B` invert `φ(E)`. Then `Q B = v⁻¹ φ(Q)` for a
matrix `B` over `S`; here `(ofAdd 1, 1)` in `FrobGal` acts as the Frobenius `φ`. -/
lemma exists_mul_map_eq_frobenius_smul {U Z F : Matrix d d BPlus} {Q : Matrix d d Ainf} {h : ℕ}
    {v : Ainfˣ} {u : BPlus} (hZ : ∀ i j : d, Z i j ∈ c.bicommutant)
    (hUZ : U * Z = c.E.val ^ h • Q.map ainfToBPlus)
    (hspan : ∀ (x : d → Ainf) (y : d → BPlus), (∀ i : d, y i ∈ c.bicommutant) →
      U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x → ∃ s : d → c.S, Q *ᵥ (↑) ∘ s = x)
    (hF : ∀ i j : d, F i j ∈ c.bicommutant) (hφU : U.map frobEnd = v • (U * F))
    (hu : u ∈ c.bicommutant) (huE : u * ainfToBPlus (c.φ c.E) = 1) :
    ∃ B : Matrix d d c.S, Q * B.map (↑) = (v⁻¹ • 1) * ((.ofAdd 1, 1) : FrobGal) • Q := by
  -- Apply the Frobenius, which acts entrywise, to `U Z = E ^ h Q`: the columns of `v⁻¹ φ(Q)`
  -- satisfy the hypothesis of `hspan`, with solutions `(E u) ^ h F φ(Z)` over `S_B`.
  let φ : FrobGal := (.ofAdd 1, 1)
  have hU_frob : (v⁻¹ • 1 : Matrix d d Ainf).map ainfToBPlus * φ • U = U * F := by
    rw [show φ • U = U.map frobEnd from rfl, hφU]
    simp [Units.smul_def, map_smul', smul_smul]
  have hE_frob : ainfToBPlus c.E.val * u * ainfToBPlus (φ • c.E.val) =
      ainfToBPlus (c.E.val * 1) := by
    rw [show φ • c.E.val = (c.φ c.E).val from rfl, mul_assoc, huE, mul_one, mul_one]
  have hact := mul_smul_mul_smul_eq_smul_map_of_mul_eq hUZ φ (v⁻¹ • 1) F (ainfToBPlus c.E.val * u) 1
    hU_frob hE_frob
  have h_mem (j i : d) : ((ainfToBPlus c.E.val * u) ^ h • (F * φ • Z)) i j ∈ c.bicommutant :=
    mul_mem (pow_mem (mul_mem (ainfToBPlus_mem_bicommutant _) hu) h)
      (sum_mem fun _ _ ↦ mul_mem (hF _ _) (c.frobEnd_mem_bicommutant (hZ _ _)))
  have h_col (j : d) : ∃ s : d → c.S,
      Q *ᵥ (↑) ∘ s = fun i : d ↦ ((1 : Ainf) ^ h • (v⁻¹ • 1) * φ • Q) i j :=
    hspan _ _ (h_mem j) (congrFun (congrArg col hact) j)
  choose b hb using h_col
  have hQb : Q * bᵀ.map (↑) = (1 : Ainf) ^ h • (v⁻¹ • 1) * φ • Q := ext_col hb
  rw [one_pow, one_smul] at hQb
  exact ⟨bᵀ, hQb⟩

/-- Galois step of the frame theorem. Let `U` be a period matrix of height `h` with `U Z = E ^ h Q`.
For `g` satisfying `c.FixesThetaZ` (this holds when `g` fixes `S` pointwise; the Frobenius factor
`v` is not used) there is `ρ` over `A_inf` with `U g(Z) = E ^ h ρ g(Q)`; here `(1, g)` in `FrobGal`
acts as `g`. -/
lemma IsPeriodMatrix.exists_mul_smul_eq_of_fixesThetaZ {U Z : Matrix d d BPlus}
    {Q : Matrix d d Ainf} {h : ℕ} {v : Ainfˣ} (hU : c.IsPeriodMatrix U h v)
    (hUZ : U * Z = c.E.val ^ h • Q.map ainfToBPlus) {g : Gp p} (hg : c.FixesThetaZ g) :
    ∃ ρ : Matrix d d Ainf,
      U * g • Z = c.E.val ^ h • (ρ * ((1, g) : FrobGal) • Q).map ainfToBPlus := by
  -- `g` acts on `U` through `ρ` (`exists_gal`) and multiplies `E` by a unit `r`
  -- (`associated_smul_E`); apply it to `U Z = E ^ h Q` with
  -- `mul_smul_mul_smul_eq_smul_map_of_mul_eq`.
  obtain ⟨ρ, hρ⟩ := hU.exists_gal g hg
  obtain ⟨r, hr⟩ := c.associated_smul_E g
  have hact : U * ((1, g) : FrobGal) • Z =
      c.E.val ^ h • ((r : Ainf) ^ h • ρ * ((1, g) : FrobGal) • Q).map ainfToBPlus := by
    simpa only [one_pow, one_smul, one_mul] using mul_smul_mul_smul_eq_smul_map_of_mul_eq hUZ (1, g)
      ρ 1 1 r
      (hρ.trans (mul_one U).symm) ((one_mul _).trans (congrArg ainfToBPlus hr.symm))
  exact ⟨(r : Ainf) ^ h • ρ, hact⟩

/-- Saturation step of the frame theorem. Let `det Q ≠ 0`, `U Z = E ^ h Q` with `Z` over `S_B`,
let `hspan` be as in `exists_basis`, and let `q ∈ S_B` invert `p`. If `p` divides every entry of
`Q s` for `s` over `S`, then `p` divides every entry of `s`: `π (s i) = 0`. -/
lemma constantCoeff_eq_zero_of_p_dvd_mulVec {U Z : Matrix d d BPlus} {Q : Matrix d d Ainf}
    {h : ℕ} {q : BPlus} (hQ₀ : Q.det ≠ 0) (hUZ : U * Z = c.E.val ^ h • Q.map ainfToBPlus)
    (hspan : ∀ (x : d → Ainf) (y : d → BPlus), (∀ i : d, y i ∈ c.bicommutant) →
      U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x → ∃ s : d → c.S, Q *ᵥ (↑) ∘ s = x)
    (hZ : ∀ i j : d, Z i j ∈ c.bicommutant) (hq : q ∈ c.bicommutant) (hqp : q * p = 1)
    (s : d → c.S) (hs : ∀ j : d, ↑p ∣ (Q *ᵥ fun i : d ↦ (s i : Ainf)) j) (i : d) :
    π (s i).val = 0 := by
  -- If `Q s = p w` then `U (Z s / p) = E ^ h w`, so `w = Q s'` and `s = p s'`.
  obtain ⟨w, hw⟩ := pi_dvd_iff.mpr hs
  have h_mem (l : d) : (Z *ᵥ q • fun i ↦ ainfToBPlus (s i)) l ∈ c.bicommutant := by
    refine _root_.sum_mem fun j _ ↦ ?_
    simp [mul_mem, *]
  have h_sol : U *ᵥ (Z *ᵥ q • fun i ↦ ainfToBPlus (s i)) = c.E.val ^ h • ainfToBPlus ∘ w := by
    ext x
    simpa [hUZ, hqp, mulVec_smul, smul_mulVec, comp_def, map_mulVec, ← mul_assoc,
      -IsRegular.smul_right_inj, -smul_right_inj] using
      congrArg (fun y : Ainf ↦ c.E.val ^ h • (q * ainfToBPlus y)) (congrFun hw x)
  obtain ⟨s', rfl⟩ := hspan w _ h_mem h_sol
  have h_s_eq : (fun i ↦ (s i : Ainf)) = (p : Ainf) • fun i ↦ (s' i : Ainf) := by
    refine mulVec_injective_of_det_ne_zero hQ₀ ?_
    rw [hw, mulVec_smul]
    rfl
  exact p_dvd_iff.mp ⟨s' i, congrFun h_s_eq i⟩

/-- Galois step for `p ∤ det Q`. Let `U Z = E ^ h Q` with `Z` over `S_B` for a period matrix `U`.
For an element `g` of `G_p` that fixes `S` pointwise there is `ρ` over `A_inf` with `Q = ρ g(Q)`;
here `(1, g)` in `FrobGal` acts as `g`. -/
lemma IsPeriodMatrix.exists_eq_mul_smul_of_forall_smul_eq {U Z : Matrix d d BPlus}
    {Q : Matrix d d Ainf} {h : ℕ} {v : Ainfˣ} (hU : c.IsPeriodMatrix U h v)
    (hZ : ∀ i j : d, Z i j ∈ c.bicommutant) (hUZ : U * Z = c.E.val ^ h • Q.map ainfToBPlus)
    (g : Gp p) (hg : ∀ s : c.S, g • s.val = s) :
    ∃ ρ : Matrix d d Ainf, Q = ρ * ((1, g) : FrobGal) • Q := by
  -- `g` is an `S`-linear map that keeps `amaxImage`, so it commutes with `S_B` and fixes `Z`.
  have hgZ : g • Z = Z := by
    ext i j
    let gLin : BPlus →ₗ[c.S] BPlus :=
      ⟨(toRingHom _ _ g).toAddHom, by simp [c.S.smul_def, smul_def, hg]⟩
    -- evaluate at `1`: `g (Z i j) = Z i j * g 1 = Z i j`
    simpa [gLin] using LinearMap.congr_fun (hZ i j gLin smul_mem_amaxImage :
      gLin * lmul c.S BPlus (Z i j) = lmul c.S BPlus (Z i j) * gLin) 1
  -- The constants and `z` lie in `S`, so `g` satisfies `FixesThetaZ`; cancel `E ^ h` in
  -- `exists_mul_smul_eq_of_fixesThetaZ`.
  have hg_fixes : c.FixesThetaZ g := by simp [← theta_smul, FixesThetaZ, FixesLambda, hg ⟨_, _⟩]
  obtain ⟨ρ, hact⟩ := hU.exists_mul_smul_eq_of_fixesThetaZ hUZ hg_fixes
  rw [hgZ, hUZ] at hact
  -- `hact` reads `E ^ h Q = E ^ h ρ g(Q)` over `B⁺`; cancel `E ^ h ≠ 0` and the injective map
  -- `A_inf → B⁺`, entry by entry.
  refine ⟨ρ, Matrix.ext fun i j ↦ ?_⟩
  simpa [smul_def, c.E_ne_zero, -Matrix.map_mul] using congrFun (congrFun hact i) j

/-- Span step of the frame theorem. Let `p ∤ det Q`, `det Q ≠ 0`, and let `hdvd` be as in
`exists_basis`. Then every solution of `U Y = E ^ h X` with `X` over `A_inf` has `X = Q L` for
some `L` over `A_inf`. -/
lemma exists_mul_eq_of_mul_eq_smul {U : Matrix d d BPlus} {Q : Matrix d d Ainf} {h : ℕ}
    (hQ₀ : Q.det ≠ 0)
    (hdvd : ∀ (x : d → Ainf) (y : d → BPlus), U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
      ∀ (δ : Ainf) (l g : d → Ainf), ¬↑p ∣ δ → l ᵥ* Q = δ • g → δ ∣ l ⬝ᵥ x)
    (hp : ¬↑p ∣ Q.det) {X : Matrix d d Ainf} {Y : Matrix d d BPlus}
    (hY : U * Y = c.E.val ^ h • X.map ainfToBPlus) :
    ∃ L : Matrix d d Ainf, Q * L = X := by
  -- `det Q` divides the entries of `adjugate Q * X`: apply `hdvd` to the columns of `Y` and the
  -- rows of `adjugate Q`, whose product with `Q` is `det Q` times a row of `1`.
  have h_dvd_entry (i j : d) : Q.det ∣ Q.adjugate i ⬝ᵥ fun l : d ↦ X l j :=
    hdvd _ _ (congrFun (congrArg col hY) j) _ _ _ hp (congrFun (adjugate_mul Q) i)
  choose L hL using h_dvd_entry
  have hadj : Q.adjugate * X = Q.det • of L := ext hL
  refine ⟨of L, (smul_right_inj hQ₀).mp ?_⟩
  simp [← mul_smul_comm, mul_adjugate, ← hadj, ← mul_assoc]

end New.Lift.Chart
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.RadiusLemma
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

lemma coe_z_eq_seriesMap_X : (c.z : Ainf) = c.seriesMap X := rfl

/-! ### The action of t and the radius lemma -/

/-- The vectors `y` over `S` for which `M y` is congruent modulo `E ^ A` to a vector with entries
in `ℕ`. -/
def natCongruentSet (c : Chart) (M : Matrix d d BPlus) (A : ℕ) : Set (d → c.S) :=
  {y : d → c.S |
    ∃ r : d → ℕ, ∀ i : d, ainfToBPlus c.E ^ A ∣ (M *ᵥ fun k : d ↦ ainfToBPlus (y k)) i - r i}

end New.Lift.Chart
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.ProductsAndTransport
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.OrthogonalSum end GRHReadable.New.Heisenberg.OrthogonalSum
namespace GRHReadable.New.Heisenberg.Rep end GRHReadable.New.Heisenberg.Rep
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Products of data along a splitting of coordinates, and changes of coordinates

This file forms the product f₁ ⊠ f₂ = `New.Space.boxProd` of data along a splitting of the
coordinates that is compatible with the signs. It also defines the block diagonal embedding
`New.G.blockEmb` of the two unitary groups. It shows that the product is compatible with the
Heisenberg operators, the vacua, the inner products, the insertion of real Fock vectors and the
Weil representation of block diagonal elements. It defines the changes of coordinates
`New.CoordChange` that keep the vacuum, and the transport `New.CoordChange.map` of data along them.
It shows that the transport preserves norms and respects the Heisenberg operators, the vacuum,
the insertion of a real vector, and the Weil representation up to a scalar.

## Main definitions and results

* `New.Space.rho_boxProd`, `New.Space.boxProd_vacElem`, `New.Space.dataInner_boxProd`,
  `New.Space.omega_boxProd`, `New.Space.boxProd_integrated`: the product respects the Heisenberg
  operators, the vacua, the inner products, the Weil representation of block diagonal elements and
  the insertion of real Fock vectors.
* `New.CoordChange.map_rho`, `New.CoordChange.map_vacElem`, `New.CoordChange.map_omega`,
  `New.CoordChange.map_integrated`: transport respects the Heisenberg operators, the vacuum, the
  Weil representation (up to a scalar) and the insertion of a real vector.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Space.vacElem`: The vacuum: the function e (Gaussian times twisted lattice indicator) as an
  element of 𝒮(V).

## Relation to the literature

Known; see `Lib.Weil.Construction.VacuumProjections` for sources.
-/

noncomputable section

namespace New

/-!
## Products of data along a splitting of the coordinates

The coordinates split by a bijection e : n₁ ⊕ n₂ ≃ n under which the signs `s` become `s₁` followed
by `s₂`.

* `New.G.blockEmb`: the block diagonal embedding of the two unitary groups; it is a closed embedding
  and, for the definite spaces `New.stdSpace`, detects rational points.
* `New.Space.boxProd`: the bounded bilinear product f₁ ⊠ f₂ of data, the product of the underlying
  functions. It respects the Heisenberg operators, the vacua, the inner products, the insertion of
  real Fock vectors and the Weil representation of block diagonal elements. A renaming of the
  coordinates is the case of an empty second summand.
* `New.weilMultiplier_fromBlocks`: the multiplier `New.weilMultiplier` of the Weil representation is
  multiplicative on block diagonal elements.

Throughout, the hypothesis `hs : s ∘ e = s₁ ⊕ᵥ s₂` says that e carries the signs s to s₁ followed by
s₂, and V, V₁, V₂ are spaces with the signs s, s₁, s₂.
-/

section DataProduct

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Fock _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Heisenberg _root_.Rep _root_.GRHReadable.New.Heisenberg.Rep _root_.Sum _root_.GRHReadable.New.Heisenberg.OrthogonalSum _root_.GRHReadable.New.G

variable {E : Type*} [Field E] [CMType E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {n₂ : Type*} [Fintype n₂] [DecidableEq n₂] {s₂ : n₂ → ℤˣ}
  {n₁ : Type*} [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ}
  {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = s₁ ⊕ᵥ s₂) {V : Space E n s} {V₁ : Space E n₁ s₁}
  {V₂ : Space E n₂ s₂}

/-! ### Block diagonal elements -/

variable [WeilData E]

include hs

/-! ### The product of data -/

namespace Space

/-- The product respects the insertion of real vectors:
(v₁ ⊗ f₁) ⊠ (v₂ ⊗ f₂) = (v₁ ⊠ v₂) ⊗ (f₁ ⊠ f₂). Here v ⊗ f = `New.Space.integrated` v f inserts a
vector v of the Fock space of the real coordinates, and v₁ ⊠ v₂ = `New.Fock.realBoxProd` is the
product of Fock vectors along the splitting of the real coordinates given by
`realSigns_comp_split`. -/
lemma boxProd_integrated (v₁ : IsVacuum.Model (realHeisenberg (realSigns E s₁)))
    (v₂ : IsVacuum.Model (realHeisenberg (realSigns E s₂))) (f₁ : 𝒮 V₁) (f₂ : 𝒮 V₂) :
    boxProd hs (V₁.integrated v₁ f₁) (V₂.integrated v₂ f₂) =
      V.integrated (realBoxProd (realSigns_comp_split hs) v₁ v₂) (boxProd hs f₁ f₂) := by
  -- `integrated_tmul` writes the right side as an integral against `v₁` of an integral against
  -- `v₂`. By `map_integrated` an intertwining map commutes with such an integral, so each one
  -- passes out of its factor. The two goals left are the intertwining properties: a real vector of
  -- one summand acts on the product through that factor only. (`erw`: `integrated` matches the
  -- integral of `map_integrated` only after unfolding the Heisenberg representation.)
  erw [map_integrated _ ((boxProd hs).flip _), map_integrated _ (boxProd hs _), eq_comm,
      integrated_tmul]
  · -- a real vector of the second summand acts on `f₁ ⊠ f` through `f`
    simp [left, right, rho_boxProd, realVec, realCoordSum, comp_def, ← Pi.zero_def,
      ← Prod.zero_eq_mk]
  · -- a real vector of the first summand acts on `f ⊠ (v₂ ⊗ f₂)` through `f`
    simp [left, rho_boxProd, realVec, realCoordSum, comp_def, ← Pi.zero_def,
      ← Prod.zero_eq_mk]

end Space

end DataProduct

/-!
## Changes of coordinates that keep the vacuum

A change of coordinates `New.CoordChange` is a map φ = A × B of adelic vectors whose finite part B
keeps the standard lattice and turns x*x into −x*x, that keeps the vacuum and keeps the bicharacter
β up to an isometric ring endomorphism σ of ℂ (in the uses, the identity or conjugation). The
examples negate a space or move it to the other side of a dual pair. A plain renaming of the
coordinates keeps x*x; it is covered by `New.Space.boxProd`.

* `New.CoordChange.map`, `New.CoordChange.realMap`: the σ-semilinear transport of data and of real
  Fock vectors.
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.QuadricPlancherel
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Plancherel's formula on quadrics

Cauchy–Schwarz in the fibres and Plancherel's formula in the orthonormal coordinates bound a Fourier
kernel between two quadrics. Along a Heisenberg group a partial correlation is a Fourier transform
in the next frame vector. The letters G^(l), R^(l), U_(<l), Y^(l) are those of the head of
`New.Spanning.Frames.Lengths`, and K, M those of `New.Spanning.Frames.Levels`.

## Main definitions and results

* `New.Floors.Gauge.fourierSqNormLe_floorQuadricMeasure`: the kernel from the quadric of a floor to
  the same quadric or to the whole floor, by solving in two disjoint blocks.
* `New.Floors.Gauge.partialCorrelation_heisenbergElem_eq_integral`: the correlation along a
  Heisenberg group.
* `New.Floors.Gauge.parseval_heisenbergMeasure_le`: Parseval's inequality along a Heisenberg group.

Notions from other files:
* `F.partialCorrelation l k g y`: the correlation from floor l on, an integral of k(σ g, σ y).
* `F.IsPairingKernel l k d`: the rules obeyed by an orbital integral twisted by d.
* `orbitPoint b σ`: the vector σ⁻¹ f_b, for the b-th frame vector f_b; its law on floor b is
  `F.floorQuadricMeasure b`.
* `Γ.vecsOfSize i`, `Γ.HasMatrixSize i`: vectors and matrices all of whose entries have size i.
* `FourierSqNormLe`: a bound for the kernel ψ(ξ ⟨v, y⟩) on square norms.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Floors.Gauge

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.BesselIndex _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.ProbabilityTheory _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.U _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {𝔰 : Shape} [Fintype ι] [DecidableEq ι] {m j : ℕ}
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (Γ : Gauge F) {x t q : T.G} {b : Fin 𝔰.n} (a : Fin 𝔰.ϱ) {k : T.G → T.G → ℂ}
  {d : T.G} {p : ℕ → Aˣ}

/-! ### Masses on the floors and Fourier kernels -/

/-! ### Correlations along a Heisenberg group -/

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in
/-- Let p, q be sequences of units and j ≤ a + 1. Conjugation by the diagonal element
`weylRatio j p q`, with entry p_b / q_b at e_b for b < j, multiplies the character
`simpleRootSum` (the sum of the entries just above the diagonal of the
frame block) on the Heisenberg group `floorUnipotent a` by p_a / q_a if a < j, and by 1
otherwise. -/
lemma simpleRootSum_weylRatio_conj {q : ℕ → Aˣ} {s : T.G} (hs : s ∈ floorUnipotent a)
    (hj : j ≤ a + 1) :
    simpleRootSum (weylRatio j p q * s * (weylRatio j p q)⁻¹) =
      (if a < j then (p a / q a).val else 1) * simpleRootSum s := by
  simp_rw [simpleRootSum, mul_sum]
  congr with b
  -- conjugation by a diagonal matrix scales each entry
  simp only [Subgroup.coe_mul, Units.val_mul, weylRatio_inv, coe_weylRatio,
    diagonal_mul, mul_diagonal]
  obtain rfl | hab := eq_or_ne a b
  · -- the factor is `p a / q a` in row `a` if `a < j`, and `1` in column `a + 1` as `j ≤ a + 1`
    grind
  · -- just above the diagonal only the entry of floor `a` survives
    simp only [floorUnipotent_superdiag_eq_zero b hs (Fin.val_ne_of_ne hab), mul_zero, zero_mul]

end New.Floors.Gauge
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Depth
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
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
  [Place A] [Fintype ι] [DecidableEq ι] {m j : ℕ} {p : ℕ → Aˣ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {Γ : Gauge F} {g x y : T.G}

namespace Gauge

/-- One translate bounds the sizes of g and w_p⁻¹ g. Let j ≤ ϱ, let the head p of length j be
adapted (`Γ.IsHead`), and let g and w_p⁻¹ g be near at j (`F.IsNear`: a translate by an element of
`partialUnitriangularGroup j` lies in the box), where w_p = `weylElem j p`. Then for some σ in
`floorGroup j` the entries of σ g have size 60 n² and those of σ w_p⁻¹ g have size 99 n²
(`Γ.HasMatrixSize`), where n = `𝔰.n`. -/
lemma exists_hasMatrixSize_of_isNear (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p) (hg : F.IsNear j g)
    (h_near : F.IsNear j ((weylElem j p)⁻¹ * g)) :
    ∃ σ ∈ floorGroup j,
      Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (σ * g).val.val ∧
      Γ.HasMatrixSize (99 * 𝔰.n ^ 2) (σ * ((weylElem j p)⁻¹ * g)).val.val := by
  obtain ⟨ξ, hξ, h_box⟩ : ∃ ξ ∈ partialUnitriangularGroup j, ξ * g ∈ F.boxSet := hg
  obtain ⟨σ, hσ, ν, hν, rfl⟩ : ∃ σ ∈ floorGroup j, ∃ ν ∈ unipotentBelow j, ξ = σ * ν :=
    exists_floorGroup_mul_unipotentBelow hξ
  -- Apply `hasMatrixSize_of_isHead` to `σ * g` and `σ * ν * σ⁻¹`; `σ` commutes with `weylElem j p`.
  have h_comm : σ * ((weylElem j p)⁻¹ * g) = (weylElem j p)⁻¹ * (σ * g) :=
    (weylElem_mul_left_comm hσ).right.symm
  have h_conj : σ * ν * σ⁻¹ ∈ T.unipotentBelow j := conj_mem_unipotentBelow hσ hν
  have h_conj_box : σ * ν * σ⁻¹ * (σ * g) ∈ F.boxSet := by simpa using h_box
  rw [← isNear_mul_iff (mem_partialUnitriangularGroup_of_mem_floorGroup hσ), h_comm] at h_near
  refine ⟨σ, hσ, ?_⟩
  rw [h_comm]
  exact hasMatrixSize_of_isHead Γ.hasMatrixSize_boxSet hj h_near
    ⟨unipotentBelow_le_partialUnitriangularGroup h_conj, h_conj_box⟩ hp h_conj

end Gauge

end New.Floors
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Densities
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

variable {j p q W x}

/-- The partial group measure of the last two floors, `ϱ` and `ϱ + 1`, is the convolution of the
Haar measure `F.measureH` of the group H = `besselH`, which is the measure of floor `ϱ + 1`, with
the measure of floor `ϱ`. -/
theorem PlaceData.partialGroupMeasure_top :
    F.partialGroupMeasure 𝔰.ϱ 2 = F.measureH ∗ₘ F.floorMeasure 𝔰.ϱ := by
  simp [descConv]

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Gains
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- Let `t₀`, `t` lie in `floorGroup (a + 1)`, and let the matrices `t₀ n₀ g` and `t n g` have size
`s` in the gauge (all their entries lie in `Γ.ofSize s`). Then the column of `t₀ n₀ (t₀ n)⁻¹ - 1` at
the basis vector `eStar a` has size `2 s + 6`. -/
lemma Gauge.sub_one_mulVec_eStar_mem_vecsOfSize {a : Fin 𝔰.ϱ} {s : ℕ} {t₀ t n₀ n g : T.G}
    (ht₀ : t₀ ∈ floorGroup (a + 1)) (ht : t ∈ floorGroup (a + 1))
    (h_size₀ : Γ.HasMatrixSize s (t₀ * n₀ * g).val.val)
      (h_size : Γ.HasMatrixSize s (t * n * g).val.val) :
    ((t₀ * n₀ * (t₀ * n)⁻¹).val.val - 1) *ᵥ Pi.single (eStar a) 1 ∈
      Γ.vecsOfSize (2 * s + 6) := by
  -- The inverses of `t₀` and `t` fix `eStar a`, so the column can be read off
  -- `(t₀ n₀ g) (t n g)⁻¹ - 1`.
  have h_fix (r : T.G) (hr : r ∈ floorGroup (a + 1)) (b : 𝔰.BesselIndex) :
      r.val.val⁻¹ b (eStar a) = if b = eStar a then 1 else 0 := by
    simpa [Matrix.one_apply] using mem_floorGroup.1 (inv_mem hr) b (eStar a) (by simp)
  have h_prod : Γ.HasMatrixSize (s + (s + 4) + 1 + 1)
      ((t₀ * n₀ * g).val.val * (t * n * g)⁻¹.val.val - 1) := (h_size₀.mul h_size.inv).sub .one
  intro c
  have h_col : ((t₀ * n₀ * (t₀ * n)⁻¹).val.val - 1) c (eStar a) ∈
      Γ.ofSize (s + (s + 4) + 1 + 1) := by
    simpa [mul_apply, Matrix.one_apply, h_fix t ht, h_fix t₀ ht₀, mul_assoc] using
      h_prod c (eStar a)
  exact Γ.mem_ofSize_mono (by simpa using h_col)

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Setup
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- The product Λ of the powers of the squared frame scales, `frameScaleProd`, is positive. -/
lemma frameScaleProd_pos : 0 < S.frameScaleProd :=
  prod_pos fun v _ ↦ prod_pos fun a _ ↦ pow_pos (S.frameScaleSq_pos v a) _

/-! ### The maps between the groups, and terms -/

/-! ### Boxes, Bessel kernels, dimensions and second moments -/

/-- The product `besselDegree` of the degrees of the local Bessel systems is positive. -/
lemma besselDegree_pos : 0 < S.besselDegree := prod_pos fun v _ ↦ (S.besselSystem v).deg_pos

/-- The real number τ = b^{kf/4}, with k = |κ| and f the number of infinite places of E. -/
def tailScale : ℝ := S.b ^ (𝔰.k * numInfPlaces E / 4 : ℝ)

/-! ### The standing hypotheses -/

/-! ### Discreteness, cutoffs and amplitudes -/

/-- The amplitude of γ over the classes c, c': the integral over G_∞ of β_c(y) β_c'(γ⁻¹y) W(y) ⊗
W(γ⁻¹y)^*, with β_c = `classCutoff c` and the tensor of Bessel functions `besselKernel`. -/
def amplitude (c c' : S.Classes) (γ : S.G E) : EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
  ∫ y : InfinitePlace E → 𝔰.G₁,
    (S.classCutoff c y * S.classCutoff c' ((S.ratToInf γ)⁻¹ * y)).toReal • S.besselKernel side γ y

/-- The integral over G_∞ of β_c(y) β_c'(γ⁻¹y) ‖W(y) ⊗ W(γ⁻¹y)^*‖, with values in [0, ∞], for
β_c = `classCutoff c` and the tensor of Bessel functions `besselKernel`. -/
def amplitudeMajorant (c c' : S.Classes) (γ : S.G E) : ENNReal :=
  ∫⁻ y : InfinitePlace E → 𝔰.G₁,
    S.classCutoff c y * S.classCutoff c' ((S.ratToInf γ)⁻¹ * y) * ‖S.besselKernel side γ y‖ₑ

/-- The sum A_T(c, s, c') of the amplitudes of the elements of T that are terms over (c, s, c'). -/
def amplitudeSum (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
  ∑' γ : ↥(T ∩ S.termsOver c s c'), S.amplitude side c c' γ

/-! ### Scales, Gram matrices and the covolume -/

/-! ### The level as a unit, and conditions on reductions and on sets of terms -/

/-- The element s of `ResidueGL` agrees: integral u, u' ∈ 𝖴 whose reductions satisfy ū s = s ū' have
the same value of `New.Filling.unipotentChar`. -/
def Agrees (s : S.ResidueGL) : Prop :=
  ∀ u u' : S.latticeStabilizer, u.val ∈ besselU → u'.val ∈ besselU →
    S.reduction u * s = s * S.reduction u' → S.unipotentChar u = S.unipotentChar u'

/-- The set of rational elements γ of the unitary group with `termDisc γ ≠ 0` whose link
(`New.link`) is the given submodule `Λ`. -/
def termsOfLink (Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)) : Set (S.G E) :=
  {γ : S.G E | S.termDisc γ ≠ 0 ∧ link γ = Λ}

end Filling

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.BesselLevelStructure
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

variable (S) in
lemma isUnit_natCast_N : IsUnit (S.N : E) := (Nat.cast_ne_zero.2 S.N_prime.ne_zero).isUnit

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


